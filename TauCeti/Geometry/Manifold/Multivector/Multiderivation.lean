/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Geometry.Manifold.Multivector.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Differential
public import TauCeti.RingTheory.Derivation.Multiderivation
import TauCeti.Data.Finset.Update
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Covector
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import TauCeti.Geometry.Manifold.VectorField.Derivation
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Multivector fields as multiderivations of smooth functions

A smooth `k`-vector field `P` on a real manifold `M` defines the alternating multiderivation
`(f₁, …, fₖ) ↦ P(df₁, …, dfₖ)` of the algebra `C^∞(M)` of smooth functions
(`TauCeti.MultivectorField.multiderivation`): an `ℝ`-multilinear alternating map that is a
derivation in each argument. On a finite-dimensional, Hausdorff, boundaryless manifold every
alternating multiderivation arises in this way from a unique multivector field, which identifies
`k`-vector fields with the degree-`k` alternating multiderivations of `C^∞(M)`
(`TauCeti.MultivectorField.multiderivationEquiv`). This is how the Lectures on Poisson Geometry of
Crainic–Fernandes–Marcut, §2.1, describe multivector fields, and how they define the Schouten
bracket, through the graded commutator of multiderivations.

No continuity of the multiderivation is assumed. Its value at a point only depends on the
differentials of the functions there (`TauCeti.MultivectorField.apply_eq_of_mvfderiv_eq`): in each
argument it is a derivation, so it differentiates along a vector field
(`Derivation.mvfderiv_vectorField`). The multivector field is then read off from the values of the
multiderivation on the functions `SmoothBumpFunction.bumpCovector β w`, `y ↦ w (β y • φ y)` for a
model covector `w`, a smooth bump function `β` and the extended chart `φ` at a point, and these
functions also show that it is smooth.

## Main definitions

* `TauCeti.MultivectorField.multiderivation`: the multiderivation `(fᵢ) ↦ P(df₁, …, dfₖ)`.
* `AlternatingMap.DependsOnMVFDeriv`: the alternating maps of `C^∞(M)` whose value at each point
  only depends on the differentials of their arguments there.
* `AlternatingMap.toMultivectorFieldOfDependsOnMVFDeriv`: the multivector field of such an
  alternating map; this needs no boundaryless hypothesis.
* `AlternatingMap.toMultivectorField`: the multivector field of an alternating multiderivation.
* `TauCeti.MultivectorField.multiderivationEquiv`: the `C^∞(M)`-linear equivalence between
  `k`-vector fields and alternating multiderivations of degree `k`.

## Main results

* `TauCeti.MultivectorField.apply_eq_of_mvfderiv_eq`: the value of an alternating multiderivation
  at `x` only depends on the differentials of its arguments at `x`.
* `AlternatingMap.toMultivectorField_apply_mvfderiv`: the multivector field of a
  multiderivation `D` takes the differentials of `f₁, …, fₖ` at `x` to `D(f₁, …, fₖ)(x)`.
* `TauCeti.MultivectorField.multiderivation_injective`: a multivector field is determined by its
  multiderivation.
* `TauCeti.MultivectorField.curryLeft_multiderivation`: fixing the first argument `f` of the
  multiderivation of `P` gives the multiderivation of the interior product of `P` with `df`.
* `AlternatingMap.dependsOnMVFDeriv_of_curryLeft`: the values of an alternating map in at least two
  arguments only depend on the differentials of the arguments when this holds for all the maps
  obtained by fixing its first argument.

## Implementation notes

The proofs adapt existing Tau Ceti proofs for sections and vector fields.

* The proof of `TauCeti.MultivectorField.apply_eq_of_mvfderiv_eq` follows
  `ContMDiffSection.alternatingMap_apply_eq_of_forall_apply_eq`: both change the arguments one at a
  time (`Function.apply_eq_apply_of_forall_update_eq_update`). That proof uses `C^∞(M)`-linearity
  in each argument; here each step is a derivation, which differentiates along the vector field of
  `Derivation.mvfderiv_vectorField`.
* The smoothness of `AlternatingMap.toMultivectorField` follows the proof for
  `ContMDiffSection.ofAlternating`, with the functions `SmoothBumpFunction.bumpCovector β w` in
  place of its sections.
* Near the centre of `β` the differentials of these functions are `w` read through the tangent
  trivialization (`SmoothBumpFunction.eventually_mvfderiv_bumpCovector`), as in the coordinate step
  of `Derivation.contMDiff_vectorField`, so the cotangent trivialization reads `w` as these
  differentials (`TauCeti.CotangentBundle.symmL_trivializationAt_apply`).

## References

* M. Crainic, R. L. Fernandes, I. Marcut, *Lectures on Poisson Geometry*, Graduate Studies in
  Mathematics 217, American Mathematical Society (2021), §2.1 and Definition 2.3.
-/

public section

noncomputable section

open Bundle Filter Function Manifold
open scoped ContDiff Topology

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

local notation "Der[" k "]" =>
  AlternatingMap.multiderivations ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯ (Fin k)

/-! ### The multiderivation of a multivector field -/

/-- The alternating multiderivation `(f₁, …, fₖ) ↦ P(df₁, …, dfₖ)` of smooth functions defined by a
`k`-vector field `P`. -/
def multiderivation (P : MultivectorField I M k) :
    C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯ :=
  (P.evalAlternating.restrictScalars ℝ).compLinearMap
    (mvfderivDerivation I M : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] _)

/-- The multiderivation of `P` at `x` is `P` evaluated on the differentials at `x`. -/
@[simp]
theorem multiderivation_apply (P : MultivectorField I M k) (f : Fin k → C^∞⟮I, M; ℝ⟯) (x : M) :
    P.multiderivation f x = P x fun i ↦ mvfderiv I (f i) x := by
  simp [multiderivation, ContMDiffSection.evalAlternating_apply]

theorem multiderivation_mem (P : MultivectorField I M k) : P.multiderivation ∈ Der[k] :=
  AlternatingMap.restrictScalars_compLinearMap_mem_multiderivations _ _

@[simp]
theorem multiderivation_zero : (0 : MultivectorField I M k).multiderivation = 0 := by
  ext f x
  simp

@[simp]
theorem multiderivation_add (P Q : MultivectorField I M k) :
    (P + Q).multiderivation = P.multiderivation + Q.multiderivation := by
  ext f x
  simp

@[simp]
theorem multiderivation_smul (u : C^∞⟮I, M; ℝ⟯) (P : MultivectorField I M k) :
    (u • P).multiderivation = u • P.multiderivation := by
  ext f x
  simp

@[simp]
theorem multiderivation_const_smul (c : ℝ) (P : MultivectorField I M k) :
    (c • P).multiderivation = c • P.multiderivation := by
  ext f x
  simp

@[simp]
theorem multiderivation_neg (P : MultivectorField I M k) :
    (-P).multiderivation = -P.multiderivation := by
  ext f x
  simp

@[simp]
theorem multiderivation_sub (P Q : MultivectorField I M k) :
    (P - Q).multiderivation = P.multiderivation - Q.multiderivation := by
  ext f x
  simp

/-- Transporting a multivector field to an equal degree precomposes its multiderivation with the
cast of indices. -/
theorem multiderivation_cast {l : ℕ} (h : k = l) (P : MultivectorField I M k)
    (f : Fin l → C^∞⟮I, M; ℝ⟯) :
    (LinearEquiv.cast (R := ℝ) (M := MultivectorField I M) h P).multiderivation f =
      P.multiderivation (f ∘ Fin.cast h) := by
  subst h
  simp

/-- On the differentials of smooth functions, a multivector field evaluates as its
multiderivation. -/
theorem evalAlternating_mvfderivDerivation (P : MultivectorField I M k)
    (f : Fin k → C^∞⟮I, M; ℝ⟯) :
    P.evalAlternating (fun i ↦ mvfderivDerivation I M (f i)) = P.multiderivation f := by
  ext x
  simp [ContMDiffSection.evalAlternating_apply]

/-- The multiderivation of a degree-zero multivector field is its function. -/
theorem multiderivation_eq_degreeZeroEquiv (P : MultivectorField I M 0) (f : Fin 0 → C^∞⟮I, M; ℝ⟯) :
    P.multiderivation f = degreeZeroEquiv I M P := by
  ext x
  simp [Subsingleton.elim (fun i ↦ mvfderiv I (f i) x) ![]]

/-- The multiderivation of a degree-one multivector field `P` differentiates along its vector
field. -/
theorem multiderivation_one_apply [FiniteDimensional ℝ E] (P : MultivectorField I M 1)
    (g : C^∞⟮I, M; ℝ⟯) (x : M) :
    P.multiderivation ![g] x = mvfderiv I g x (degreeOneEquiv I M P x) := by
  rw [apply_degreeOneEquiv_apply, multiderivation_apply]
  congr 1
  funext i
  rw [Matrix.cons_val_fin_one, Matrix.cons_val_fin_one]

/-- Fixing the first argument `f` of the multiderivation of `P` gives the multiderivation of the
interior product of `P` with `df`. -/
theorem curryLeft_multiderivation (P : MultivectorField I M (k + 1)) (f : C^∞⟮I, M; ℝ⟯) :
    P.multiderivation.curryLeft f = multiderivation (P.interior (mvfderivDerivation I M f)) := by
  simp only [multiderivation, AlternatingMap.curryLeft_compLinearMap,
    AlternatingMap.curryLeft_restrictScalars, ContMDiffSection.evalAlternating_interior,
    Derivation.coeFn_coe]

/-! ### Alternating maps depending on the differentials of their arguments -/

/-- The value of the alternating map `D` of `C^∞(M)` at each point only depends on the differentials
of its arguments there. -/
def _root_.AlternatingMap.DependsOnMVFDeriv (D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ ⦃f f' : Fin k → C^∞⟮I, M; ℝ⟯⦄ ⦃x : M⦄,
    (∀ i, mvfderiv I (f i) x = mvfderiv I (f' i) x) → D f x = D f' x

omit [IsManifold I ∞ M] in
theorem _root_.AlternatingMap.dependsOnMVFDeriv_iff {D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯} :
    D.DependsOnMVFDeriv ↔ ∀ ⦃f f' : Fin k → C^∞⟮I, M; ℝ⟯⦄ ⦃x : M⦄,
      (∀ i, mvfderiv I (f i) x = mvfderiv I (f' i) x) → D f x = D f' x :=
  Iff.rfl

omit [IsManifold I ∞ M] in
theorem _root_.AlternatingMap.DependsOnMVFDeriv.zero :
    (0 : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯).DependsOnMVFDeriv := fun _ _ _ _ ↦ rfl

/-- The values of the multiderivation of a multivector field only depend on the differentials of its
arguments. -/
theorem dependsOnMVFDeriv_multiderivation (P : MultivectorField I M k) :
    P.multiderivation.DependsOnMVFDeriv := fun f f' x h ↦ by
  simp only [multiderivation_apply]
  exact congrArg (P x) (funext h)

omit [IsManifold I ∞ M] in
theorem _root_.AlternatingMap.DependsOnMVFDeriv.add
    {D D' : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D.DependsOnMVFDeriv) (hD' : D'.DependsOnMVFDeriv) :
    (D + D').DependsOnMVFDeriv := fun _ _ _ h ↦ by
  simp only [_root_.add_apply, ContMDiffMap.coe_add, Pi.add_apply, hD h, hD' h]

omit [IsManifold I ∞ M] in
theorem _root_.AlternatingMap.DependsOnMVFDeriv.smul {D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D.DependsOnMVFDeriv) (c : ℝ) : (c • D).DependsOnMVFDeriv := fun _ _ _ h ↦ by
  simp only [_root_.smul_apply, ContMDiffMap.coe_smul, Pi.smul_apply, hD h]

omit [IsManifold I ∞ M] in
theorem _root_.AlternatingMap.DependsOnMVFDeriv.neg {D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D.DependsOnMVFDeriv) : (-D).DependsOnMVFDeriv := fun _ _ _ h ↦ by
  simp only [_root_.neg_apply, ContMDiffMap.coe_neg, Pi.neg_apply, hD h]

omit [IsManifold I ∞ M] in
/-- The values of an alternating map in at least two arguments only depend on the differentials of
its arguments when this holds after fixing its first argument: the first argument is moved to the
second slot by alternation. -/
theorem _root_.AlternatingMap.dependsOnMVFDeriv_of_curryLeft {m : ℕ}
    {D : C^∞⟮I, M; ℝ⟯ [⋀^Fin (m + 2)]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : ∀ a, (D.curryLeft a).DependsOnMVFDeriv) : D.DependsOnMVFDeriv := by
  -- Tuples with the same first entry.
  have key {f f' : Fin (m + 2) → C^∞⟮I, M; ℝ⟯} {x : M} (h0 : f 0 = f' 0)
      (h : ∀ i, mvfderiv I (f i) x = mvfderiv I (f' i) x) : D f x = D f' x := by
    rw [← Matrix.cons_head_tail f, ← Matrix.cons_head_tail f',
      ← AlternatingMap.curryLeft_apply_apply,
      ← AlternatingMap.curryLeft_apply_apply, Matrix.vecHead, Matrix.vecHead, h0]
    exact hD _ fun i ↦ h i.succ
  intro f f' x h
  let g := Matrix.vecCons (f 0) (Matrix.vecTail f')
  have hg : ∀ i, mvfderiv I (g i) x = mvfderiv I (f' i) x :=
    Fin.cases (h 0) (fun _ ↦ rfl)
  have hs (v : Fin (m + 2) → C^∞⟮I, M; ℝ⟯) : D v = -D (v ∘ Equiv.swap 0 1) := by
    rw [D.map_swap v Fin.zero_ne_one', neg_neg]
  rw [key (f := f) (f' := g) (Matrix.cons_val_zero _ _).symm fun i ↦ (h i).trans (hg i).symm,
    hs g, hs f']
  simp only [ContMDiffMap.coe_neg, Pi.neg_apply, neg_inj]
  exact key (by simp [g, Matrix.vecTail]) fun i ↦ hg (Equiv.swap 0 1 i)

/-! ### Multiderivations depend on the differentials of their arguments -/

section ApplyEqOfMVFDerivEq

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- **Multiderivations depend on the differentials of their arguments.** The value at `x` of an
alternating multiderivation of `C^∞(M)` only depends on the differentials of its arguments at
`x`. -/
theorem apply_eq_of_mvfderiv_eq {D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D ∈ Der[k]) {f f' : Fin k → C^∞⟮I, M; ℝ⟯} {x : M}
    (h : ∀ i, mvfderiv I (f i) x = mvfderiv I (f' i) x) : D f x = D f' x := by
  -- Replace the arguments of `f` by those of `f'` one at a time. In the argument `j`, `D` is a
  -- derivation: the derivative along a vector field.
  refine Function.apply_eq_apply_of_forall_update_eq_update (F := fun f ↦ D f x) fun w j ↦ ?_
  rw [← AlternatingMap.derivationAt_apply D hD, ← AlternatingMap.derivationAt_apply D hD,
    ← Derivation.mvfderiv_vectorField, ← Derivation.mvfderiv_vectorField, h j]

end ApplyEqOfMVFDerivEq

/-! ### The multivector field of a multiderivation -/

section BumpCovector

variable [FiniteDimensional ℝ E] [T2Space M]

/-- Near `x₀`, the cotangent trivialization at `x₀` reads a model covector `w` as the differential
of `bumpCovector β w`. -/
private theorem eventually_symmL_eq_mvfderiv_bumpCovector {x₀ : M} (β : SmoothBumpFunction I x₀)
    (w : E →L[ℝ] ℝ) :
    ∀ᶠ y in 𝓝 x₀,
      (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀).symmL ℝ y w =
        mvfderiv I (β.bumpCovector (n := ⊤) w) y := by
  filter_upwards [β.eventually_mvfderiv_bumpCovector w] with y hy
  rw [CotangentBundle.symmL_trivializationAt_apply, hy]

end BumpCovector

section Reconstruction

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

variable (D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯)

/-- The value at `x` of the multivector field of a multiderivation `D`: a model covector `w` is
sent to the function `bumpCovector β w` for a smooth bump function `β` at `x`, whose differential at
`x` is `w`. -/
private def fibreMap (x : M) : (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  (AlternatingMap.toContinuousAlternatingMap
    (((ContMDiffMap.evalAlgHom x : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap.compAlternatingMap
      D).compLinearMap
        ((Classical.arbitrary (SmoothBumpFunction I x)).bumpCovectorCLM (n := ⊤) (F := ℝ) :
          (E →L[ℝ] ℝ) →ₗ[ℝ] C^∞⟮I, M; ℝ⟯))).compContinuousLinearMap
    ((trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x).continuousLinearMapAt
      ℝ x)

variable {D}

omit [BoundarylessManifold I M] in
private theorem fibreMap_apply (x : M) (α : Fin k → TangentSpace I x →L[ℝ] ℝ) :
    fibreMap D x α = D (fun i ↦ (Classical.arbitrary (SmoothBumpFunction I x)).bumpCovector
      (Trivialization.continuousLinearMapAt ℝ
        (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x) x (α i))) x := by
  simp only [fibreMap, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    AlternatingMap.coe_toContinuousAlternatingMap, AlternatingMap.compLinearMap_apply,
    LinearMap.compAlternatingMap_apply, AlgHom.toLinearMap_apply, ContMDiffMap.evalAlgHom_apply,
    ContinuousLinearMap.coe_coe, SmoothBumpFunction.bumpCovectorCLM_apply, Function.comp_def]

omit [BoundarylessManifold I M] in
private theorem fibreMap_apply_mvfderiv
    (hD : D.DependsOnMVFDeriv) (f : Fin k → C^∞⟮I, M; ℝ⟯) (x : M) :
    fibreMap D x (fun i ↦ mvfderiv I (f i) x) = D f x := by
  rw [fibreMap_apply]
  refine hD fun i ↦ ?_
  rw [SmoothBumpFunction.mvfderiv_bumpCovector,
    CotangentBundle.continuousLinearMapAt_trivializationAt_self]

omit [BoundarylessManifold I M] in
/-- The multivector field of an alternating map `D` of `C^∞(M)` whose values only depend on the
differentials of its arguments (`AlternatingMap.DependsOnMVFDeriv`): at each point `x` it takes the
differentials of `f₁, …, fₖ` to `D(f₁, …, fₖ)(x)`
(`AlternatingMap.toMultivectorFieldOfDependsOnMVFDeriv_apply_mvfderiv`). On a boundaryless manifold
every multiderivation has this property, and `AlternatingMap.toMultivectorField` applies. -/
def _root_.AlternatingMap.toMultivectorFieldOfDependsOnMVFDeriv
    (D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (hD : D.DependsOnMVFDeriv) :
    MultivectorField I M k where
  toFun := fibreMap D
  contMDiff_toFun x₀ := by
    rw [contMDiffAt_continuousAlternatingMap_bundle]
    refine ⟨contMDiffAt_id, TauCeti.contMDiffAt_continuousAlternatingMap_apply.2 fun w ↦ ?_⟩
    -- In the trivialization at `x₀`, the coordinates are the values of `D` on the functions
    -- `bumpCovector β (w i)`, for a smooth bump function `β` at `x₀`.
    obtain ⟨β⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
    refine (D fun i ↦ β.bumpCovector (w i)).contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_all.2 fun i ↦ eventually_symmL_eq_mvfderiv_bumpCovector β (w i)]
      with y hy
    have hw : (fun i ↦ (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
        x₀).symmL ℝ y (w i)) = fun i ↦ mvfderiv I (β.bumpCovector (w i)) y :=
      funext hy
    simp [ContinuousAlternatingMap.inCoordinates, Function.comp_def, hw,
      fibreMap_apply_mvfderiv hD]

omit [BoundarylessManifold I M] in
/-- The multivector field of an alternating map `D` whose values only depend on the differentials of
its arguments takes the differentials of `f₁, …, fₖ` at `x` to `D(f₁, …, fₖ)(x)`. -/
@[simp]
theorem _root_.AlternatingMap.toMultivectorFieldOfDependsOnMVFDeriv_apply_mvfderiv
    (hD : D.DependsOnMVFDeriv) (f : Fin k → C^∞⟮I, M; ℝ⟯) (x : M) :
    D.toMultivectorFieldOfDependsOnMVFDeriv hD x (fun i ↦ mvfderiv I (f i) x) = D f x :=
  fibreMap_apply_mvfderiv hD f x

omit [BoundarylessManifold I M] in
/-- The multiderivation of the multivector field of an alternating map `D` whose values only depend
on the differentials of its arguments is `D`. -/
@[simp]
theorem multiderivation_toMultivectorFieldOfDependsOnMVFDeriv
    (hD : D.DependsOnMVFDeriv) :
    (D.toMultivectorFieldOfDependsOnMVFDeriv hD).multiderivation = D := by
  ext f x
  simp

/-- The multivector field of an alternating multiderivation `D` of `C^∞(M)`: at each point `x` it
takes the differentials of `f₁, …, fₖ` to `D(f₁, …, fₖ)(x)`
(`AlternatingMap.toMultivectorField_apply_mvfderiv`). -/
def _root_.AlternatingMap.toMultivectorField (D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (hD : D ∈ Der[k]) : MultivectorField I M k :=
  D.toMultivectorFieldOfDependsOnMVFDeriv fun _ _ _ h ↦ apply_eq_of_mvfderiv_eq hD h

/-- The multivector field of a multiderivation `D` takes the differentials of `f₁, …, fₖ` at `x`
to `D(f₁, …, fₖ)(x)`. -/
@[simp]
theorem _root_.AlternatingMap.toMultivectorField_apply_mvfderiv (hD : D ∈ Der[k])
    (f : Fin k → C^∞⟮I, M; ℝ⟯) (x : M) :
    D.toMultivectorField hD x (fun i ↦ mvfderiv I (f i) x) = D f x :=
  fibreMap_apply_mvfderiv (fun _ _ _ h ↦ apply_eq_of_mvfderiv_eq hD h) f x

@[simp]
theorem multiderivation_toMultivectorField (hD : D ∈ Der[k]) :
    (D.toMultivectorField hD).multiderivation = D := by
  ext f x
  simp

omit [BoundarylessManifold I M] in
/-- **A multivector field is determined by its multiderivation**, as every covector at a point is
the differential there of a smooth function
(`TauCeti.MultivectorField.eq_of_evalAlternating_mvfderivDerivation_eq`). -/
theorem multiderivation_injective :
    Injective (multiderivation : MultivectorField I M k → _) := fun P Q h ↦
  eq_of_evalAlternating_mvfderivDerivation_eq fun f ↦ by
    ext x
    simpa using congr($h f x)

omit [BoundarylessManifold I M] in
/-- A multivector field is recovered from its multiderivation, also on a manifold with boundary. -/
@[simp]
theorem _root_.AlternatingMap.toMultivectorFieldOfDependsOnMVFDeriv_multiderivation
    (P : MultivectorField I M k) :
    P.multiderivation.toMultivectorFieldOfDependsOnMVFDeriv
      (dependsOnMVFDeriv_multiderivation P) = P :=
  multiderivation_injective (by simp)

omit [BoundarylessManifold I M] in
/-- A degree-one multivector field whose multiderivation differentiates along a vector field `V`
corresponds to `V`. -/
theorem degreeOneEquiv_eq_of_multiderivation (R : MultivectorField I M 1)
    (V : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : ∀ g x, R.multiderivation ![g] x = mvfderiv I g x (V x)) : degreeOneEquiv I M R = V := by
  have hR : R = (degreeOneEquiv I M).symm V := multiderivation_injective <| by
    ext f x
    rw [show f = ![f 0] from funext fun i ↦ by rw [Matrix.cons_val_fin_one, Subsingleton.elim i 0],
      h, multiderivation_one_apply,
      LinearEquiv.apply_symm_apply]
  rw [hR, LinearEquiv.apply_symm_apply]

@[simp]
theorem _root_.AlternatingMap.toMultivectorField_multiderivation (P : MultivectorField I M k) :
    P.multiderivation.toMultivectorField P.multiderivation_mem = P :=
  multiderivation_injective (by simp)

variable (I M k) in
/-- **Multivector fields are multiderivations.** On a finite-dimensional, Hausdorff, boundaryless
manifold, `k`-vector fields are `C^∞(M)`-linearly equivalent to the alternating multiderivations
of degree `k` of `C^∞(M)`, by `P ↦ ((fᵢ) ↦ P(df₁, …, dfₖ))`. -/
def multiderivationEquiv : MultivectorField I M k ≃ₗ[C^∞⟮I, M; ℝ⟯] Der[k] where
  toFun P := ⟨P.multiderivation, P.multiderivation_mem⟩
  map_add' P Q := Subtype.ext (multiderivation_add P Q)
  map_smul' u P := Subtype.ext (multiderivation_smul u P)
  invFun D := D.val.toMultivectorField D.property
  left_inv := AlternatingMap.toMultivectorField_multiderivation
  right_inv D := Subtype.ext (multiderivation_toMultivectorField D.property)

@[simp]
theorem coe_multiderivationEquiv_apply (P : MultivectorField I M k) :
    (multiderivationEquiv I M k P : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯) =
      P.multiderivation :=
  (rfl)

@[simp]
theorem multiderivationEquiv_symm_apply (D : Der[k]) :
    (multiderivationEquiv I M k).symm D = D.val.toMultivectorField D.property :=
  (rfl)

end Reconstruction

end TauCeti.MultivectorField
