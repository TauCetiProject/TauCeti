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
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousAlternatingMap
import TauCeti.Geometry.Manifold.ContMDiffMap.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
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
multiderivation on the functions `w ∘ F`, where `w` is a model covector and `F` a globally smooth
map with the germ of an extended chart, and these functions also show that it is smooth.

## Main definitions

* `TauCeti.MultivectorField.multiderivation`: the multiderivation `(fᵢ) ↦ P(df₁, …, dfₖ)`.
* `TauCeti.MultivectorField.ofMultiderivation`: the multivector field of an alternating
  multiderivation.
* `TauCeti.MultivectorField.multiderivationEquiv`: the `C^∞(M)`-linear equivalence between
  `k`-vector fields and alternating multiderivations of degree `k`.

## Main results

* `TauCeti.MultivectorField.apply_eq_of_mvfderiv_eq`: the value of an alternating multiderivation
  at `x` only depends on the differentials of its arguments at `x`.
* `TauCeti.MultivectorField.ofMultiderivation_apply_mvfderiv`: the multivector field of a
  multiderivation `D` takes the differentials of `f₁, …, fₖ` at `x` to `D(f₁, …, fₖ)(x)`.
* `TauCeti.MultivectorField.multiderivation_injective`: a multivector field is determined by its
  multiderivation.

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

/-! ### Tensoriality of multiderivations -/

section Tensoriality

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

/-- **Multiderivations are tensorial.** The value at `x` of an alternating multiderivation of
`C^∞(M)` only depends on the differentials of its arguments at `x`. -/
theorem apply_eq_of_mvfderiv_eq {D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯}
    (hD : D ∈ Der[k]) {f f' : Fin k → C^∞⟮I, M; ℝ⟯} {x : M}
    (h : ∀ i, mvfderiv I (f i) x = mvfderiv I (f' i) x) : D f x = D f' x := by
  classical
  -- Replace the arguments of `f` by those of `f'` over a growing set `q` of indices.
  suffices ∀ q : Finset (Fin k), D (fun i ↦ if i ∈ q then f' i else f i) x = D f x by
    simpa using (this Finset.univ).symm
  intro q
  induction q using Finset.induction_on with
  | empty => simp
  | @insert j q hj ih =>
    let w : Fin k → C^∞⟮I, M; ℝ⟯ := fun i ↦ if i ∈ q then f' i else f i
    have hw : (fun i ↦ if i ∈ insert j q then f' i else f i) = update w j (f' j) := by
      funext i
      by_cases hij : i = j <;> simp_all [w]
    have hself : update w j (f j) = w := by
      funext i
      by_cases hij : i = j <;> simp_all [w]
    -- In the argument `j`, `D` is a derivation: the derivative along a vector field.
    have hstep : D (update w j (f' j)) x = D (update w j (f j)) x := by
      rw [← AlternatingMap.derivationAt_apply D hD, ← AlternatingMap.derivationAt_apply D hD,
        ← Derivation.mvfderiv_vectorField, ← Derivation.mvfderiv_vectorField, h j]
    rw [hw, hstep, hself, ih]

end Tensoriality

/-! ### The multivector field of a multiderivation -/

section ChartLift

variable [FiniteDimensional ℝ E] [T2Space M]

variable (I)

/-- A globally smooth map with the germ of the extended chart at `x`. -/
private def chartMap (x : M) : C^∞⟮I, M; 𝓘(ℝ, E), E⟯ :=
  (exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x).choose

private theorem chartMap_eventuallyEq (x : M) :
    (chartMap I x : M → E) =ᶠ[𝓝 x] extChartAt I x :=
  (exists_contMDiffMap_eventuallyEq_extChartAt (I := I) x).choose_spec

/-- Model covectors as smooth functions: `w ↦ w ∘ F`, where `F` has the germ of the extended chart
at `x`. -/
private def chartLift (x : M) : (E →L[ℝ] ℝ) →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ where
  toFun w := ⟨w ∘ chartMap I x, w.contMDiff.comp (chartMap I x).contMDiff⟩
  -- Both sides are `y ↦ (w + w') (F y)` and `y ↦ c • w (F y)`, as smooth functions are added and
  -- scaled pointwise.
  map_add' w w' := ContMDiffMap.ext fun y ↦ w.add_apply w' (chartMap I x y)
  map_smul' c w := ContMDiffMap.ext fun y ↦ w.smul_apply c (chartMap I x y)

private theorem coe_chartLift (x : M) (w : E →L[ℝ] ℝ) :
    (chartLift I x w : M → ℝ) = w ∘ chartMap I x :=
  (rfl)

/-- Near `x₀`, the differential of `w ∘ F` is `w` read through the tangent trivialization. -/
private theorem eventually_mvfderiv_chartLift (x₀ : M) :
    ∀ᶠ y in 𝓝 x₀, ∀ w : E →L[ℝ] ℝ, mvfderiv I (chartLift I x₀ w) y =
      w ∘L (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ y := by
  have hsource : ∀ᶠ y in 𝓝 x₀, y ∈ (chartAt H x₀).source :=
    (chartAt H x₀).open_source.mem_nhds (mem_chart_source H x₀)
  filter_upwards [(chartMap_eventuallyEq I x₀).eventuallyEq_nhds, hsource] with y hFy hy w
  have hFd : MDiffAt (chartMap I x₀ : M → E) y :=
    (chartMap I x₀).contMDiff.mdifferentiable (by simp) y
  ext v
  rw [coe_chartLift, w.mvfderiv_comp_apply hFd, hFy.mvfderiv_eq,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    ← TangentBundle.continuousLinearMapAt_trivializationAt hy, ContinuousLinearMap.comp_apply]
  -- The two sides differ only in reading the tangent space at `y` as the model space `E`.
  rfl

/-- At `x₀`, the differential of `w ∘ F` is `w`. -/
private theorem mvfderiv_chartLift_self (x₀ : M) (w : E →L[ℝ] ℝ) (v : TangentSpace I x₀) :
    mvfderiv I (chartLift I x₀ w) x₀ v = w v := by
  rw [(eventually_mvfderiv_chartLift I x₀).self_of_nhds w, ContinuousLinearMap.comp_apply,
    Manifold.continuousLinearMapAt_trivializationAt_self]

/-- Near `x₀`, the cotangent trivialization at `x₀` reads a model covector `w` as the differential
of `w ∘ F`. -/
private theorem eventually_symmL_eq_mvfderiv_chartLift (x₀ : M) :
    ∀ᶠ y in 𝓝 x₀, ∀ w : E →L[ℝ] ℝ,
      (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀).symmL ℝ y w =
        mvfderiv I (chartLift I x₀ w) y := by
  have hbase : ∀ᶠ y in 𝓝 x₀, y ∈ (trivializationAt (E →L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀).baseSet :=
    (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' x₀)
  filter_upwards [eventually_mvfderiv_chartLift I x₀, hbase] with y hy hb w
  have hb' : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet := by
    simpa using hb
  -- The trivialization reads the differential of `w ∘ F` as `w`.
  have hcoord : Trivialization.continuousLinearMapAt ℝ
      (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x₀) y
      (mvfderiv I (chartLift I x₀ w) y) = w := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hb, hom_trivializationAt_apply,
      hy w]
    ext u
    simp [ContinuousLinearMap.inCoordinates, Trivialization.continuousLinearMapAt_symmL _ hb']
  conv_lhs => rw [← hcoord]
  exact Trivialization.symmL_continuousLinearMapAt (R := ℝ) _ hb _

end ChartLift

section Reconstruction

variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]

variable (D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯)

/-- The value at `x` of the multivector field of a multiderivation `D`: a model covector `w` is
sent to the function `w ∘ F`, whose differential at `x` is `w`. -/
private def fibreMap (x : M) : (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin k]→L[ℝ] ℝ :=
  (AlternatingMap.toContinuousAlternatingMap
    (((ContMDiffMap.evalAlgHom x : C^∞⟮I, M; ℝ⟯ →ₐ[ℝ] ℝ).toLinearMap.compAlternatingMap
      D).compLinearMap (chartLift I x))).compContinuousLinearMap
    ((trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x).continuousLinearMapAt
      ℝ x)

variable {D}

omit [BoundarylessManifold I M] in
private theorem fibreMap_apply (x : M) (α : Fin k → TangentSpace I x →L[ℝ] ℝ) :
    fibreMap D x α = D (fun i ↦ chartLift I x (Trivialization.continuousLinearMapAt ℝ
      (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x) x (α i))) x := by
  simp only [fibreMap, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    AlternatingMap.coe_toContinuousAlternatingMap, AlternatingMap.compLinearMap_apply,
    LinearMap.compAlternatingMap_apply, AlgHom.toLinearMap_apply, ContMDiffMap.evalAlgHom_apply,
    Function.comp_def]

private theorem fibreMap_apply_mvfderiv (hD : D ∈ Der[k]) (f : Fin k → C^∞⟮I, M; ℝ⟯) (x : M) :
    fibreMap D x (fun i ↦ mvfderiv I (f i) x) = D f x := by
  rw [fibreMap_apply]
  refine apply_eq_of_mvfderiv_eq hD fun i ↦ ?_
  ext v
  rw [mvfderiv_chartLift_self, CotangentBundle.continuousLinearMapAt_trivializationAt_self]
  -- The two sides differ only in reading the cotangent space at `x` as the model dual `E →L[ℝ] ℝ`.
  rfl

/-- The multivector field of an alternating multiderivation `D` of `C^∞(M)`: at each point `x` it
takes the differentials of `f₁, …, fₖ` to `D(f₁, …, fₖ)(x)`
(`TauCeti.MultivectorField.ofMultiderivation_apply_mvfderiv`). -/
def ofMultiderivation (D : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯) (hD : D ∈ Der[k]) :
    MultivectorField I M k where
  toFun := fibreMap D
  contMDiff_toFun x₀ := by
    rw [contMDiffAt_continuousAlternatingMap_bundle]
    refine ⟨contMDiffAt_id, TauCeti.contMDiffAt_continuousAlternatingMap_apply.2 fun w ↦ ?_⟩
    -- In the trivialization at `x₀`, the coordinates are the values of `D` on functions `w ∘ F`.
    refine (D fun i ↦ chartLift I x₀ (w i)).contMDiff.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_symmL_eq_mvfderiv_chartLift I x₀] with y hy
    have hw : (fun i ↦ (trivializationAt (E →L[ℝ] ℝ) (fun x : M ↦ TangentSpace I x →L[ℝ] ℝ)
        x₀).symmL ℝ y (w i)) = fun i ↦ mvfderiv I (chartLift I x₀ (w i)) y :=
      funext fun i ↦ hy (w i)
    simp [ContinuousAlternatingMap.inCoordinates, Function.comp_def, hw,
      fibreMap_apply_mvfderiv hD]

/-- The multivector field of a multiderivation `D` takes the differentials of `f₁, …, fₖ` at `x`
to `D(f₁, …, fₖ)(x)`. -/
@[simp]
theorem ofMultiderivation_apply_mvfderiv (hD : D ∈ Der[k]) (f : Fin k → C^∞⟮I, M; ℝ⟯) (x : M) :
    ofMultiderivation D hD x (fun i ↦ mvfderiv I (f i) x) = D f x :=
  fibreMap_apply_mvfderiv hD f x

@[simp]
theorem multiderivation_ofMultiderivation (hD : D ∈ Der[k]) :
    (ofMultiderivation D hD).multiderivation = D := by
  ext f x
  simp

omit [BoundarylessManifold I M] in
/-- **A multivector field is determined by its multiderivation**, as every covector at a point is
the differential there of a smooth function. -/
theorem multiderivation_injective :
    Injective (multiderivation : MultivectorField I M k → _) := by
  intro P Q h
  ext x v
  choose g hg using fun i ↦ exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) (v i)
  have hv : v = fun i ↦ mvfderiv I (g i) x := funext fun i ↦ (hg i).2.symm
  rw [hv, ← multiderivation_apply, ← multiderivation_apply, h]

@[simp]
theorem ofMultiderivation_multiderivation (P : MultivectorField I M k) :
    ofMultiderivation P.multiderivation P.multiderivation_mem = P :=
  multiderivation_injective (by simp)

variable (I M k) in
/-- **Multivector fields are multiderivations.** On a finite-dimensional, Hausdorff, boundaryless
manifold, `k`-vector fields are `C^∞(M)`-linearly equivalent to the alternating multiderivations
of degree `k` of `C^∞(M)`, by `P ↦ ((fᵢ) ↦ P(df₁, …, dfₖ))`. -/
def multiderivationEquiv : MultivectorField I M k ≃ₗ[C^∞⟮I, M; ℝ⟯] Der[k] where
  toFun P := ⟨P.multiderivation, P.multiderivation_mem⟩
  map_add' P Q := Subtype.ext (multiderivation_add P Q)
  map_smul' u P := Subtype.ext (multiderivation_smul u P)
  invFun D := ofMultiderivation D D.property
  left_inv := ofMultiderivation_multiderivation
  right_inv D := Subtype.ext (multiderivation_ofMultiderivation D.property)

@[simp]
theorem coe_multiderivationEquiv_apply (P : MultivectorField I M k) :
    (multiderivationEquiv I M k P : C^∞⟮I, M; ℝ⟯ [⋀^Fin k]→ₗ[ℝ] C^∞⟮I, M; ℝ⟯) =
      P.multiderivation :=
  (rfl)

@[simp]
theorem multiderivationEquiv_symm_apply (D : Der[k]) :
    (multiderivationEquiv I M k).symm D = ofMultiderivation D D.property :=
  (rfl)

end Reconstruction

end TauCeti.MultivectorField
