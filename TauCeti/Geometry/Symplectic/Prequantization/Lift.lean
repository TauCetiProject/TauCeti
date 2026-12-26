/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Circle
public import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.VectorField
public import TauCeti.Geometry.Symplectic.Prequantization.Equivariant
public import TauCeti.Geometry.Symplectic.Prequantization.Operator

/-!
# The prequantum lift of a function

Let `A` be a connection form on a principal circle bundle `π : P → M`, read as a real form
`a` through the coordinate of the Lie algebra of the circle that sends the generator `ξ` of
`t ↦ exp (i t)` to `1`, so that `a(V) = 1` on the vertical generator `V`, the fundamental vector
field of `ξ`. Let `σ` be a two-form on `M` and `ℏ` a real number. The **prequantum lift** of a
real function `f` on `M` is the vector field

`Y_f = -(X_f)^hor + (f / ℏ) V`

on `P` (`TauCeti.PrincipalBundle.IsConnectionForm.prequantumLift`), where `X_f` is the
Hamiltonian vector field of `f` for `σ`, normalized by `ι_{X_f} σ = df`, and `(X_f)^hor` is its
horizontal lift. This is Kostant's lift of the Hamiltonian symmetry `f` of a symplectic manifold
to its prequantum circle bundle; up to the factor `-iℏ`, its action on equivariant functions is
the prequantum operator of `f`.

* **Characterization.** `Y_f` projects to `-X_f` and takes the connection value `f / ℏ`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_proj_prequantumLift`,
  `TauCeti.PrincipalBundle.IsConnectionForm.circleGroupLieAlgebraEquiv_apply_prequantumLift`), and
  it is the only tangent
  vector with these two properties
  (`TauCeti.PrincipalBundle.IsConnectionForm.eq_prequantumLift_iff`): a tangent vector is
  determined by its projection and its connection value
  (`TauCeti.PrincipalBundle.IsConnectionForm.eq_of_mfderiv_proj_eq_of_apply_eq`).
* **Linearity and constants.** `Y_f` is real-linear in `f` on differentiable functions
  (`TauCeti.PrincipalBundle.IsConnectionForm.prequantumLift_add`,
  `TauCeti.PrincipalBundle.IsConnectionForm.prequantumLift_sub`,
  `TauCeti.PrincipalBundle.IsConnectionForm.prequantumLift_const_smul`), and it commutes with
  negation (`TauCeti.PrincipalBundle.IsConnectionForm.prequantumLift_neg`). A constant `c` lifts to
  the vertical field `(c / ℏ) V` (`TauCeti.PrincipalBundle.IsConnectionForm.prequantumLift_const`),
  and adding `c` to `f` adds `(c / ℏ) V` to its lift
  (`TauCeti.PrincipalBundle.IsConnectionForm.prequantumLift_add_const`).
* **Regularity.** If `f` and `X_f` are `C^n`, so is `Y_f`, at a point
  (`TauCeti.PrincipalBundle.IsConnectionForm.contMDiffAt_prequantumLift`) and globally
  (`TauCeti.PrincipalBundle.IsConnectionForm.contMDiff_prequantumLift`).
* **Circle invariance.** Right translations preserve `Y_f`
  (`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_prequantumLift`): they commute with
  the projection and, the circle being commutative, preserve the connection.
* **Prequantum operators.** On the trivial bundle `M × U(1)` with the exact prequantum connection
  `a = dt - π^* θ / ℏ` (`TauCeti.exactPrequantumConnectionForm`), the lift acts on the equivariant
  function `s♯ (x, z) = z s(x)` of a section of the exact prequantum line `∇ = d + iθ/ℏ` by
  `Y_f s♯ = (-∇_{X_f} s + i (f / ℏ) s)♯`
  (`TauCeti.mvfderiv_circleEquivariantFunction_prequantumLift`). Hence, for `ℏ ≠ 0`, the prequantum
  operator `Q_f = iℏ ∇_{X_f} + f` is `-iℏ Y_f` on equivariant functions,
  `(Q_f s)♯ = -iℏ Y_f s♯` (`TauCeti.circleEquivariantFunction_prequantumOperator`).

## Main definitions

* `TauCeti.PrincipalBundle.IsConnectionForm.prequantumLift`: the lift `-(X_f)^hor + (f / ℏ) V`.

## Main results

* `TauCeti.PrincipalBundle.IsConnectionForm.eq_prequantumLift_iff`: the lift is the unique vector
  projecting to `-X_f` with connection value `f / ℏ`.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_op_smul_prequantumLift`: it is invariant
  under the circle action.
* `TauCeti.circleEquivariantFunction_prequantumOperator`: `(Q_f s)♯ = -iℏ Y_f s♯` on the exact
  prequantum circle bundle.

## References

* B. Kostant, *Quantization and unitary representations*, in Lectures in Modern Analysis and
  Applications III, Lecture Notes in Mathematics 170, Springer, 1970, 87–208.
* M. Schottenloher, *Lecture Notes on Geometric Quantization*, version 15.6, Theorem 7.8, p. 99,
  and Proposition 7.10, p. 101 (the operator/lift dictionary), with the conjugate line convention
  and curvature scale `1/ℏ`.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite
open scoped ContDiff Manifold

namespace TauCeti

namespace PrincipalBundle.IsConnectionForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {A : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) (EuclideanSpace ℝ (Fin 1)) 1}
  (hA : IsConnectionForm A) (σ : SmoothTwoForm I M) (ℏ : ℝ)

/-- The vertical generator `V` of the principal circle bundle: the fundamental vector field of the
generator of `t ↦ exp (i t)`. -/
local notation "V" =>
  rightFundamentalVectorField (I := 𝓡 1) (G := Circle) (M := ManifoldTotalSpace Circle P)
    (I.prod (𝓡 1)) circleGroupLieAlgebraGenerator

/-- The base projection of the principal circle bundle. -/
local notation "πP" => ManifoldTotalSpace.proj Circle P

/-- The **prequantum lift** `Y_f = -(X_f)^hor + (f / ℏ) V` of a real function `f` on the base of a
principal circle bundle with connection form `A`: the horizontal lift of `-X_f`, for the
Hamiltonian vector field `X_f` of `f` for `σ`, plus `f / ℏ` times the vertical generator `V`, the
fundamental vector field of the generator of `t ↦ exp (i t)`. It is the unique vector field
projecting to `-X_f` on which the real connection form takes the value `f / ℏ`
(`TauCeti.PrincipalBundle.IsConnectionForm.eq_prequantumLift_iff`). The formula is defined at all
real scales, with Lean's totalized division. -/
def prequantumLift (f : M → ℝ) (p : ManifoldTotalSpace Circle P) :
    TangentSpace (I.prod (𝓡 1)) p :=
  -hA.isEhresmannConnection.horizontalLiftField (σ.hamiltonianVectorField f) p +
    (f (πP p) / ℏ) • V p

/-- The prequantum lift unfolds as the horizontal lift of `-X_f` plus `f / ℏ` times the vertical
generator. -/
theorem prequantumLift_def (f : M → ℝ) (p : ManifoldTotalSpace Circle P) :
    hA.prequantumLift σ ℏ f p =
      -hA.isEhresmannConnection.horizontalLiftField (σ.hamiltonianVectorField f) p +
        (f (πP p) / ℏ) • V p :=
  (rfl)

/-- **The prequantum lift projects to `-X_f`.** -/
@[simp]
theorem mfderiv_proj_prequantumLift (f : M → ℝ) (p : ManifoldTotalSpace Circle P) :
    mfderiv (I.prod (𝓡 1)) I πP p (hA.prequantumLift σ ℏ f p) =
      -σ.hamiltonianVectorField f (πP p) := by
  rw [prequantumLift_def, map_add, map_neg, IsEhresmannConnection.mfderiv_horizontalLiftField,
    map_smul]
  exact add_eq_left.2 (by
    rw [mfderiv_proj_rightFundamentalVectorField (IB := I) (IG := 𝓡 1) p _, smul_zero])

/-- **The connection value of the prequantum lift**: read through the coordinate of the Lie
algebra of the circle that sends the generator of `t ↦ exp (i t)` to `1`, the connection takes
the value `f / ℏ` on `Y_f`. In the real normalization `a(V) = 1`, this is `a(Y_f) = π^* (f / ℏ)`. -/
@[simp]
theorem circleGroupLieAlgebraEquiv_apply_prequantumLift (f : M → ℝ)
    (p : ManifoldTotalSpace Circle P) :
    circleGroupLieAlgebraEquiv (A.val p ![hA.prequantumLift σ ℏ f p]) = f (πP p) / ℏ := by
  have hhor := mem_horizontalDistribution.1
    (neg_mem (hA.isEhresmannConnection.horizontalLiftField_mem (σ.hamiltonianVectorField f) p))
  rw [prequantumLift_def, ContinuousAlternatingMap.vecCons_add, hhor, zero_add,
    ContinuousAlternatingMap.vecCons_smul, map_smul,
    hA.circleGroupLieAlgebraEquiv_apply_rightFundamentalVectorField_circleGroupLieAlgebraGenerator,
    smul_eq_mul, mul_one]

/-- **Uniqueness of the prequantum lift.** A tangent vector at `p` is the prequantum lift of `f`
exactly when it projects to `-X_f` and the real connection form takes the value `f / ℏ` on it. -/
theorem eq_prequantumLift_iff {f : M → ℝ} {p : ManifoldTotalSpace Circle P}
    {w : TangentSpace (I.prod (𝓡 1)) p} :
    w = hA.prequantumLift σ ℏ f p ↔
      mfderiv (I.prod (𝓡 1)) I πP p w = -σ.hamiltonianVectorField f (πP p) ∧
        circleGroupLieAlgebraEquiv (A.val p ![w]) = f (πP p) / ℏ := by
  refine ⟨?_, fun ⟨hπ, ha⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨hA.mfderiv_proj_prequantumLift σ ℏ f p,
      hA.circleGroupLieAlgebraEquiv_apply_prequantumLift σ ℏ f p⟩
  exact hA.eq_of_mfderiv_proj_eq_of_apply_eq
    (hπ.trans (hA.mfderiv_proj_prequantumLift σ ℏ f p).symm)
    (circleGroupLieAlgebraEquiv.injective
      (ha.trans (hA.circleGroupLieAlgebraEquiv_apply_prequantumLift σ ℏ f p).symm))

/-- A vector field on the total space is the prequantum lift of `f` exactly when, at every point,
it projects to `-X_f` and the real connection form takes the value `f / ℏ` on it. -/
theorem eq_prequantumLift_iff_forall {f : M → ℝ}
    {Y : Π p : ManifoldTotalSpace Circle P, TangentSpace (I.prod (𝓡 1)) p} :
    Y = hA.prequantumLift σ ℏ f ↔ ∀ p,
      mfderiv (I.prod (𝓡 1)) I πP p (Y p) = -σ.hamiltonianVectorField f (πP p) ∧
        circleGroupLieAlgebraEquiv (A.val p ![Y p]) = f (πP p) / ℏ :=
  funext_iff.trans (forall_congr' fun _ ↦ hA.eq_prequantumLift_iff σ ℏ)

/-- **Regularity of the prequantum lift.** If a function `f` and its Hamiltonian vector field are
`C^n` at the base point of `p`, for `n ≤ ∞`, then the prequantum lift of `f` is `C^n` at `p`. -/
theorem contMDiffAt_prequantumLift {n : ℕ∞ω} (hn : n ≤ ∞) {f : M → ℝ}
    {p : ManifoldTotalSpace Circle P} (hf : ContMDiffAt I 𝓘(ℝ) n f (πP p))
    (hX : ContMDiffAt I I.tangent n (T% (σ.hamiltonianVectorField f)) (πP p)) :
    ContMDiffAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent n (T% (hA.prequantumLift σ ℏ f)) p := by
  have hπ : ContMDiffAt (I.prod (𝓡 1)) I ∞ πP p :=
    ManifoldTotalSpace.contMDiff_proj ∞ Circle P I (𝓡 1) p
  have hn1 : n + 1 ≤ ∞ := by simpa using add_le_add_left hn 1
  -- The horizontal lift of `X_f`, along the connection read at regularity `n`.
  have hhor := (hA.isEhresmannConnection.of_le hn).contMDiffAt_horizontalLiftField hπ hn1 hX
  rw [hA.isEhresmannConnection.horizontalLiftField_of_le hn] at hhor
  -- The vertical part `(f ∘ π / ℏ) V`.
  have hV : ContMDiffAt (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent n (T% V) p :=
    (contMDiff_rightFundamentalVectorField (n := ∞) hn1 _).contMDiffAt
  have hfπ : ContMDiffAt (I.prod (𝓡 1)) 𝓘(ℝ) n (fun q ↦ f (πP q) / ℏ) p :=
    (hf.comp p (hπ.of_le hn)).div_const ℏ
  exact hhor.neg_section.add_section (hfπ.smul_section hV)

/-- **Global regularity of the prequantum lift.** If a function `f` and its Hamiltonian vector field
are `C^n`, for `n ≤ ∞`, then the prequantum lift of `f` is a `C^n` vector field. -/
theorem contMDiff_prequantumLift {n : ℕ∞ω} (hn : n ≤ ∞) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) n f)
    (hX : ContMDiff I I.tangent n (T% (σ.hamiltonianVectorField f))) :
    ContMDiff (I.prod (𝓡 1)) (I.prod (𝓡 1)).tangent n (T% (hA.prequantumLift σ ℏ f)) :=
  fun _ ↦ hA.contMDiffAt_prequantumLift σ ℏ hn (hf _) (hX _)

/-! ### Linearity and constants -/

/-- **A constant lifts to a vertical field**: the prequantum lift of the constant `c` is `c / ℏ`
times the vertical generator `V`. -/
@[simp]
theorem prequantumLift_const (c : ℝ) :
    hA.prequantumLift σ ℏ (fun _ ↦ c) = (c / ℏ) • V := by
  funext p
  rw [prequantumLift_def, SmoothTwoForm.hamiltonianVectorField_const,
    IsEhresmannConnection.horizontalLiftField_zero, Pi.zero_apply, neg_zero, zero_add,
    Pi.smul_apply]

/-- The prequantum lift of the zero function vanishes. -/
@[simp]
theorem prequantumLift_zero : hA.prequantumLift σ ℏ 0 = 0 := by
  rw [Pi.zero_def, prequantumLift_const, zero_div, zero_smul]

/-- **Adding a constant to the function adds a vertical field to its lift**:
`Y_{f + c} = Y_f + (c / ℏ) V`. -/
@[simp]
theorem prequantumLift_add_const (f : M → ℝ) (c : ℝ) :
    hA.prequantumLift σ ℏ (fun x ↦ f x + c) = hA.prequantumLift σ ℏ f + (c / ℏ) • V := by
  funext p
  rw [prequantumLift_def, SmoothTwoForm.hamiltonianVectorField_add_const, Pi.add_apply,
    prequantumLift_def, Pi.smul_apply, add_div, add_smul, add_assoc]

/-- The prequantum lift is additive at a point over which both functions are differentiable. -/
theorem prequantumLift_add {f g : M → ℝ} {p : ManifoldTotalSpace Circle P}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p)) (hg : MDifferentiableAt I 𝓘(ℝ) g (πP p)) :
    hA.prequantumLift σ ℏ (f + g) p = hA.prequantumLift σ ℏ f p + hA.prequantumLift σ ℏ g p := by
  refine ((hA.eq_prequantumLift_iff σ ℏ).2 ⟨?_, ?_⟩).symm
  · rw [map_add, mfderiv_proj_prequantumLift, mfderiv_proj_prequantumLift,
      SmoothTwoForm.hamiltonianVectorField_add hf hg, neg_add]
  · rw [ContinuousAlternatingMap.vecCons_add, map_add,
      circleGroupLieAlgebraEquiv_apply_prequantumLift,
      circleGroupLieAlgebraEquiv_apply_prequantumLift, Pi.add_apply, add_div]

/-- The prequantum lift commutes with multiplication of the function by a real constant. -/
@[simp]
theorem prequantumLift_const_smul (c : ℝ) (f : M → ℝ) :
    hA.prequantumLift σ ℏ (c • f) = c • hA.prequantumLift σ ℏ f := by
  refine ((hA.eq_prequantumLift_iff_forall σ ℏ).2 fun p ↦ ⟨?_, ?_⟩).symm
  · rw [Pi.smul_apply, map_smul, mfderiv_proj_prequantumLift,
      SmoothTwoForm.hamiltonianVectorField_const_smul, smul_neg]
  · rw [Pi.smul_apply, ContinuousAlternatingMap.vecCons_smul, map_smul,
      circleGroupLieAlgebraEquiv_apply_prequantumLift, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_assoc]

/-- The prequantum lift commutes with negation of the function. -/
@[simp]
theorem prequantumLift_neg (f : M → ℝ) :
    hA.prequantumLift σ ℏ (-f) = -hA.prequantumLift σ ℏ f := by
  rw [← neg_one_smul ℝ f, prequantumLift_const_smul, neg_one_smul]

/-- The prequantum lift is subtractive at a point over which both functions are differentiable. -/
theorem prequantumLift_sub {f g : M → ℝ} {p : ManifoldTotalSpace Circle P}
    (hf : MDifferentiableAt I 𝓘(ℝ) f (πP p)) (hg : MDifferentiableAt I 𝓘(ℝ) g (πP p)) :
    hA.prequantumLift σ ℏ (f - g) p = hA.prequantumLift σ ℏ f p - hA.prequantumLift σ ℏ g p := by
  rw [sub_eq_add_neg, hA.prequantumLift_add σ ℏ hf hg.neg, prequantumLift_neg, Pi.neg_apply,
    sub_eq_add_neg]

/-! ### Circle invariance -/

/-- **The prequantum lift is invariant under the circle action**: the derivative of right
translation by `g` carries `Y_f` at `p` to `Y_f` at `p g`. -/
theorem mfderiv_op_smul_prequantumLift (f : M → ℝ) (g : Circle)
    (p : ManifoldTotalSpace Circle P) :
    mfderiv (I.prod (𝓡 1)) (I.prod (𝓡 1)) (fun y ↦ op g • y) p (hA.prequantumLift σ ℏ f p) =
      hA.prequantumLift σ ℏ f (op g • p) := by
  refine (hA.eq_prequantumLift_iff σ ℏ).2 ⟨?_, ?_⟩
  · rw [mfderiv_proj_mfderiv_op_smul, mfderiv_proj_prequantumLift, ManifoldTotalSpace.proj_smul]
  · -- The adjoint action of the commutative circle is the identity, so the connection is
    -- invariant under right translations.
    have h : A.val (op g • p)
        ![mfderiv (I.prod (𝓡 1)) (I.prod (𝓡 1)) (fun y ↦ op g • y) p (hA.prequantumLift σ ℏ f p)] =
        A.val p ![hA.prequantumLift σ ℏ f p] :=
      (hA.apply_mfderiv_op_smul g p _).trans
        (Lie.adjointContinuousLinearMap_apply_of_isMulCommutative _ _)
    rw [h, circleGroupLieAlgebraEquiv_apply_prequantumLift, ManifoldTotalSpace.proj_smul]

end PrincipalBundle.IsConnectionForm

/-! ### The exact prequantum circle bundle -/

section Exact

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (θ : SmoothForm I M ℝ 1) (σ : SmoothTwoForm I M) (ℏ : ℝ)

/-- The total space of the trivial circle bundle over `M`. -/
local notation "P" => ManifoldTotalSpace Circle (Bundle.Trivial M Circle)

/-- The base projection of the trivial circle bundle over `M`. -/
local notation "πP" => ManifoldTotalSpace.proj Circle (Bundle.Trivial M Circle)

/-- The fibre coordinate `(x, z) ↦ z` of the trivial circle bundle over `M`. -/
local notation "zP" => ManifoldTotalSpace.trivialFiberCoord M Circle

/-- **The prequantum lift on equivariant functions.** On the exact prequantum circle bundle, with
connection `a = dt - π^* θ / ℏ`, the derivative of the equivariant function `s♯` of a section `s`
differentiable at the base point of `p = (x, z)`, along the prequantum lift `Y_f`, is

`Y_f s♯ (p) = z (-∇_{X_f} s + i (f / ℏ) s)(x)`,

for the exact prequantum connection `∇ = d + iθ/ℏ` on the line. -/
theorem mvfderiv_circleEquivariantFunction_prequantumLift (f : M → ℝ) {s : M → ℂ} {p : P}
    (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s (πP p)) :
    mvfderiv (I.prod (𝓡 1)) (circleEquivariantFunction s) p
        ((isConnectionForm_exactPrequantumConnectionForm θ ℏ).prequantumLift σ ℏ f p) =
      (zP p : ℂ) * (-exactPrequantumConnection θ ℏ s (πP p) (σ.hamiltonianVectorField f (πP p)) +
        (f (πP p) / ℏ : ℝ) * (Complex.I * s (πP p))) := by
  rw [mvfderiv_circleEquivariantFunction θ ℏ hs,
    PrincipalBundle.IsConnectionForm.circleGroupLieAlgebraEquiv_apply_prequantumLift,
    PrincipalBundle.IsConnectionForm.mfderiv_proj_prequantumLift, map_neg]

/-- **The prequantum operator is `-iℏ` times the prequantum lift.** For `ℏ ≠ 0`, the prequantum
operator `Q_f = iℏ ∇_{X_f} + f` of the exact prequantum line `∇ = d + iθ/ℏ` acts on equivariant
functions on the exact prequantum circle bundle as `-iℏ Y_f`: for a section `s` differentiable at
the base point of `p`,

`(Q_f s)♯ (p) = -iℏ Y_f s♯ (p)`. -/
theorem circleEquivariantFunction_prequantumOperator (hℏ : ℏ ≠ 0) (f : M → ℝ) {s : M → ℂ}
    {p : P} (hs : MDifferentiableAt I 𝓘(ℝ, ℂ) s (πP p)) :
    circleEquivariantFunction (σ.prequantumOperator (exactPrequantumConnection θ ℏ) ℏ f s) p =
      -Complex.I * ℏ * mvfderiv (I.prod (𝓡 1)) (circleEquivariantFunction s) p
        ((isConnectionForm_exactPrequantumConnectionForm θ ℏ).prequantumLift σ ℏ f p) := by
  rw [mvfderiv_circleEquivariantFunction_prequantumLift θ σ ℏ f hs,
    circleEquivariantFunction_apply, SmoothTwoForm.prequantumOperator_def]
  have hℏ' : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hℏ
  push_cast
  -- The only inputs are `i² = -1` and `ℏ (f / ℏ) = f`.
  have h : (ℏ : ℂ) * (f (πP p) / ℏ) = f (πP p) := mul_div_cancel₀ _ hℏ'
  linear_combination (zP p : ℂ) * ℏ * (f (πP p) / ℏ) * s (πP p) * Complex.I_sq -
    (zP p : ℂ) * s (πP p) * h

end Exact

end TauCeti
