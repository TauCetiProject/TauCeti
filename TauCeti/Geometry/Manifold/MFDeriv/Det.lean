/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Jacobi's formula on a manifold

Let `A` be a square-matrix-valued function on a manifold whose entries are differentiable at `x`,
with `A x` invertible. Then the determinant of `A` is differentiable at `x`, and along a tangent
vector `v` its derivative is given by Jacobi's formula

`d (det A) (v) = det (A x) * trace ((A x)⁻¹ * dA (v))`,

where `dA (v)` is the matrix of the derivatives of the entries of `A` along `v`. The statement
only involves derivatives of scalar functions, so no normed structure on matrices appears in it;
the proof reads `A` as a map into the product space of its entries and applies the flat formula
`Matrix.fderiv_det_apply`.

The determinant has every nonzero scalar as a regular value for a nonempty matrix index.
At the identity its model-valued derivative is the trace, with no completeness assumption.

## Main declarations

* `TauCeti.mvfderiv_det_apply`: Jacobi's formula along a manifold-valued map.
* `Matrix.mvfderiv_det_one`: the trace formula at the identity.
* `Matrix.isRegularValue_det`: nonzero values of the determinant are regular.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Chapter 7, Example 7.18(c),(e).
-/

public section

open scoped Manifold Matrix

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
/-- The determinant is manifold-differentiable at a point if all its entries are. -/
theorem _root_.MDifferentiableAt.matrix_det {A : M → Matrix n n 𝕜} {x : M}
    (hA : ∀ i j, MDifferentiableAt I 𝓘(𝕜) (fun y ↦ A y i j) x) :
    MDifferentiableAt I 𝓘(𝕜) (fun y ↦ (A y).det) x := by
  have hentries : MDifferentiableAt I 𝓘(𝕜, n → n → 𝕜) (fun y i j ↦ A y i j) x :=
    mdifferentiableAt_pi_space.2 fun i ↦ mdifferentiableAt_pi_space.2 (hA i)
  have hmatrix := (Matrix.ofContinuousLinearEquiv 𝕜).differentiable.comp_mdifferentiableAt hentries
  rw [Matrix.coe_ofContinuousLinearEquiv] at hmatrix
  have hof (y : M) : Matrix.of (fun i j ↦ A y i j) = A y := by
    ext i j
    simp only [Matrix.of_apply]
  simpa only [Function.comp_def, hof] using
    Matrix.differentiable_det.comp_mdifferentiableAt hmatrix

/-- The determinant of a matrix of manifold-differentiable scalar functions is
manifold-differentiable. -/
theorem _root_.MDifferentiable.matrix_det {A : M → Matrix n n 𝕜}
    (hA : ∀ i j, MDifferentiable I 𝓘(𝕜) (fun x ↦ A x i j)) :
    MDifferentiable I 𝓘(𝕜) (fun x ↦ (A x).det) :=
  fun x ↦ MDifferentiableAt.matrix_det fun i j ↦ hA i j x

open scoped Matrix.Norms.Operator in
/-- **Jacobi's formula on a manifold.** If the entries of a matrix-valued function `A` are
differentiable at `x` and `A x` has invertible determinant, then along a tangent vector `v` the
derivative of `det A` is `det (A x) * trace ((A x)⁻¹ * dA (v))`, where `dA (v)` is the matrix of
the derivatives of the entries of `A` along `v`. -/
theorem mvfderiv_det_apply {A : M → Matrix n n 𝕜} {x : M}
    (hA : ∀ i j, MDifferentiableAt I 𝓘(𝕜) (fun y ↦ A y i j) x) (hdet : IsUnit (A x).det)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (A y).det) x v =
      (A x).det * ((A x)⁻¹ * Matrix.of fun i j ↦ mvfderiv I (fun y ↦ A y i j) x v).trace := by
  -- Read `A` as the map `A'` into the product space `n → n → 𝕜` of its entries, and the
  -- determinant as a function on that space through the identification `L` with matrices.
  let A' : M → n → n → 𝕜 := fun y ↦ Matrix.of.symm (A y)
  let L : (n → n → 𝕜) →L[𝕜] Matrix n n 𝕜 :=
    (Matrix.ofContinuousLinearEquiv 𝕜).toContinuousLinearMap
  have hA'row (i : n) : MDifferentiableAt I 𝓘(𝕜, n → 𝕜) (fun y ↦ A' y i) x :=
    mdifferentiableAt_pi_space.2 fun j ↦ hA i j
  have hA' : MDifferentiableAt I 𝓘(𝕜, n → n → 𝕜) A' x := mdifferentiableAt_pi_space.2 hA'row
  have hentry (i j : n) : mvfderiv I (fun y ↦ A y i j) x v = mvfderiv I A' x v i j := by
    have h₁ := congrArg (fun f ↦ f v) (mvfderiv_apply hA' i)
    have h₂ := congrArg (fun f ↦ f v) (mvfderiv_apply (hA'row i) j)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h₁ h₂
    rw [← h₁]
    exact h₂
  -- `L` is the entrywise identification `Matrix.of`, as a continuous linear map.
  have hL (B : n → n → 𝕜) : L B = Matrix.of B :=
    congrFun (Matrix.coe_ofContinuousLinearEquiv 𝕜) B
  have hdet' : HasFDerivAt (fun B : n → n → 𝕜 ↦ (L B).det)
      ((fderiv 𝕜 (Matrix.det : Matrix n n 𝕜 → 𝕜) (A x)).comp L) (A' x) := by
    have h := (Matrix.differentiable_det (L (A' x))).hasFDerivAt.comp (A' x) L.hasFDerivAt
    rwa [hL, Equiv.apply_symm_apply] at h
  have hLA : (fun y ↦ (L (A' y)).det) = fun y ↦ (A y).det := funext fun y ↦ by
    have hAy : Matrix.of (A y).row = A y := by ext; simp only [Matrix.of_apply, Matrix.row_apply]
    simp [hL, A', hAy]
  have hcomp := mvfderiv_comp_apply_of_differentiableAt hdet'.differentiableAt hA' v
  rw [Function.comp_def, hLA] at hcomp
  rw [hcomp, hdet'.fderiv]
  simp only [hentry]
  generalize mvfderiv I A' x v = B
  rw [ContinuousLinearMap.comp_apply, hL, Matrix.fderiv_det_apply hdet]

end TauCeti

namespace Matrix

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant's model-valued differential at the identity is the matrix trace. -/
theorem mvfderiv_det_one (v : TangentSpace 𝓘(𝕜, Matrix n n 𝕜) (1 : Matrix n n 𝕜)) :
    mvfderiv 𝓘(𝕜, Matrix n n 𝕜) (det : Matrix n n 𝕜 → 𝕜) 1 v =
      trace (NormedSpace.fromTangentSpace (1 : Matrix n n 𝕜) v) := by
  rw [mvfderiv_eq_fderiv]
  exact (congrArg (fun L : Matrix n n 𝕜 →L[𝕜] 𝕜 ↦
    L (NormedSpace.fromTangentSpace (1 : Matrix n n 𝕜) v))
    (hasFDerivAt_det_one (n := n) (𝕜 := 𝕜)).fderiv).trans
      (traceCLM_apply 𝕜 (NormedSpace.fromTangentSpace (1 : Matrix n n 𝕜) v))

/-- Every nonzero scalar is a regular value of the determinant for a nonempty matrix index. -/
theorem isRegularValue_det [Nonempty n] {c : 𝕜} (hc : c ≠ 0) :
    TauCeti.IsRegularValue 𝓘(𝕜, Matrix n n 𝕜) 𝓘(𝕜, 𝕜) (det : Matrix n n 𝕜 → 𝕜) c := by
  rw [TauCeti.isRegularValue_iff]
  intro A hA
  apply TauCeti.isRegularPoint_iff_surjective_fderiv.mpr
  intro z
  obtain ⟨B, hB⟩ := trace_surjective (n := n) (R := 𝕜) (c⁻¹ * z)
  refine ⟨A * B, ?_⟩
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr (hA ▸ hc)
  calc
    fderiv 𝕜 det A (A * B) = A.det * trace (A⁻¹ * (A * B)) :=
      fderiv_det_apply hu (A * B)
    _ = z := by
      rw [hA, nonsing_inv_mul_cancel_left A B hu, hB, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

end Matrix
