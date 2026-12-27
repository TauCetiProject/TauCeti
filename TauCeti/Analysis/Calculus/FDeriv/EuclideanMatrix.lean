/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Lp.PiLp.Topology

/-!
# The Jacobian matrix of a map on Euclidean space

For a map `F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` with `[DecidableEq ι]`,
`TauCeti.derivMatrix F t` is the Jacobian matrix of `fderiv ℝ F t` in the standard basis: its
`(k, i)` entry is `fderiv ℝ F t (EuclideanSpace.single i 1) k`. At points where `F` is
differentiable, this is the matrix of partial derivatives `(∂ᵢ Fₖ(t))ₖᵢ`. Elsewhere it is the zero
matrix by the convention for `fderiv`.

On `EuclideanSpace ℝ ι`, the derivative of a map at a point is the operator of its Jacobian matrix
under `Matrix.toEuclideanCLM`. For a map `Φ` differentiable on an open set `U` and mapping it into
an open set `V`, with an inverse `Ψ` differentiable on `V`, the derivatives compose to the identity
(`TauCeti.fderiv_comp_fderiv_eq_id_of_invOn`). In matrix form, the inverse of the Jacobian matrix
of `Φ` at `y` is the Jacobian matrix of `Ψ` at `Φ y`. This is the form in which the inverse
Jacobian enters coefficient formulas after a change of variables.

## Main definitions

* `TauCeti.derivMatrix F t`: the Jacobian matrix of `fderiv ℝ F t` in the standard basis.

## Main results

* `TauCeti.of_derivMatrix_eq_toMatrix`: for finite index types, `Matrix.of (derivMatrix F t)` is
  the matrix of `fderiv ℝ F t` in the standard bases.
* `TauCeti.of_derivMatrix_eq_toEuclideanLin_symm`: for finite source dimension,
  `Matrix.of (derivMatrix F t)` is `Matrix.toEuclideanLin.symm (fderiv ℝ F t).toLinearMap`.
* `TauCeti.of_derivMatrix_comp`: chain rule for the Jacobian matrix of a composition `F₂ ∘ F₁`.
* `DifferentiableAt.toLp_derivMatrix_apply_eq_gradient`: where `F` is differentiable, row `i` of
  `derivMatrix F t` is the gradient of the `i`-th component of `F`; elsewhere `derivMatrix F t = 0`
  (`TauCeti.derivMatrix_zero_of_not_differentiableAt`).
* `TauCeti.det_derivMatrix`: the determinant of `derivMatrix F t` equals `(fderiv ℝ F t).det`.
* `TauCeti.det_fderiv_toLp_sum_mul`: the Jacobian determinant of a map whose components are linear
  combinations `∑ k, a i k * φ i k s` of differentiable functions.
* `TauCeti.fderiv_derivMatrix_symm`: symmetry of the mixed partials of `F`: the derivative of
  `fun y => derivMatrix F y r j₁` in direction `j₂` equals that of
  `fun y => derivMatrix F y r j₂` in direction `j₁`.
* `TauCeti.toEuclideanCLM_inv_fderiv_of_invOn`: the operator of the inverse Jacobian matrix
  `DΦ(y)⁻¹` is `DΨ(Φ y)`.
-/

public section

open Set TopologicalSpace
open scoped Gradient Topology

namespace TauCeti

/-- For a map `Φ` of Euclidean space, differentiable on `U` and mapping it into `V`, with inverse
`Ψ` differentiable on `V`, the operator of the inverse Jacobian matrix of `Φ` at `y ∈ U` is
`DΨ(Φ y)`. -/
theorem toEuclideanCLM_inv_fderiv_of_invOn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U V : Opens (EuclideanSpace ℝ ι)} {Φ Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hΦ : DifferentiableOn ℝ Φ U) (hmaps : MapsTo Φ U V) (hΨ : DifferentiableOn ℝ Ψ V)
    (hΦΨ : RightInvOn Ψ Φ V) (hΨΦ : LeftInvOn Ψ Φ U) {y : EuclideanSpace ℝ ι}
    (hy : y ∈ (U : Set (EuclideanSpace ℝ ι))) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Φ y))⁻¹ =
      fderiv ℝ Ψ (Φ y) := by
  rw [Matrix.inv_eq_right_inv (B := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm (fderiv ℝ Ψ (Φ y))),
    StarAlgEquiv.apply_symm_apply]
  rw [← map_mul, ContinuousLinearMap.mul_def,
    fderiv_comp_fderiv_eq_id_of_invOn hΦ hmaps hΨ hΦΨ hΨΦ hy, ← ContinuousLinearMap.one_def,
    map_one]

section DerivMatrix

/-- The Jacobian matrix of `fderiv ℝ F t` in the standard basis: its `(k, i)` entry is the `k`-th
coordinate of `fderiv ℝ F t (EuclideanSpace.single i 1)`. If `F` is differentiable at `t`, this is
the matrix of first partial derivatives `(∂ᵢ Fₖ(t))ₖᵢ`. Otherwise it is the zero matrix. -/
noncomputable def derivMatrix {ι κ : Type*} [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ ι) : κ → ι → ℝ :=
  fun k i ↦ fderiv ℝ F t (EuclideanSpace.single i 1) k

/-- Entry `(k, i)` is the `k`-th coordinate of `fderiv ℝ F t` applied to the `i`-th standard basis
vector. If `F` is differentiable at `t`, this entry is the partial derivative `∂ᵢ Fₖ(t)`. -/
@[simp]
theorem derivMatrix_apply {ι κ : Type*} [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ ι) (k : κ) (i : ι) :
    derivMatrix F t k i = fderiv ℝ F t (EuclideanSpace.single i 1) k :=
  (rfl)

/-- `derivMatrix F t`, as a `Matrix`, is the matrix of `fderiv ℝ F t` in the standard bases. -/
theorem of_derivMatrix_eq_toMatrix {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ ι) :
    Matrix.of (derivMatrix F t) = LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
      (EuclideanSpace.basisFun κ ℝ).toBasis (fderiv ℝ F t).toLinearMap := by
  ext k i
  simp [LinearMap.toMatrix_apply, derivMatrix_apply]

/-- `derivMatrix F t`, as a `Matrix`, is the matrix of `fderiv ℝ F t` under
`Matrix.toEuclideanLin.symm`. -/
theorem of_derivMatrix_eq_toEuclideanLin_symm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (t : EuclideanSpace ℝ ι) :
    Matrix.of (derivMatrix F t) = Matrix.toEuclideanLin.symm (fderiv ℝ F t).toLinearMap := by
  ext k i
  simp [Matrix.toEuclideanLin_symm_apply]

/-- **Chain rule for the Jacobian matrix.** At any point `t` where `F₁` is differentiable and `F₂`
is differentiable at `F₁ t`, the Jacobian matrix of `F₂ ∘ F₁` at `t` is the matrix product of the
Jacobian matrix of `F₂` at `F₁ t` and that of `F₁` at `t`. -/
theorem of_derivMatrix_comp {ι κ μ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {F₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ}
    {F₂ : EuclideanSpace ℝ κ → EuclideanSpace ℝ μ} {t : EuclideanSpace ℝ ι}
    (hF₂ : DifferentiableAt ℝ F₂ (F₁ t)) (hF₁ : DifferentiableAt ℝ F₁ t) :
    Matrix.of (derivMatrix (F₂ ∘ F₁) t) =
      Matrix.of (derivMatrix F₂ (F₁ t)) * Matrix.of (derivMatrix F₁ t) := by
  ext m i
  rw [Matrix.of_apply, derivMatrix_apply, Matrix.mul_apply, fderiv_comp t hF₂ hF₁,
    ContinuousLinearMap.comp_apply]
  set D := (fderiv ℝ F₂ (F₁ t)).toLinearMap
  set v := fderiv ℝ F₁ t (EuclideanSpace.single i 1)
  simpa [D, v, Matrix.mulVec, dotProduct] using
    congrFun (Matrix.ofLp_toLpLin 2 2 (Matrix.toEuclideanLin.symm D) v) m

variable {n : ℕ}

/-- Where `F` is not differentiable, its Jacobian matrix is zero. -/
theorem derivMatrix_zero_of_not_differentiableAt
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t : EuclideanSpace ℝ (Fin n)}
    (h : ¬ DifferentiableAt ℝ F t) : derivMatrix F t = 0 := by
  ext i j
  simp [fderiv_zero_of_not_differentiableAt h]

/-- Where `F` is differentiable, row `i` of its Jacobian matrix is the gradient of the `i`-th
component of `F`. -/
theorem _root_.DifferentiableAt.toLp_derivMatrix_apply_eq_gradient
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {t : EuclideanSpace ℝ (Fin n)}
    (h : DifferentiableAt ℝ F t) (i : Fin n) :
    WithLp.toLp 2 (derivMatrix F t i) = ∇ (fun y => F y i) t := by
  ext j
  simp [gradient_apply_eq_fderiv_apply_single, h.fderiv_piLp_apply]

/-- Mixed partial derivatives of `u` commute at any point `x` where `u` is differentiable in a
neighborhood and `fderiv ℝ u` is differentiable at `x`. -/
theorem fderiv_derivMatrix_symm
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y)
    (hdu : DifferentiableAt ℝ (fderiv ℝ u) x) (r j₁ j₂ : Fin n) :
    fderiv ℝ (fun y => derivMatrix u y r j₁) x (EuclideanSpace.single j₂ 1) =
      fderiv ℝ (fun y => derivMatrix u y r j₂) x (EuclideanSpace.single j₁ 1) := by
  simp_rw [derivMatrix_apply]
  rw [(hdu.clm_apply (differentiableAt_const _)).fderiv_piLp_apply,
    (hdu.clm_apply (differentiableAt_const _)).fderiv_piLp_apply,
    fderiv_clm_apply_const_apply hdu, fderiv_clm_apply_const_apply hdu]
  exact congrArg (· r) <| second_derivative_symmetric_of_eventually
    (hu.mono fun _ hy => hy.hasFDerivAt) hdu.hasFDerivAt
    (EuclideanSpace.single j₂ 1) (EuclideanSpace.single j₁ 1)

/-- The determinant of `derivMatrix F t` equals `(fderiv ℝ F t).det`. At differentiable points
this is the determinant of the matrix of partial derivatives `(∂ⱼ Fᵢ(t))ᵢⱼ`. -/
@[simp]
theorem det_derivMatrix (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : EuclideanSpace ℝ (Fin n)) :
    (Matrix.of (derivMatrix F t)).det = (fderiv ℝ F t).det := by
  rw [of_derivMatrix_eq_toMatrix, LinearMap.det_toMatrix]

/-- The Jacobian determinant of the map `s ↦ (∑ k, a i k * φ i k s)ᵢ` at a point `t` where the
functions `φ i k` are differentiable: the determinant of the matrix `(∑ k, a i k * ∂ⱼ φ i k (t))ᵢⱼ`.
The number of functions may depend on the row `i`. -/
theorem det_fderiv_toLp_sum_mul {ι : Fin n → Type*} [∀ i, Fintype (ι i)]
    {φ : ∀ i, ι i → EuclideanSpace ℝ (Fin n) → ℝ} {t : EuclideanSpace ℝ (Fin n)}
    (hφ : ∀ i k, DifferentiableAt ℝ (φ i k) t) (a : ∀ i, ι i → ℝ) :
    (fderiv ℝ (fun s ↦ (WithLp.toLp 2 fun i ↦ ∑ k, a i k * φ i k s : EuclideanSpace ℝ (Fin n)))
        t).det =
      (Matrix.of fun i j ↦
        ∑ k, a i k * fderiv ℝ (φ i k) t (EuclideanSpace.single j 1)).det := by
  have hd (i : Fin n) : HasFDerivAt (fun s ↦ ∑ k, a i k * φ i k s)
      (∑ k, a i k • fderiv ℝ (φ i k) t) t :=
    HasFDerivAt.fun_sum fun k _ ↦ (hφ i k).hasFDerivAt.const_mul (a i k)
  have hdiff : DifferentiableAt ℝ
      (fun s ↦ (WithLp.toLp 2 fun i ↦ ∑ k, a i k * φ i k s : EuclideanSpace ℝ (Fin n))) t :=
    differentiableAt_euclidean.2 fun i ↦ (hd i).differentiableAt
  rw [← det_derivMatrix]
  congr 1
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, derivMatrix_apply, ← hdiff.fderiv_piLp_apply,
    (hd i).fderiv]
  simp

end DerivMatrix

end TauCeti
