/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Coefficients
public import TauCeti.Analysis.InnerProductSpace.LinearDistortion
public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.LinearAlgebra.Determinant.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Complex.Orientation
import TauCeti.LinearAlgebra.Complex.MulLeft
import TauCeti.Analysis.InnerProductSpace.LinearDistortion.Comparison
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Planar linear maps: norm, minimal stretch, Jacobian and distortion

Every real-linear map of the plane `ℂ` has the form `A z = z a + conj z b` for unique `a b : ℂ`: it
is `TauCeti.wirtingerPartsCLM a b`, with `a` and `b` its two Wirtinger parts
(`TauCeti.exists_eq_wirtingerPartsCLM`, `TauCeti.wirtingerPartsCLM_inj`). This file computes the
three quantities of linear distortion of `A`, and its outer and inner distortion, in terms of `a`
and `b`:

* the operator norm `‖A‖ = |a| + |b|` (`TauCeti.norm_wirtingerPartsCLM`);
* the minimal stretch `ℓ(A) = ||a| - |b||` (`TauCeti.minimalStretch_wirtingerPartsCLM`);
* the Jacobian `J(A) = det A = |a|² - |b|²` (`TauCeti.det_wirtingerPartsCLM`), read off from the
  real matrix of `A` in the basis `(1, i)` (`TauCeti.toMatrix_wirtingerPartsCLM`); for any
  orientation `o` of `ℂ` used on both sides, the oriented Jacobian of `A` is this determinant
  (`Orientation.orientedJacobian_wirtingerPartsCLM`), positive exactly when `|b| < |a|`
  (`Orientation.orientedJacobian_wirtingerPartsCLM_pos_iff`,
  `Orientation.orientedJacobian_wirtingerPartsCLM_nonpos_iff`).

The extremal directions are explicit. Writing `a = |a| e^{iα}` and `b = |b| e^{iβ}`, the image of
the unit vector `e^{i((β - α)/2 + t)}` is `(|a| e^{it} + |b| e^{-it}) e^{i(α + β)/2}`
(`TauCeti.wirtingerPartsCLM_apply_exp`, `TauCeti.norm_wirtingerPartsCLM_apply_exp`); `t = 0`
stretches by `|a| + |b|` (`TauCeti.norm_wirtingerPartsCLM_apply_exp_zero`) and `t = π/2` by
`||a| - |b||` (`TauCeti.norm_wirtingerPartsCLM_apply_exp_pi_div_two`).

The sign of the Jacobian distinguishes maps close to complex multiplications from maps close to
conjugate ones: `‖A - (z ↦ z c)‖ < ‖c‖` forces `J(A) > 0`
(`TauCeti.det_pos_of_norm_sub_smulRight_lt`) and `‖A - (z ↦ conj z c)‖ < ‖c‖` forces `J(A) < 0`
(`TauCeti.det_neg_of_norm_sub_smulRight_conjCLE_lt`); conversely each sign of `J(A)` is realized
by such a `c`, the Wirtinger part `a` or `b` (`TauCeti.exists_norm_sub_smulRight_lt_of_det_pos`,
`TauCeti.exists_norm_sub_smulRight_conjCLE_lt_of_det_neg`). This is how the sign of a transverse
zero of a section of a complex line bundle is read from the real derivative of its chart reading.

For any orientation `o` of `ℂ` used on both sides, these give the outer distortion
`q_O(A) = ‖A‖² / J(A)` and the inner distortion `q_I(A) = J(A) / ℓ(A)²`:

* if `|b| < |a|` then `q_O(A) = q_I(A) = (|a| + |b|) / (|a| - |b|)`
  (`Orientation.outerDistortion_wirtingerPartsCLM_of_lt`,
  `Orientation.innerDistortion_wirtingerPartsCLM_of_lt`);
* if `|a| ≤ |b|` and `b ≠ 0` then `q_O(A) = ∞` and `q_I(A) = 0`
  (`Orientation.outerDistortion_wirtingerPartsCLM_of_le`,
  `Orientation.innerDistortion_wirtingerPartsCLM_of_le`);
* for `k < 1`, `q_O(A) ≤ (1 + k) / (1 - k)` exactly when `|b| ≤ k |a|`
  (`Orientation.outerDistortion_wirtingerPartsCLM_le_iff`): the Beltrami coefficient `b / a` of a
  `K`-quasiconformal planar map has modulus at most `k = (K - 1) / (K + 1)`. In terms of the
  determinant, `|b| ≤ k |a|` gives `‖A‖² ≤ (1 + k) / (1 - k) · det A`
  (`TauCeti.norm_wirtingerPartsCLM_sq_le_mul_det`).

A real-linear map `L : ℂ →ₗ[ℝ] ℂ` is `L z = a z + b conj z`, with `a = LinearMap.complexCoeff L`
and `b = LinearMap.conjCoeff L` (`LinearMap.eq_wirtingerPartsCLM`, in
`TauCeti.Analysis.Complex.Wirtinger.Coefficients`). The map `z ↦ a z + b conj z` has positive
determinant exactly when `|b| < |a|` (`TauCeti.det_wirtingerPartsCLM_pos_iff`). So if `det L > 0`
then `|b| < |a|` (`LinearMap.norm_conjCoeff_lt_norm_complexCoeff`), `a ≠ 0`, and the Beltrami
coefficient `μ = LinearMap.beltramiCoeff L = b / a` lies in the open unit disc
`Metric.ball (0 : ℂ) 1`. Then `L` is `z ↦ a (z + μ conj z)`
(`LinearMap.mul_complexCoeff_mul_wirtingerPartsCLM_beltramiCoeff`), and the Beltrami coefficient
of `z ↦ a (z + μ conj z)` is `μ` (`LinearMap.beltramiCoeff_mul_mul_wirtingerPartsCLM_one`).
Conversely, for `a ≠ 0` and `‖μ‖ < 1` the map `z ↦ a (z + μ conj z)` has positive determinant
(`TauCeti.det_wirtingerPartsCLM_one_pos`, `TauCeti.det_mul_mul_wirtingerPartsCLM_one_pos`).

The coefficient of a composition and that of the actual inverse satisfy the classical
Beltrami formulas (`LinearMap.coe_beltramiCoeff_comp`, `LinearEquiv.coe_beltramiCoeff_symm`).
The phase is `conj a / a` for the inner map's complex coefficient `a`; it has norm one, so the
inverse coefficient has the same norm (`LinearEquiv.norm_coe_beltramiCoeff_symm`). The composition
denominator is the composite's complex coefficient divided by the product of the two complex
coefficients, and is nonzero by positivity of the determinants.

The squared norm of `z + μ * conj z` expands as a quadratic polynomial in the coordinates of
`z` (`Complex.sq_norm_add_mul_conj`).

For differentiable maps, `HasFDerivAt.det_fderiv_comp_hasDerivAt_pos` gives positivity of the
composite Jacobian under holomorphic changes of coordinates with nonzero derivatives.
`HasFDerivAt.beltramiCoeff_comp_hasDerivAt` gives the source phase, and
`HasFDerivAt.norm_beltramiCoeff_comp_hasDerivAt` gives norm invariance.

## References

* L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, 2nd ed., AMS University Lecture Series
  **38**, 2006, Chapter I.
* The composition formula is adapted from
  [Li-Zhong-QC-formalization](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/tree/1c0d5473c020b66ed5106331a38a61536760b9b2),
  equation (6.8), copyright 2026 Wu Xiaobin, released under Apache-2.0, as incorporated in
  [S06_C1Quasiconformal.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch01/S06_C1Quasiconformal.lean#L525).
  The corresponding smooth-surface formula is
  [BeltramiComposition.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/BeltramiComposition.lean#L34),
  also released under Apache-2.0.
-/

public section

noncomputable section

open Complex Module
open scoped ComplexConjugate

namespace Complex

/-- Expand the squared norm of `z + μ * conj z` in real coordinates. -/
theorem sq_norm_add_mul_conj (μ z : ℂ) :
    ‖z + μ * conj z‖ ^ 2 =
      (1 + ‖μ‖ ^ 2 + 2 * μ.re) * z.re ^ 2 + 4 * μ.im * z.re * z.im +
        (1 + ‖μ‖ ^ 2 - 2 * μ.re) * z.im ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

end Complex

namespace TauCeti

/-- The image of the unit vector `e^{i((β - α)/2 + t)}` under `z ↦ z a + conj z b`, where
`α = arg a` and `β = arg b`: it is `(|a| e^{it} + |b| e^{-it}) e^{i(α + β)/2}`. -/
theorem wirtingerPartsCLM_apply_exp (a b : ℂ) (t : ℝ) :
    wirtingerPartsCLM a b (exp (↑((arg b - arg a) / 2 + t) * I)) =
      (‖a‖ * exp (t * I) + ‖b‖ * exp (-t * I)) * exp (↑((arg a + arg b) / 2) * I) := by
  have hconj : conj (exp (↑((arg b - arg a) / 2 + t) * I)) =
      exp (-↑((arg b - arg a) / 2 + t) * I) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg, neg_mul]
  have key : ∀ r s α β : ℝ,
      r * exp (α * I) * exp (↑((β - α) / 2 + t) * I) +
          s * exp (β * I) * exp (-↑((β - α) / 2 + t) * I) =
        (r * exp (t * I) + s * exp (-t * I)) * exp (↑((α + β) / 2) * I) := by
    intro r s α β
    simp only [add_mul, mul_assoc, ← exp_add]
    congr 3 <;> push_cast <;> ring
  have h := key ‖a‖ ‖b‖ (arg a) (arg b)
  rw [norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I] at h
  rw [wirtingerPartsCLM_apply, smul_eq_mul, smul_eq_mul, mul_comm _ a, mul_comm _ b, hconj, h]

/-- The stretch of `z ↦ z a + conj z b` in the unit direction `e^{i((β - α)/2 + t)}`, where
`α = arg a` and `β = arg b`, is `||a| e^{it} + |b| e^{-it}|`. -/
theorem norm_wirtingerPartsCLM_apply_exp (a b : ℂ) (t : ℝ) :
    ‖wirtingerPartsCLM a b (exp (↑((arg b - arg a) / 2 + t) * I))‖ =
      ‖‖a‖ * exp (t * I) + ‖b‖ * exp (-t * I)‖ := by
  rw [wirtingerPartsCLM_apply_exp, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- The stretch of `z ↦ z a + conj z b` in the unit direction `e^{i(β - α)/2}`, where `α = arg a`
and `β = arg b`, is `|a| + |b|`. -/
theorem norm_wirtingerPartsCLM_apply_exp_zero (a b : ℂ) :
    ‖wirtingerPartsCLM a b (exp (↑((arg b - arg a) / 2) * I))‖ = ‖a‖ + ‖b‖ := by
  have h := norm_wirtingerPartsCLM_apply_exp a b 0
  rw [add_zero] at h
  rw [h]
  simp [← ofReal_add, abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]

/-- The stretch of `z ↦ z a + conj z b` in the unit direction `e^{i((β - α)/2 + π/2)}`, where
`α = arg a` and `β = arg b`, is `||a| - |b||`. -/
theorem norm_wirtingerPartsCLM_apply_exp_pi_div_two (a b : ℂ) :
    ‖wirtingerPartsCLM a b (exp (↑((arg b - arg a) / 2 + Real.pi / 2) * I))‖ = |‖a‖ - ‖b‖| := by
  have e1 : exp (↑(Real.pi / 2) * I) = I := by push_cast; exact exp_pi_div_two_mul_I
  have e2 : exp (-↑(Real.pi / 2) * I) = -I := by
    push_cast; rw [← neg_div]; exact exp_neg_pi_div_two_mul_I
  have h : (‖a‖ : ℂ) * I + ‖b‖ * -I = ↑(‖a‖ - ‖b‖) * I := by push_cast; ring
  rw [norm_wirtingerPartsCLM_apply_exp, e1, e2, h]
  simp only [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]

/-- The operator norm of `z ↦ z a + conj z b` is `|a| + |b|`. -/
@[simp]
theorem norm_wirtingerPartsCLM (a b : ℂ) : ‖wirtingerPartsCLM a b‖ = ‖a‖ + ‖b‖ := by
  refine le_antisymm (norm_wirtingerPartsCLM_le a b) ?_
  have h := (wirtingerPartsCLM a b).le_opNorm (exp (↑((arg b - arg a) / 2) * I))
  rwa [norm_wirtingerPartsCLM_apply_exp_zero, norm_exp_ofReal_mul_I, mul_one] at h

/-- The minimal stretch of `z ↦ z a + conj z b` is `||a| - |b||`. -/
@[simp]
theorem minimalStretch_wirtingerPartsCLM (a b : ℂ) :
    (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ).minimalStretch = |‖a‖ - ‖b‖| := by
  refine le_antisymm ?_ ((LinearMap.le_minimalStretch_iff _).mpr fun z ↦ ?_)
  · have h := (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ).minimalStretch_mul_norm_le_norm_apply
      (exp (↑((arg b - arg a) / 2 + Real.pi / 2) * I))
    rwa [ContinuousLinearMap.coe_coe, norm_wirtingerPartsCLM_apply_exp_pi_div_two,
      norm_exp_ofReal_mul_I, mul_one] at h
  · calc |‖a‖ - ‖b‖| * ‖z‖ = |‖z * a‖ - ‖conj z * b‖| := by
          rw [norm_mul, norm_mul, RCLike.norm_conj, mul_comm ‖z‖, mul_comm ‖z‖, ← sub_mul,
            abs_mul, abs_norm]
      _ ≤ ‖(wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) z‖ := by
          simpa [sub_neg_eq_add] using abs_norm_sub_norm_le (z * a) (-(conj z * b))

/-- The real matrix of `z ↦ z a + conj z b` in the basis `(1, i)` of `ℂ`. -/
theorem toMatrix_wirtingerPartsCLM (a b : ℂ) :
    LinearMap.toMatrix basisOneI basisOneI (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) =
      !![a.re + b.re, b.im - a.im; a.im + b.im, a.re - b.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply] <;> ring

/-- The determinant of `z ↦ z a + conj z b` is `|a|² - |b|²`. -/
@[simp]
theorem det_wirtingerPartsCLM (a b : ℂ) :
    (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix basisOneI, toMatrix_wirtingerPartsCLM, Matrix.det_fin_two_of,
    ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  ring

/-! ### The sign of the Jacobian near complex linear and antilinear maps -/

/-- **A real-linear map close to a complex multiplication preserves orientation.** If
`‖D - (z ↦ z c)‖ < ‖c‖`, then `det D > 0`: writing `D z = z a + conj z b`, the hypothesis is
`|a - c| + |b| < |c|`, so `|b| < |a|` and `det D = |a|² - |b|²` is positive. -/
theorem det_pos_of_norm_sub_smulRight_lt {D : ℂ →L[ℝ] ℂ} {c : ℂ}
    (h : ‖D - (ContinuousLinearMap.id ℝ ℂ).smulRight c‖ < ‖c‖) : 0 < D.det := by
  obtain ⟨a, b, rfl⟩ := exists_eq_wirtingerPartsCLM D
  rw [smulRight_id_eq_wirtingerPartsCLM, ← wirtingerPartsCLM_sub, sub_zero,
    norm_wirtingerPartsCLM] at h
  rw [ContinuousLinearMap.det, det_wirtingerPartsCLM, sub_pos]
  have hc : ‖c‖ ≤ ‖a‖ + ‖a - c‖ := (norm_le_insert' c a).trans_eq (by rw [norm_sub_rev])
  exact pow_lt_pow_left₀ (by linarith) (norm_nonneg b) two_ne_zero

/-- **A real-linear map close to a conjugate complex multiplication reverses orientation.** If
`‖D - (z ↦ conj z c)‖ < ‖c‖`, then `det D < 0`: writing `D z = z a + conj z b`, the hypothesis is
`|a| + |b - c| < |c|`, so `|a| < |b|` and `det D = |a|² - |b|²` is negative. -/
theorem det_neg_of_norm_sub_smulRight_conjCLE_lt {D : ℂ →L[ℝ] ℂ} {c : ℂ}
    (h : ‖D - conjCLE.toContinuousLinearMap.smulRight c‖ < ‖c‖) : D.det < 0 := by
  obtain ⟨a, b, rfl⟩ := exists_eq_wirtingerPartsCLM D
  rw [smulRight_conjCLE_eq_wirtingerPartsCLM, ← wirtingerPartsCLM_sub, sub_zero,
    norm_wirtingerPartsCLM] at h
  rw [ContinuousLinearMap.det, det_wirtingerPartsCLM, sub_neg]
  have hc : ‖c‖ ≤ ‖b‖ + ‖b - c‖ := (norm_le_insert' c b).trans_eq (by rw [norm_sub_rev])
  exact pow_lt_pow_left₀ (by linarith) (norm_nonneg a) two_ne_zero

/-- **An orientation-preserving real-linear map is close to a complex multiplication.** If
`det D > 0`, then `‖D - (z ↦ z a)‖ < ‖a‖` for the complex linear Wirtinger part `a` of `D`: the
difference is `z ↦ conj z b`, of norm `|b| < |a|`. -/
theorem exists_norm_sub_smulRight_lt_of_det_pos {D : ℂ →L[ℝ] ℂ} (h : 0 < D.det) :
    ∃ c : ℂ, ‖D - (ContinuousLinearMap.id ℝ ℂ).smulRight c‖ < ‖c‖ := by
  obtain ⟨a, b, rfl⟩ := exists_eq_wirtingerPartsCLM D
  rw [ContinuousLinearMap.det, det_wirtingerPartsCLM, sub_pos] at h
  refine ⟨a, ?_⟩
  rw [smulRight_id_eq_wirtingerPartsCLM, ← wirtingerPartsCLM_sub, sub_self, sub_zero,
    norm_wirtingerPartsCLM, norm_zero, zero_add]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg a) h

/-- **An orientation-reversing real-linear map is close to a conjugate complex multiplication.** If
`det D < 0`, then `‖D - (z ↦ conj z b)‖ < ‖b‖` for the complex antilinear Wirtinger part `b` of
`D`: the difference is `z ↦ z a`, of norm `|a| < |b|`. -/
theorem exists_norm_sub_smulRight_conjCLE_lt_of_det_neg {D : ℂ →L[ℝ] ℂ} (h : D.det < 0) :
    ∃ c : ℂ, ‖D - conjCLE.toContinuousLinearMap.smulRight c‖ < ‖c‖ := by
  obtain ⟨a, b, rfl⟩ := exists_eq_wirtingerPartsCLM D
  rw [ContinuousLinearMap.det, det_wirtingerPartsCLM, sub_neg] at h
  refine ⟨b, ?_⟩
  rw [smulRight_conjCLE_eq_wirtingerPartsCLM, ← wirtingerPartsCLM_sub, sub_self, sub_zero,
    norm_wirtingerPartsCLM, norm_zero, add_zero]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg b) h

end TauCeti

namespace Orientation

open TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-- For any orientation of `ℂ` used on both sides, the oriented Jacobian of
`z ↦ z a + conj z b` is `|a|² - |b|²`. -/
@[simp]
theorem orientedJacobian_wirtingerPartsCLM (o : Orientation ℝ ℂ (Fin 2)) (a b : ℂ) :
    o.orientedJacobian o (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [orientedJacobian_self, det_wirtingerPartsCLM]

/-- For any orientation of `ℂ` used on both sides, `z ↦ z a + conj z b` preserves orientation
strictly, that is its oriented Jacobian is positive, exactly when `|b| < |a|`. -/
theorem orientedJacobian_wirtingerPartsCLM_pos_iff (o : Orientation ℝ ℂ (Fin 2)) {a b : ℂ} :
    0 < o.orientedJacobian o (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) ↔ ‖b‖ < ‖a‖ := by
  rw [orientedJacobian_wirtingerPartsCLM, sub_pos, sq_lt_sq₀ (norm_nonneg b) (norm_nonneg a)]

/-- For any orientation of `ℂ` used on both sides, the oriented Jacobian of
`z ↦ z a + conj z b` is nonpositive exactly when `|a| ≤ |b|`. -/
theorem orientedJacobian_wirtingerPartsCLM_nonpos_iff (o : Orientation ℝ ℂ (Fin 2)) {a b : ℂ} :
    o.orientedJacobian o (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) ≤ 0 ↔ ‖a‖ ≤ ‖b‖ := by
  rw [← not_lt, orientedJacobian_wirtingerPartsCLM_pos_iff, not_lt]

/-- If `|b| < |a|`, the inner distortion of `z ↦ z a + conj z b` is
`(|a| + |b|) / (|a| - |b|)`. -/
theorem innerDistortion_wirtingerPartsCLM_of_lt (o : Orientation ℝ ℂ (Fin 2)) {a b : ℂ}
    (h : ‖b‖ < ‖a‖) :
    o.innerDistortion o (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) = (‖a‖ + ‖b‖) / (‖a‖ - ‖b‖) := by
  have hs : 0 < ‖a‖ - ‖b‖ := sub_pos.mpr h
  rw [innerDistortion_of_pos _ _ ((orientedJacobian_wirtingerPartsCLM_pos_iff o).mpr h),
    orientedJacobian_wirtingerPartsCLM, minimalStretch_wirtingerPartsCLM, abs_of_pos hs,
    div_eq_div_iff (pow_pos hs 2).ne' hs.ne']
  ring

/-- If `|b| < |a|`, the outer distortion of `z ↦ z a + conj z b` is
`(|a| + |b|) / (|a| - |b|)`, the same as its inner distortion, since `q_O = q_I` in dimension `2`
(`Orientation.outerDistortion_eq_ofReal_innerDistortion_of_fin_two`). -/
theorem outerDistortion_wirtingerPartsCLM_of_lt (o : Orientation ℝ ℂ (Fin 2)) {a b : ℂ}
    (h : ‖b‖ < ‖a‖) :
    o.outerDistortion o (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) =
      ENNReal.ofReal ((‖a‖ + ‖b‖) / (‖a‖ - ‖b‖)) := by
  rw [o.outerDistortion_eq_ofReal_innerDistortion_of_fin_two o
      ((orientedJacobian_wirtingerPartsCLM_pos_iff o).mpr h),
    innerDistortion_wirtingerPartsCLM_of_lt o h]

/-- If `|a| ≤ |b|` and `b ≠ 0`, the map `z ↦ z a + conj z b` is nonzero and does not preserve
orientation strictly, so its outer distortion is `∞`. -/
theorem outerDistortion_wirtingerPartsCLM_of_le (o : Orientation ℝ ℂ (Fin 2)) {a b : ℂ}
    (h : ‖a‖ ≤ ‖b‖) (hb : b ≠ 0) :
    o.outerDistortion o (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) = ⊤ := by
  refine outerDistortion_of_nonpos _ _
    ((orientedJacobian_wirtingerPartsCLM_nonpos_iff o).mpr h) fun h0 ↦ ?_
  have := norm_wirtingerPartsCLM a b
  rw [← LinearMap.toContinuousLinearMap_coe (wirtingerPartsCLM a b), h0, map_zero,
    norm_zero] at this
  linarith [norm_nonneg a, norm_pos_iff.mpr hb]

/-- If `|a| ≤ |b|`, the inner distortion of `z ↦ z a + conj z b` is `0`. -/
theorem innerDistortion_wirtingerPartsCLM_of_le (o : Orientation ℝ ℂ (Fin 2)) {a b : ℂ}
    (h : ‖a‖ ≤ ‖b‖) :
    o.innerDistortion o (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) = 0 :=
  innerDistortion_of_nonpos _ _
    ((orientedJacobian_wirtingerPartsCLM_nonpos_iff o).mpr h)

/-- For `k < 1`, the outer distortion of `z ↦ z a + conj z b` is at most `(1 + k) / (1 - k)`
exactly when `|b| ≤ k |a|`. -/
theorem outerDistortion_wirtingerPartsCLM_le_iff (o : Orientation ℝ ℂ (Fin 2)) {k : ℝ}
    (hk : k < 1) (a b : ℂ) :
    o.outerDistortion o (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ) ≤
        ENNReal.ofReal ((1 + k) / (1 - k)) ↔
      ‖b‖ ≤ k * ‖a‖ := by
  have h1k : 0 < 1 - k := sub_pos.mpr hk
  -- `ENNReal.ofReal` sends a negative bound to `0`, so clamp it below at `0`.
  rw [show ENNReal.ofReal ((1 + k) / (1 - k)) = ENNReal.ofReal (max ((1 + k) / (1 - k)) 0) by
      simp, outerDistortion_le_ofReal_iff _ _ two_pos (le_max_right _ _),
    orientedJacobian_wirtingerPartsCLM, LinearMap.toContinuousLinearMap_coe,
    norm_wirtingerPartsCLM]
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  rcases (add_nonneg ha hb).eq_or_lt with h0 | h0
  · have ha0 : ‖a‖ = 0 := by linarith
    have hb0 : ‖b‖ = 0 := by linarith
    simp [ha0, hb0]
  rcases le_or_gt 0 k with hk₀ | hk₀
  · -- `(1 + k) (s² - t²) - (1 - k) (s + t)² = 2 (s + t) (k s - t)`.
    rw [max_eq_left (by positivity), div_mul_eq_mul_div, le_div_iff₀ h1k]
    constructor <;> intro h
    · by_contra! h'
      nlinarith [mul_pos h0 (sub_pos.mpr h')]
    · nlinarith [mul_nonneg h0.le (sub_nonneg.mpr h)]
  · -- The clamped bound `K` lies in `[0, 1)`, so both sides force `a = b = 0`.
    have hK : max ((1 + k) / (1 - k)) 0 < 1 :=
      max_lt ((div_lt_one h1k).mpr (by linarith)) one_pos
    have hK₀ : 0 ≤ max ((1 + k) / (1 - k)) 0 := le_max_right _ _
    constructor <;> intro h
    · nlinarith [mul_nonneg hK₀ (mul_nonneg hb h0.le), mul_pos (sub_pos.mpr hK) (pow_pos h0 2)]
    · have : k * ‖a‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk₀.le ha
      nlinarith [mul_neg_of_neg_of_pos hk₀ (show 0 < ‖a‖ by linarith)]

end Orientation

namespace TauCeti

attribute [local instance] Complex.finrank_real_complex_fact

/-- **The Beltrami bound gives the distortion inequality.** For `k < 1`, if the Wirtinger parts
of `A z = z a + conj z b` satisfy `|b| ≤ k |a|`, then `‖A‖² ≤ (1 + k) / (1 - k) · det A`. -/
theorem norm_wirtingerPartsCLM_sq_le_mul_det {k : ℝ} (hk : k < 1) {a b : ℂ}
    (h : ‖b‖ ≤ k * ‖a‖) :
    ‖wirtingerPartsCLM a b‖ ^ 2 ≤ (1 + k) / (1 - k) * (wirtingerPartsCLM a b).det := by
  rcases lt_or_ge k 0 with hk₀ | hk₀
  · -- A negative bound forces `a = b = 0`, where both sides vanish.
    have ha : a = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg a, norm_nonneg b])
    have hb : b = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg a, norm_nonneg b])
    rw [norm_wirtingerPartsCLM, ContinuousLinearMap.det, det_wirtingerPartsCLM, ha, hb]
    simp
  have hK : 0 ≤ (1 + k) / (1 - k) := div_nonneg (by linarith) (by linarith)
  have h' := (Complex.orientation.outerDistortion_le_ofReal_iff Complex.orientation two_pos hK).1
    ((Complex.orientation.outerDistortion_wirtingerPartsCLM_le_iff hk a b).2 h)
  rw [Orientation.orientedJacobian_self, LinearMap.toContinuousLinearMap_coe] at h'
  exact h'

/-! ### Maps `z ↦ a (z + μ conj z)` of positive determinant -/

/-- `z ↦ a z + b conj z` has positive determinant exactly when `‖b‖ < ‖a‖`. -/
theorem det_wirtingerPartsCLM_pos_iff {a b : ℂ} :
    0 < (wirtingerPartsCLM a b : ℂ →ₗ[ℝ] ℂ).det ↔ ‖b‖ < ‖a‖ := by
  rw [det_wirtingerPartsCLM, sub_pos,
    pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero]

/-- `z ↦ z + μ conj z` has positive determinant for `‖μ‖ < 1`. -/
theorem det_wirtingerPartsCLM_one_pos {μ : ℂ} (hμ : ‖μ‖ < 1) :
    0 < (wirtingerPartsCLM 1 μ : ℂ →ₗ[ℝ] ℂ).det :=
  det_wirtingerPartsCLM_pos_iff.2 (by rw [norm_one]; exact hμ)

/-- `z ↦ a (z + μ conj z)` has positive determinant for `a ≠ 0` and `‖μ‖ < 1`. -/
theorem det_mul_mul_wirtingerPartsCLM_one_pos {a μ : ℂ} (ha : a ≠ 0) (hμ : ‖μ‖ < 1) :
    0 < (LinearMap.mul ℝ ℂ a * wirtingerPartsCLM 1 μ : ℂ →ₗ[ℝ] ℂ).det := by
  rw [Module.End.mul_eq_comp]
  apply LinearMap.det_comp_pos
  · exact LinearMap.det_mul_complex_pos ha
  · exact det_wirtingerPartsCLM_one_pos hμ

/-! ### Checks -/

/-- Check: `z ↦ z + conj z / 2` has `‖A‖ = 3/2`, `ℓ(A) = 1/2`, `J(A) = 3/4` and
`q_O(A) = (9/4) / (3/4) = 3`. -/
example :
    ‖wirtingerPartsCLM (1 : ℂ) (1 / 2)‖ = 3 / 2 ∧
      (wirtingerPartsCLM (1 : ℂ) (1 / 2) : ℂ →ₗ[ℝ] ℂ).minimalStretch = 1 / 2 ∧
      (wirtingerPartsCLM (1 : ℂ) (1 / 2) : ℂ →ₗ[ℝ] ℂ).det = 3 / 4 ∧
      Complex.orientation.outerDistortion Complex.orientation
        (wirtingerPartsCLM (1 : ℂ) (1 / 2) : ℂ →ₗ[ℝ] ℂ) = 3 := by
  have h : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_wirtingerPartsCLM, h, norm_one]
    norm_num
  · rw [minimalStretch_wirtingerPartsCLM, h, norm_one]
    norm_num [abs_of_pos]
  · rw [det_wirtingerPartsCLM, h, norm_one]
    norm_num
  · rw [Complex.orientation.outerDistortion_wirtingerPartsCLM_of_lt (by rw [h, norm_one]; norm_num),
      h, norm_one]
    norm_num

/-- Check: complex conjugation `z ↦ conj z` reverses orientation, `J(A) = -1`, so
`q_O(A) = ∞`. -/
example :
    (wirtingerPartsCLM (0 : ℂ) 1 : ℂ →ₗ[ℝ] ℂ).det = -1 ∧
      Complex.orientation.outerDistortion Complex.orientation
        (wirtingerPartsCLM (0 : ℂ) 1 : ℂ →ₗ[ℝ] ℂ) = ⊤ := by
  refine ⟨?_, Complex.orientation.outerDistortion_wirtingerPartsCLM_of_le (by simp) one_ne_zero⟩
  rw [det_wirtingerPartsCLM]
  norm_num

/-- Check: `z ↦ 2 i z` stretches every direction by `2`, `‖A‖ = ℓ(A) = 2`, so `q_O(A) = 1`. -/
example :
    ‖wirtingerPartsCLM (2 * I) (0 : ℂ)‖ = 2 ∧
      (wirtingerPartsCLM (2 * I) (0 : ℂ) : ℂ →ₗ[ℝ] ℂ).minimalStretch = 2 ∧
      Complex.orientation.outerDistortion Complex.orientation
        (wirtingerPartsCLM (2 * I) (0 : ℂ) : ℂ →ₗ[ℝ] ℂ) = 1 := by
  have h : ‖(2 * I : ℂ)‖ = 2 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_wirtingerPartsCLM, h, norm_zero, add_zero]
  · rw [minimalStretch_wirtingerPartsCLM, h, norm_zero, sub_zero, abs_two]
  · rw [Complex.orientation.outerDistortion_wirtingerPartsCLM_of_lt
      (by rw [h, norm_zero]; norm_num), h, norm_zero]
    norm_num

/-- Check: `K = 2` corresponds to `k = 1/3`, and `z ↦ z + conj z / 3` has
`q_O = (4/3) / (2/3) = 2`. -/
example :
    (1 + 1 / 3 : ℝ) / (1 - 1 / 3) = 2 ∧
      Complex.orientation.outerDistortion Complex.orientation
        (wirtingerPartsCLM (1 : ℂ) (1 / 3) : ℂ →ₗ[ℝ] ℂ) = 2 := by
  have h : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by simp
  refine ⟨by norm_num, ?_⟩
  rw [Complex.orientation.outerDistortion_wirtingerPartsCLM_of_lt (by rw [h, norm_one]; norm_num),
    h, norm_one]
  norm_num

end TauCeti

namespace LinearMap

open TauCeti

/-! ### The Beltrami coefficient `b / a` of `z ↦ a z + b conj z` -/

/-- If `L z = a z + b conj z` has positive determinant, then `|b| < |a|`: the determinant is
`|a|² - |b|²`. -/
theorem norm_conjCoeff_lt_norm_complexCoeff {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < L.det) :
    ‖L.conjCoeff‖ < ‖L.complexCoeff‖ :=
  det_wirtingerPartsCLM_pos_iff.1 (by rw [← L.eq_wirtingerPartsCLM]; exact hL)

theorem complexCoeff_ne_zero {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < L.det) : L.complexCoeff ≠ 0 :=
  norm_pos_iff.1 ((norm_nonneg _).trans_lt (norm_conjCoeff_lt_norm_complexCoeff hL))

/-- The Beltrami coefficient `b / a` of a map `L z = a z + b conj z` of positive determinant; it
has norm less than one. -/
def beltramiCoeff (L : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det) : Metric.ball (0 : ℂ) 1 :=
  ⟨L.conjCoeff / L.complexCoeff, by
    rw [mem_ball_zero_iff, norm_div]
    exact (div_lt_one (norm_pos_iff.2 (complexCoeff_ne_zero hL))).2
      (norm_conjCoeff_lt_norm_complexCoeff hL)⟩

theorem beltramiCoeff_def (L : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det) :
    (L.beltramiCoeff hL : ℂ) = L.conjCoeff / L.complexCoeff :=
  (rfl)

/-- A map of positive determinant is `z ↦ z + μ conj z`, for its Beltrami coefficient `μ`,
followed by multiplication by its complex coefficient. -/
@[simp]
theorem mul_complexCoeff_mul_wirtingerPartsCLM_beltramiCoeff {L : ℂ →ₗ[ℝ] ℂ} (hL : 0 < L.det) :
    mul ℝ ℂ L.complexCoeff * wirtingerPartsCLM 1 (L.beltramiCoeff hL : ℂ) = L := by
  rw [mul_mul_wirtingerPartsCLM_one, beltramiCoeff_def,
    mul_div_cancel₀ _ (complexCoeff_ne_zero hL)]
  exact (eq_wirtingerPartsCLM L).symm

/-- The Beltrami coefficient of `z ↦ a (z + μ conj z)` is `μ`. -/
@[simp]
theorem coe_beltramiCoeff_mul_mul_wirtingerPartsCLM_one {a μ : ℂ}
    (h : 0 < (mul ℝ ℂ a * wirtingerPartsCLM 1 μ).det) :
    ((mul ℝ ℂ a * wirtingerPartsCLM 1 μ).beltramiCoeff h : ℂ) = μ := by
  have ha : a ≠ 0 := by simpa using complexCoeff_ne_zero h
  rw [beltramiCoeff_def, conjCoeff_mul_mul_wirtingerPartsCLM_one,
    complexCoeff_mul_mul_wirtingerPartsCLM_one, mul_div_cancel_left₀ μ ha]

/-- The Beltrami coefficient of `z ↦ a (z + μ conj z)` is `μ`, as a point of the disc. -/
@[simp]
theorem beltramiCoeff_mul_mul_wirtingerPartsCLM_one {a : ℂ} (μ : Metric.ball (0 : ℂ) 1)
    (h : 0 < (mul ℝ ℂ a * wirtingerPartsCLM 1 (μ : ℂ)).det) :
    (mul ℝ ℂ a * wirtingerPartsCLM 1 (μ : ℂ)).beltramiCoeff h = μ :=
  Subtype.ext (coe_beltramiCoeff_mul_mul_wirtingerPartsCLM_one h)

/-- The Beltrami coefficient of a composition of real-linear planar maps of positive
determinant, with phase `conj M.complexCoeff / M.complexCoeff` for the inner map `M`. -/
theorem coe_beltramiCoeff_comp (L M : ℂ →ₗ[ℝ] ℂ) (hL : 0 < L.det) (hM : 0 < M.det) :
    ((L.comp M).beltramiCoeff (L.det_comp_pos M hL hM) : ℂ) =
      ((M.beltramiCoeff hM : ℂ) +
        conj M.complexCoeff / M.complexCoeff * (L.beltramiCoeff hL : ℂ)) /
      (1 + conj M.complexCoeff / M.complexCoeff * conj (M.beltramiCoeff hM : ℂ) *
        (L.beltramiCoeff hL : ℂ)) := by
  have ha := complexCoeff_ne_zero hM
  have hb := complexCoeff_ne_zero hL
  have hca : conj M.complexCoeff ≠ 0 := (map_ne_zero _).2 ha
  have hc := complexCoeff_ne_zero (L := L.comp M)
    (L.det_comp_pos M hL hM)
  have hden : 1 + conj M.complexCoeff / M.complexCoeff *
      conj (M.beltramiCoeff hM : ℂ) * (L.beltramiCoeff hL : ℂ) =
      (L.comp M).complexCoeff / (L.complexCoeff * M.complexCoeff) := by
    simp only [beltramiCoeff_def, complexCoeff_comp, map_div₀]
    field_simp
  have hd : 1 + conj M.complexCoeff / M.complexCoeff *
      conj (M.beltramiCoeff hM : ℂ) * (L.beltramiCoeff hL : ℂ) ≠ 0 := by
    rw [hden]
    exact div_ne_zero hc (mul_ne_zero hb ha)
  apply (eq_div_iff hd).2
  rw [hden, beltramiCoeff_def, div_mul_div_cancel₀ hc]
  simp only [conjCoeff_comp, beltramiCoeff_def]
  field_simp

end LinearMap

private theorem HasFDerivAt.toLinearMap_fderiv_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z))) :
    (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap =
      (LinearMap.mul ℝ ℂ b).comp (F.toLinearMap.comp (LinearMap.mul ℝ ℂ a)) := by
  have hchain := ((hφ.hasFDerivAt.restrictScalars ℝ).comp z
    (hf.comp z (hψ.hasFDerivAt.restrictScalars ℝ))).fderiv
  rw [hchain]
  ext v
  simp [mul_comm]

/-- The real Jacobian of `φ ∘ f ∘ ψ` is positive when that of `f` is positive
and both complex coordinate derivatives are nonzero. -/
theorem HasFDerivAt.det_fderiv_comp_hasDerivAt_pos
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det) :
    0 < (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.det := by
  rw [hf.toLinearMap_fderiv_comp_hasDerivAt hψ hφ]
  exact (LinearMap.mul ℝ ℂ b).det_comp_pos _ (LinearMap.det_mul_complex_pos hb)
    (F.toLinearMap.det_comp_pos _ hF (LinearMap.det_mul_complex_pos ha))

/-- The pointwise Beltrami coefficient of `φ ∘ f ∘ ψ` differs from the
coefficient of `f` by the source phase `conj a / a`. -/
theorem HasFDerivAt.beltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (hF : 0 < F.toLinearMap.det) (h : 0 < (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.det) :
    ((fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.beltramiCoeff h : ℂ) =
      (conj a / a) * (F.toLinearMap.beltramiCoeff hF : ℂ) := by
  let L := F.toLinearMap
  let M := (fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap
  have hL_eq : L.conjCoeff = (L.beltramiCoeff hF : ℂ) * L.complexCoeff := by
    rw [L.beltramiCoeff_def, div_mul_cancel₀ _ (L.complexCoeff_ne_zero hF)]
  have hM_eq :
      M.conjCoeff = (conj a / a * (L.beltramiCoeff hF : ℂ)) * M.complexCoeff := by
    simp only [M, hf.toLinearMap_fderiv_comp_hasDerivAt hψ hφ]
    exact LinearMap.conjCoeff_mul_comp_comp_mul hL_eq a b
  have hcoeff : (M.beltramiCoeff h : ℂ) = (conj a / a) * (L.beltramiCoeff hF : ℂ) := by
    rw [M.beltramiCoeff_def, hM_eq, mul_div_cancel_right₀ _ (M.complexCoeff_ne_zero h)]
  simpa only [M, L] using hcoeff

/-- The pointwise norm of the Beltrami coefficient is invariant under complex
changes of source and target coordinates. -/
theorem HasFDerivAt.norm_beltramiCoeff_comp_hasDerivAt
    {f φ ψ : ℂ → ℂ} {z a b : ℂ} {F : ℂ →L[ℝ] ℂ} (hf : HasFDerivAt f F (ψ z))
    (hψ : HasDerivAt ψ a z) (hφ : HasDerivAt φ b (f (ψ z)))
    (ha : a ≠ 0) (hb : b ≠ 0) (hF : 0 < F.toLinearMap.det) :
    ‖((fderiv ℝ (φ ∘ f ∘ ψ) z).toLinearMap.beltramiCoeff
      (hf.det_fderiv_comp_hasDerivAt_pos hψ hφ ha hb hF) : ℂ)‖ =
      ‖(F.toLinearMap.beltramiCoeff hF : ℂ)‖ := by
  rw [hf.beltramiCoeff_comp_hasDerivAt hψ hφ hF _, norm_mul, norm_div, norm_conj,
    div_self (norm_ne_zero_iff.2 ha), one_mul]

namespace LinearEquiv

/-- For a real-linear planar equivalence `L` of positive determinant with complex coefficient
`a`, the inverse Beltrami coefficient is `-μ(L) / (conj a / a)`. -/
theorem coe_beltramiCoeff_symm (L : ℂ ≃ₗ[ℝ] ℂ) (hL : 0 < (L : ℂ →ₗ[ℝ] ℂ).det) :
    ((L.symm : ℂ →ₗ[ℝ] ℂ).beltramiCoeff (L.det_coe_symm_pos hL) : ℂ) =
      -((L : ℂ →ₗ[ℝ] ℂ).beltramiCoeff hL : ℂ) /
        (conj (L : ℂ →ₗ[ℝ] ℂ).complexCoeff / (L : ℂ →ₗ[ℝ] ℂ).complexCoeff) := by
  have ha := LinearMap.complexCoeff_ne_zero hL
  have hca : conj (L : ℂ →ₗ[ℝ] ℂ).complexCoeff ≠ 0 := (map_ne_zero _).2 ha
  have hai := LinearMap.complexCoeff_ne_zero (L := (L.symm : ℂ →ₗ[ℝ] ℂ))
    (L.det_coe_symm_pos hL)
  have h := LinearMap.conjCoeff_comp (L.symm : ℂ →ₗ[ℝ] ℂ) (L : ℂ →ₗ[ℝ] ℂ)
  rw [L.symm_comp, LinearMap.conjCoeff_id] at h
  rw [LinearMap.beltramiCoeff_def, LinearMap.beltramiCoeff_def, ← neg_div,
    div_div_div_cancel_right₀ ha]
  apply (div_eq_div_iff hai hca).2
  linear_combination -h

/-- The Beltrami coefficient of a real-linear planar equivalence of positive determinant
and that of its inverse have equal norms. -/
theorem norm_coe_beltramiCoeff_symm (L : ℂ ≃ₗ[ℝ] ℂ)
    (hL : 0 < (L : ℂ →ₗ[ℝ] ℂ).det) :
    ‖((L.symm : ℂ →ₗ[ℝ] ℂ).beltramiCoeff (L.det_coe_symm_pos hL) : ℂ)‖ =
      ‖((L : ℂ →ₗ[ℝ] ℂ).beltramiCoeff hL : ℂ)‖ := by
  rw [coe_beltramiCoeff_symm, norm_div, norm_neg, norm_div, norm_conj,
    div_self (norm_ne_zero_iff.2 (LinearMap.complexCoeff_ne_zero hL)), div_one]

end LinearEquiv
