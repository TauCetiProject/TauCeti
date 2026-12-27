/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation

/-!
# Affine maps of the upper half-plane: dilations and moving `I` to a given point

The dilation `Matrix.SpecialLinearGroup.dilation s` acts on `ℍ` as `z ↦ exp s * z`
(`TauCeti.UpperHalfPlane.coe_dilation_smul`) and adds `s` to the log norm
(`TauCeti.UpperHalfPlane.log_norm_dilation_smul`). For `P : ℍ`, the affine map
`UpperHalfPlane.toPoint P : z ↦ P.im * z + P.re` is the element of `PSL(2, ℝ)` given by a dilation
followed by a real translation; it sends `I` to `P` (`UpperHalfPlane.toPoint_smul_I`). This file
records its action, the action of its inverse, and its derivative.

Conversely, every element of `PSL(2, ℝ)` fixing the ideal point `∞` acts on `ℍ` as an affine map
`z ↦ μ * z + c` with `μ > 0` (`TauCeti.UpperHalfPlane.exists_coe_smul_eq_mul_add_of_smul_infty`).
For `μ ≠ 1` its powers act by `z ↦ x₀ + μ ^ k * (z - x₀)` with `x₀ = c / (1 - μ)`
(`TauCeti.UpperHalfPlane.coe_pow_smul_eq_of_coe_smul_eq`). For `0 < μ < 1`, the `k`-th power sends
the point at real part `u` and height `μ⁻¹ ^ k` to a point converging to the point at height `1`
above the fixed point `x₀` (`TauCeti.UpperHalfPlane.tendsto_pow_smul_of_coe_smul_eq`).

## References

* The authors of `lean-low-dimensional-topology` give the corresponding formula
  `verticalAxisProjectionCoordinate_logDilation`. Their matrix parameter `s` shifts the
  projection coordinate by `2 * s`. Tau Ceti's arclength parameter `t` shifts it by `t`.
  [VerticalAxisProjection.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Metric/VerticalAxisProjection.lean#L68-L82),
  [Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

noncomputable section

open Matrix.ProjectiveSpecialLinearGroup TauCeti.UpperHalfPlane UpperHalfPlane
open scoped MatrixGroups OnePoint

open Matrix.SpecialLinearGroup (dilation)

namespace TauCeti.UpperHalfPlane

/-- The multiplier of an affine action on `ℍ` is positive: if `h ∈ PSL(2, ℝ)` acts as
`z ↦ μ * z + c`, then `h • I` lies in `ℍ` and has imaginary part `μ`. -/
theorem pos_of_coe_smul_eq {h : PSL(2, ℝ)} {μ c : ℝ}
    (hz : ∀ z : ℍ, ((h • z : ℍ) : ℂ) = μ * z + c) : 0 < μ := by
  have him : (((h • UpperHalfPlane.I : ℍ) : ℂ)).im = μ := by simp [hz]
  exact him ▸ (h • UpperHalfPlane.I).coe_im_pos

/-- `dilation s` acts on `ℍ` as `z ↦ exp s * z`. -/
theorem coe_dilation_smul (s : ℝ) (z : ℍ) : ((dilation s • z : ℍ) : ℂ) = Real.exp s * z := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_dilation, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Algebra.algebraMap_self_apply, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  have h2 : (Real.exp s : ℂ) = Real.exp (s / 2) * Real.exp (s / 2) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves]
  have hne : (Real.exp (-(s / 2)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  rw [div_eq_iff hne, h2, Real.exp_neg]
  push_cast
  field_simp

/-- Dilation shifts the signed arclength coordinate of the imaginary-axis projection. -/
@[simp]
theorem log_norm_dilation_smul (t : ℝ) (z : ℍ) :
    Real.log ‖((dilation t • z : ℍ) : ℂ)‖ = t + Real.log ‖(z : ℂ)‖ := by
  rw [coe_dilation_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr z.ne_zero), Real.log_exp]

/-- **Elements fixing `∞` are affine.** An element of `PSL(2, ℝ)` fixing the ideal point `∞` acts
on `ℍ` as `z ↦ μ * z + c` for some real `μ > 0` and `c`: the class of `!![a, b; 0, a⁻¹]` acts by
`μ = a ^ 2` and `c = a * b`. -/
theorem exists_coe_smul_eq_mul_add_of_smul_infty {g : PSL(2, ℝ)}
    (hg : g • (∞ : OnePoint ℝ) = ∞) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ c : ℝ, ∀ z : ℍ, ((g • z : ℍ) : ℂ) = μ * z + c := by
  induction g using QuotientGroup.induction_on with | H A => ?_
  rw [mk_smul_infty_eq_infty_iff] at hg
  have hdet :=
    Matrix.SpecialLinearGroup.apply_zero_zero_mul_apply_one_one_of_apply_one_zero_eq_zero hg
  have h00 : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  refine ⟨A 0 0 ^ 2, by positivity, A 0 0 * A 0 1, fun z ↦ ?_⟩
  have h11 : (A 1 1 : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul_eq_one hdet
  have hdetC : (A 0 0 : ℂ) * A 1 1 = 1 := by exact_mod_cast hdet
  rw [UpperHalfPlane.pslMk_smul, UpperHalfPlane.coe_specialLinearGroup_apply, hg]
  simp only [Algebra.algebraMap_self_apply, Complex.ofReal_zero, zero_mul, zero_add]
  rw [div_eq_iff h11]
  push_cast
  linear_combination -(A 0 0 * (z : ℂ) + A 0 1) * hdetC

/-- **Powers of an affine element.** If `h ∈ PSL(2, ℝ)` acts on `ℍ` as `z ↦ μ * z + c` with
`μ ≠ 1`, then `h ^ k` acts as `z ↦ x₀ + μ ^ k * (z - x₀)`, where `x₀ = c / (1 - μ)` is the fixed
point of `z ↦ μ * z + c` on `ℝ`. -/
theorem coe_pow_smul_eq_of_coe_smul_eq {h : PSL(2, ℝ)} {μ c : ℝ} (hμ : μ ≠ 1)
    (hz : ∀ z : ℍ, ((h • z : ℍ) : ℂ) = μ * z + c) (k : ℕ) (z : ℍ) :
    ((h ^ k • z : ℍ) : ℂ) =
      ((c / (1 - μ) : ℝ) : ℂ) + ((μ ^ k : ℝ) : ℂ) * (z - ((c / (1 - μ) : ℝ) : ℂ)) := by
  have hx₀ : μ * (c / (1 - μ)) + c = c / (1 - μ) := by
    field_simp [sub_ne_zero.2 hμ.symm]
    ring
  generalize c / (1 - μ) = x₀ at hx₀ ⊢
  have hx₀' : (μ : ℂ) * x₀ + c = x₀ := by exact_mod_cast hx₀
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, hz, ih]
    push_cast
    linear_combination hx₀'

/-- **Powers of a contracting affine element.** If `h ∈ PSL(2, ℝ)` acts on `ℍ` as `z ↦ μ * z + c`
with `μ < 1` (necessarily `0 < μ`, as `h` preserves `ℍ`), then the images of points at real part
`u` and height `μ⁻¹ ^ k` under `h ^ k` tend to the point at height `1` over the fixed point
`c / (1 - μ)`. -/
theorem tendsto_pow_smul_of_coe_smul_eq {h : PSL(2, ℝ)} {μ c : ℝ} (hμ₁ : μ < 1)
    (hz : ∀ z : ℍ, ((h • z : ℍ) : ℂ) = μ * z + c) (u : ℝ) (w : ℕ → ℍ)
    (hw : ∀ k, (w k : ℂ) = u + ((μ⁻¹ ^ k : ℝ) : ℂ) * Complex.I) (z₀ : ℍ)
    (hz₀ : (z₀ : ℂ) = ((c / (1 - μ) : ℝ) : ℂ) + Complex.I) :
    Filter.Tendsto (fun k : ℕ ↦ h ^ k • w k) Filter.atTop (nhds z₀) := by
  have hμ₀ : 0 < μ := pos_of_coe_smul_eq hz
  rw [UpperHalfPlane.isEmbedding_coe.tendsto_nhds_iff, Function.comp_def, hz₀]
  have hμk : Filter.Tendsto (fun k : ℕ ↦ ((c / (1 - μ) : ℝ) : ℂ) + ((μ ^ k : ℝ) : ℂ) *
      (u - ((c / (1 - μ) : ℝ) : ℂ)) + Complex.I) Filter.atTop
      (nhds (((c / (1 - μ) : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * (u - ((c / (1 - μ) : ℝ) : ℂ)) +
        Complex.I)) :=
    (((Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one hμ₀.le hμ₁)).mul_const _ |>.const_add _).add_const _
  convert hμk using 2 with k
  · rw [coe_pow_smul_eq_of_coe_smul_eq hμ₁.ne hz, hw]
    have : (μ : ℂ) ^ k * ((μ⁻¹ ^ k : ℝ) : ℂ) = 1 := by
      have : μ ^ k * μ⁻¹ ^ k = 1 := by rw [← mul_pow, mul_inv_cancel₀ hμ₀.ne', one_pow]
      exact_mod_cast this
    push_cast at this ⊢
    linear_combination Complex.I * this
  · simp

end TauCeti.UpperHalfPlane

namespace UpperHalfPlane

/-- The affine map `z ↦ P.im * z + P.re`, an element of `PSL(2, ℝ)` sending `I` to `P`. -/
def toPoint (P : ℍ) : PSL(2, ℝ) := upperRightHom P.re * ↑(dilation (Real.log P.im))

/-- `toPoint P` acts on `ℍ` as `z ↦ P.im * z + P.re`. -/
theorem coe_toPoint_smul (P z : ℍ) : ((toPoint P • z : ℍ) : ℂ) = P.im * z + P.re := by
  rw [toPoint, mul_smul, UpperHalfPlane.pslMk_smul, TauCeti.UpperHalfPlane.upperRightHom_smul,
    UpperHalfPlane.coe_vadd, coe_dilation_smul, Real.exp_log P.im_pos, add_comm]

/-- `toPoint P` sends `I` to `P`. -/
@[simp]
theorem toPoint_smul_I (P : ℍ) : toPoint P • UpperHalfPlane.I = P := by
  apply UpperHalfPlane.coe_injective
  rw [coe_toPoint_smul, UpperHalfPlane.coe_I]
  apply Complex.ext <;> simp

/-- The inverse of `toPoint P` acts on `ℍ` as `z ↦ (z - P.re) / P.im`. -/
theorem coe_toPoint_inv_smul (P z : ℍ) :
    (((toPoint P)⁻¹ • z : ℍ) : ℂ) = ((z : ℂ) - P.re) / P.im := by
  have h := coe_toPoint_smul P ((toPoint P)⁻¹ • z)
  rw [smul_inv_smul] at h
  rw [eq_div_iff (by exact_mod_cast P.im_pos.ne')]
  linear_combination -h

/-- The derivative of the affine map `toPoint P` is `P.im`. -/
theorem smulDeriv_toPoint (P z : ℍ) : smulDeriv (toPoint P) z = P.im := by
  rw [toPoint, smulDeriv_mul, smulDeriv_upperRightHom, smulDeriv_dilation, Real.exp_log P.im_pos,
    one_mul]

/-- The real part of the normalised point `(toPoint P)⁻¹ • z`. -/
theorem re_toPoint_inv_smul (P z : ℍ) : ((toPoint P)⁻¹ • z : ℍ).re = (z.re - P.re) / P.im := by
  rw [← UpperHalfPlane.coe_re, coe_toPoint_inv_smul, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re,
    Complex.ofReal_re, UpperHalfPlane.coe_re, div_eq_mul_inv]

/-- The norm-square of the normalised point `(toPoint P)⁻¹ • z`. -/
theorem normSq_toPoint_inv_smul (P z : ℍ) :
    Complex.normSq (((toPoint P)⁻¹ • z : ℍ) : ℂ) = Complex.normSq ((z : ℂ) - P.re) / P.im ^ 2 := by
  rw [coe_toPoint_inv_smul, map_div₀, Complex.normSq_ofReal, sq]

end UpperHalfPlane
