/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Isotropic.Basic
public import TauCeti.Analysis.PositiveDefinite.Wendland.Basic
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Bochner.Fourier.Strict
import TauCeti.Analysis.CompletelyMonotone.Integral.Parameter
import TauCeti.Analysis.CompletelyMonotone.Laplace.Positivity
import TauCeti.Analysis.CompletelyMonotone.OpenClosure
import TauCeti.Analysis.LaplaceTransform.Real
import TauCeti.Analysis.PositiveDefinite.RealValued
import TauCeti.Analysis.PositiveDefinite.Strict
import TauCeti.Probability.RandomField.Matern.Spectral

/-!
# Askey's theorem on truncated powers

The truncated power `(1 - ‖x‖)₊^ℓ` is strictly positive definite on `ℝ^d` for every integer
`ℓ ≥ ⌊d/2⌋ + 1`. So it lies in the isotropic class `Φ_d = TauCeti.isotropicClass d`.

The proof avoids Bessel functions. A subspace inherits positive definiteness, so let `d = 2 ℓ - 1`.
For centres `a` with real coefficients `x a` consider, as a function of `u > 0`,
`Q(u) = ∑ a, ∑ b, x a * x b * (u - ‖a - b‖)₊^ℓ`. Its Laplace transform is
`ℓ! s^{-ℓ-1} ∑ a, ∑ b, x a * x b * e^{-s ‖a - b‖}`. In dimension `2 ℓ - 1` the Fourier transform of
`e^{-s ‖·‖}` is a constant times `s (s² + ‖ω‖²)^{-ℓ}`, so the Laplace transform of `Q` is a constant
times `∫ (s (s² + ‖ω‖²))^{-ℓ} P(ω) dω` with
`P(ω) = ∑ a, ∑ b, x a * x b * cos ⟪ω, a - b⟫ ≥ 0`. As `s ↦ (s (s² + ρ²))⁻¹` is completely monotone,
so is this transform, and hence `Q ≥ 0`; the theorem is the case `u = 1`. Strictness follows since
the function is continuous with compact support and not zero.

## Main results

* `TauCeti.wendlandTruncatedPower_mem_isotropicClass`: `(1 - t)₊^ℓ` lies in `Φ_d` for
  `ℓ ≥ ⌊d/2⌋ + 1`.
* `TauCeti.posDef_wendlandTruncatedPower`: `(1 - ‖x‖)₊^ℓ` is strictly positive definite on `ℝ^d` for
  `ℓ ≥ ⌊d/2⌋ + 1`.

## References

* H. Wendland, *Scattered Data Approximation*, Cambridge Monographs on Applied and
  Computational Mathematics 17, Cambridge University Press, 2004. Theorem 6.20, p. 80. The proof
  there computes the Fourier transform with Bessel functions.
-/

public section

open MeasureTheory Set
open scoped Nat RealInnerProductSpace

namespace TauCeti

/-- In the odd dimension `2 m + 1` the function `h ↦ e^{-s ‖h‖}` is, for one constant `C ≥ 0`, the
cosine transform of `ω ↦ C s (s² + ‖ω‖²)^{-(m+1)}` for every `s > 0`: this is the Matérn spectral
density with smoothness `1/2` and scale `s⁻¹`. -/
private theorem exists_exp_neg_mul_norm_eq_integral (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 < s → ∀ h : EuclideanSpace ℝ (Fin (2 * m + 1)),
      Integrable (fun ω : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
        Real.cos ⟪ω, h⟫ * (C * s * ((s ^ 2 + ‖ω‖ ^ 2) ^ (m + 1))⁻¹)) ∧
      ∫ ω : EuclideanSpace ℝ (Fin (2 * m + 1)),
        Real.cos ⟪ω, h⟫ * (C * s * ((s ^ 2 + ‖ω‖ ^ 2) ^ (m + 1))⁻¹) = Real.exp (-(s * ‖h‖)) := by
  set C := Real.Gamma (1 / 2 + (2 * m + 1 : ℕ) / 2) /
    (Real.Gamma (1 / 2) * Real.pi ^ (((2 * m + 1 : ℕ) : ℝ) / 2)) with hC
  refine ⟨C, by positivity, fun s hs h ↦ ?_⟩
  have hs' : 0 < s⁻¹ := inv_pos.2 hs
  have hdens (ω : EuclideanSpace ℝ (Fin (2 * m + 1))) :
      maternSpectralDensity (1 / 2) s⁻¹ (2 * m + 1) ω =
        C * s * ((s ^ 2 + ‖ω‖ ^ 2) ^ (m + 1))⁻¹ := by
    have hexp : (-(1 / 2) - ((2 * m + 1 : ℕ) : ℝ) / 2) = -((m + 1 : ℕ) : ℝ) := by push_cast; ring
    have h1 : 1 + s⁻¹ ^ 2 * ‖ω‖ ^ 2 = (s ^ 2 + ‖ω‖ ^ 2) / s ^ 2 := by field_simp
    rw [maternSpectralDensity_def, ← hC, hexp, Real.rpow_neg (by positivity), Real.rpow_natCast,
      h1, div_pow, inv_div, mul_assoc, mul_assoc]
    have hpow : s⁻¹ ^ (2 * m + 1) * (s ^ 2) ^ (m + 1) = s := by
      rw [← pow_mul, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ s, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hs.ne', one_pow, one_mul]
    rw [div_eq_mul_inv, ← mul_assoc (s⁻¹ ^ _), hpow]
  have hprob := isProbabilityMeasure_maternSpectralMeasure (ν := 1 / 2) one_half_pos hs'
    (2 * m + 1)
  have hint := integrable_cos_inner (μ := maternSpectralMeasure (1 / 2) s⁻¹ (2 * m + 1)) h
  have hre := integral_cos_inner_eq_re_charFun
    (μ := maternSpectralMeasure (1 / 2) s⁻¹ (2 * m + 1)) h
  rw [charFun_maternSpectralMeasure one_half_pos hs', maternCorrelation_half hs' (norm_nonneg h),
    Complex.ofReal_re, div_inv_eq_mul, neg_mul, mul_comm ‖h‖] at hre
  have hmeas : Measurable fun ω : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      ENNReal.ofReal (maternSpectralDensity (1 / 2) s⁻¹ (2 * m + 1) ω) := by fun_prop
  have hreal (ω : EuclideanSpace ℝ (Fin (2 * m + 1))) :
      (ENNReal.ofReal (maternSpectralDensity (1 / 2) s⁻¹ (2 * m + 1) ω)).toReal =
        C * s * ((s ^ 2 + ‖ω‖ ^ 2) ^ (m + 1))⁻¹ := by
    rw [ENNReal.toReal_ofReal (maternSpectralDensity_pos one_half_pos hs' _ ω).le, hdens]
  rw [maternSpectralMeasure_def] at hint hre
  rw [integrable_withDensity_iff hmeas (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas.aemeasurable
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hre
  simp only [hreal, smul_eq_mul] at hint hre
  exact ⟨hint, by simpa only [mul_comm] using hre⟩

/-- For real coefficients `x a` at finitely many points `a` of the space of dimension `2 m + 1`, the
function `s ↦ (m + 1)! s^{-(m+2)} ∑ a, ∑ b, x a * x b * e^{-s ‖a - b‖}` is completely monotone on
`(0, ∞)`. -/
private theorem isCompletelyMonotoneOnIoi_sum_sum (m : ℕ)
    (x : EuclideanSpace ℝ (Fin (2 * m + 1)) →₀ ℝ) :
    IsCompletelyMonotoneOnIoi fun s ↦ ∑ a ∈ x.support, ∑ b ∈ x.support,
      x a * x b * ((m + 1)! / s ^ (m + 2) * Real.exp (-(s * ‖a - b‖))) := by
  obtain ⟨C, hC, hexp⟩ := exists_exp_neg_mul_norm_eq_integral m
  set S := x.support
  set P : EuclideanSpace ℝ (Fin (2 * m + 1)) → ℝ := fun ω ↦
    ∑ a ∈ S, ∑ b ∈ S, x a * x b * Real.cos ⟪ω, a - b⟫
  have hP (ω : EuclideanSpace ℝ (Fin (2 * m + 1))) : 0 ≤ P ω := by
    simpa [P, S, Finsupp.sum, mul_right_comm] using (posSemidef_cos_inner_sub ω).2 x
  have hterm (ω : EuclideanSpace ℝ (Fin (2 * m + 1))) {s : ℝ} (hs : 0 < s) :
      (m + 1)! * C * P ω * ((s * (s ^ 2 + ‖ω‖ ^ 2))⁻¹) ^ (m + 1) =
        ∑ a ∈ S, ∑ b ∈ S, x a * x b * ((m + 1)! / s ^ (m + 2)) *
          (Real.cos ⟪ω, a - b⟫ * (C * s * ((s ^ 2 + ‖ω‖ ^ 2) ^ (m + 1))⁻¹)) := by
    simp only [P, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have : s ^ 2 + ‖ω‖ ^ 2 ≠ 0 := by positivity
    rw [inv_pow, mul_pow]
    field_simp
    ring
  refine (IsCompletelyMonotoneOnIoi.integral (μ := volume) (f := fun ω s ↦
    (m + 1)! * C * P ω * ((s * (s ^ 2 + ‖ω‖ ^ 2))⁻¹) ^ (m + 1)) (.of_forall fun ω ↦ ?_)
    fun s hs ↦ ?_).congr fun s (hs : 0 < s) ↦ ?_
  · exact ((isCompletelyMonotoneOnIoi_inv_mul_sq_add_sq ‖ω‖).pow (m + 1)).smul
      (mul_nonneg (by positivity) (hP ω))
  · simp only [hterm _ hs]
    exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (hexp s hs (a - b)).1.const_mul _
  · simp only [hterm _ hs]
    rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
      (hexp s hs (a - b)).1.const_mul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum _ fun b _ ↦ (hexp s hs (a - b)).1.const_mul _]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [integral_const_mul, (hexp s hs (a - b)).2]
    ring

/-- The case of the odd dimension `2 m + 1` and the exponent `m + 1`. -/
private theorem posSemidef_max_one_sub_norm_pow (m : ℕ) :
    Matrix.PosSemidef fun a b : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦
      max (1 - ‖a - b‖) 0 ^ (m + 1) := by
  refine ⟨Matrix.IsHermitian.ext fun a b ↦ by simp [norm_sub_rev], fun x ↦ ?_⟩
  set Q : ℝ → ℝ := fun u ↦ ∑ a ∈ x.support, ∑ b ∈ x.support,
    x a * x b * max (u - ‖a - b‖) 0 ^ (m + 1)
  have hlap (a b : EuclideanSpace ℝ (Fin (2 * m + 1))) {s : ℝ} (hs : 0 < s) :=
    integrableOn_exp_neg_mul_mul_max_sub_pow (m + 1) ‖a - b‖ hs
  have hQ (s u : ℝ) : Real.exp (-(s * u)) * Q u = ∑ a ∈ x.support, ∑ b ∈ x.support,
      x a * x b * (Real.exp (-(s * u)) * max (u - ‖a - b‖) 0 ^ (m + 1)) := by
    simp only [Q, Finset.mul_sum, mul_left_comm]
  have hint {s : ℝ} (hs : 0 < s) (a : EuclideanSpace ℝ (Fin (2 * m + 1))) :
      IntegrableOn (fun u ↦ ∑ b ∈ x.support,
        x a * x b * (Real.exp (-(s * u)) * max (u - ‖a - b‖) 0 ^ (m + 1))) (Ioi 0) volume :=
    integrable_finsetSum _ fun b _ ↦ (hlap a b hs).const_mul _
  have h1 : 0 ≤ Q 1 := by
    refine nonneg_of_isCompletelyMonotoneOnIoi_integral_exp_neg_mul (s₀ := 1) ?_
      ((isCompletelyMonotoneOnIoi_sum_sum m x).congr fun s (hs : 0 < s) ↦ ?_) one_pos
      (by fun_prop)
    · simp only [hQ]
      exact integrable_finsetSum _ fun a _ ↦ hint one_pos a
    · simp only [hQ]
      rw [integral_finsetSum _ fun a _ ↦ hint hs a]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [integral_finsetSum _ fun b _ ↦ (hlap a b hs).const_mul _]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [integral_const_mul,
          integral_exp_neg_mul_mul_max_sub_pow m.succ_ne_zero (norm_nonneg (a - b)) hs]
  simpa [Q, Finsupp.sum, mul_right_comm] using h1

/-- **Askey's theorem**, semidefinite form: the truncated power `t ↦ (1 - t)₊^ℓ` lies in the class
`Φ_d` of isotropic correlation functions on `ℝ^d` for every integer `ℓ ≥ ⌊d/2⌋ + 1`. -/
theorem wendlandTruncatedPower_mem_isotropicClass {d ℓ : ℕ} (hℓ : d / 2 + 1 ≤ ℓ) :
    wendlandTruncatedPower ℓ ∈ isotropicClass d := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  refine isotropicClass_antitone (show d ≤ 2 * m + 1 by omega)
    (mem_isotropicClass.2 ⟨by fun_prop, by simp [wendlandTruncatedPower_def], ?_⟩)
  have h := posSemidef_max_one_sub_norm_pow m
  simp only [← wendlandTruncatedPower_def] at h
  exact (isPositiveDefiniteSub_ofReal_iff_posSemidef
    (C := fun x : EuclideanSpace ℝ (Fin (2 * m + 1)) ↦ wendlandTruncatedPower (m + 1) ‖x‖)).2 h

/-- **Askey's theorem** (Wendland, Theorem 6.20): the truncated power `(1 - ‖x‖)₊^ℓ` is strictly
positive definite on `ℝ^d` for every integer `ℓ ≥ ⌊d/2⌋ + 1`. -/
theorem posDef_wendlandTruncatedPower {d ℓ : ℕ} (hℓ : d / 2 + 1 ≤ ℓ) :
    Matrix.PosDef fun x y : EuclideanSpace ℝ (Fin d) ↦ wendlandTruncatedPower ℓ ‖x - y‖ := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      (wendlandTruncatedPower ℓ ‖x‖ : ℂ) := by fun_prop
  refine (posDef_ofReal_iff fun x : EuclideanSpace ℝ (Fin d) ↦ wendlandTruncatedPower ℓ ‖x‖).1 ?_
  have hmem := mem_isotropicClass.1 (wendlandTruncatedPower_mem_isotropicClass hℓ)
  refine (posDef_iff_posSemidef_and_ne_zero _ hcont ?_).2 ⟨hmem.2.2.posSemidef, fun h ↦ ?_⟩
  · refine hcont.integrable_of_hasCompactSupport (.intro (isCompact_closedBall 0 1) fun x hx ↦ ?_)
    rw [mem_closedBall_zero_iff, not_le] at hx
    simp [wendlandTruncatedPower_of_one_le (by omega : ℓ ≠ 0) hx.le]
  · simpa [wendlandTruncatedPower_def] using congrFun h 0

end TauCeti
