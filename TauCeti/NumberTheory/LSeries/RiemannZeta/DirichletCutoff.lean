/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.Algebra.Order.Field.HalfInteger
import TauCeti.Analysis.Complex.IntegerCompl
import TauCeti.Analysis.PSeries.Shifted
import TauCeti.Analysis.SpecialFunctions.Integrals.ComplexPower
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Cotangent.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.PartialFraction
import TauCeti.NumberTheory.LSeries.RiemannZeta.CutoffFourierModes
import TauCeti.NumberTheory.LSeries.RiemannZeta.FiniteCutoffPoisson
import TauCeti.NumberTheory.LSeries.RiemannZeta.ShiftedPowerSum

/-!
# The half-integer approximation of a finite Dirichlet sum

For a cutoff between two half-integers, the nonzero Fourier terms have a summed cosecant
boundary correction. The squared cosecant expansion and the cubic shifted power estimate
bound the remainder. The estimate includes a zero imaginary part and coincident endpoints.

## Main results

* `TauCeti.dirichletCutoffCorrection`: the cosecant boundary correction at a single endpoint.
* `TauCeti.dirichletCutoffCorrection_eq_neg_mul_cpow`: the closed form of the correction in terms
  of `Real.sin` and the normalized frequency `s.im / (2 * π * x)`.
* `TauCeti.norm_dirichletCutoffCorrection_le`: for `|s.im| ≤ 2 * x`,
  `‖dirichletCutoffCorrection s x‖ ≤ |s.im| / 20 * x ^ (-s.re - 1)`.
* `TauCeti.tendsto_dirichletCutoffCorrection_atTop`: for `-1 < s.re`,
  `dirichletCutoffCorrection s x → 0` as `x → ∞`.
* `TauCeti.dirichletCutoffErrorConstant`: the constant in the finite cutoff remainder bound.
* `TauCeti.hasSum_cutoffFourier_pair_with_error`: the paired Fourier series and its error bound.
* `TauCeti.norm_dirichletSum_sub_cutoffIntegral_le`: the finite Dirichlet-sum estimate with
  an interval integral.
* `TauCeti.norm_dirichletSum_sub_cutoffApprox_le`: the estimate with an evaluated integral.

## References

* Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*,
  [`lemma_abadsumas`][Axiom-cutoff] and
  [`proposition_dadaro_b_tendsto_zero_atTop`][Axiom-cutoff-decay]. The paired boundary summation,
  remainder comparison, and endpoint decay bound are adapted to Tau Ceti's native Fourier,
  reciprocal-power, and trigonometric results.

[Axiom-cutoff]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L4674-L4965
[Axiom-cutoff-decay]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L4987-L5128
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace TauCeti

private def pairedShiftPower (k : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1 - t) ^ k + 1 / ((n : ℝ) + 1 + t) ^ k

private def squaredCutoffSum (t : ℝ) : ℝ :=
  if t = 0 then Real.pi ^ 2 / 3 else Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2 - 1 / t ^ 2

private def cubicCutoffBound (t : ℝ) : ℝ :=
  1 / (1 - |t|) ^ 3 + (2 * (riemannZeta 3).re - 1)

/-- The cosecant boundary correction from the nonzero Fourier modes at the lower cutoff `x`.
The correction at the upper cutoff has the opposite sign. The expression is zero when
`s.im = 0`. -/
def dirichletCutoffCorrection (s : ℂ) (x : ℝ) : ℂ :=
  let t : ℂ := ((s.im / (2 * Real.pi) / x : ℝ) : ℂ)
  (x : ℂ) ^ (-s) / (2 * I) * (1 / sin ((Real.pi : ℂ) * t) - 1 / ((Real.pi : ℂ) * t))

/-- The cosecant expression for the lower cutoff correction. -/
theorem dirichletCutoffCorrection_def (s : ℂ) (x : ℝ) :
    dirichletCutoffCorrection s x =
      let t : ℂ := ((s.im / (2 * Real.pi) / x : ℝ) : ℂ)
      (x : ℂ) ^ (-s) / (2 * I) * (1 / sin ((Real.pi : ℂ) * t) - 1 / ((Real.pi : ℂ) * t)) := by
  unfold dirichletCutoffCorrection
  rfl

/-- At zero imaginary part, the paired boundary modes cancel at each endpoint. -/
@[simp] theorem dirichletCutoffCorrection_eq_zero_of_im_eq_zero {s : ℂ} (hs : s.im = 0) (x : ℝ) :
    dirichletCutoffCorrection s x = 0 := by
  simp [dirichletCutoffCorrection_def, hs]

/-- Closed form of `dirichletCutoffCorrection s x` as `-c_ϑ * x ^ (-s)` in terms of `Real.sin`
and the normalized frequency `ϑ = s.im / (2 * π * x)`. -/
theorem dirichletCutoffCorrection_eq_neg_mul_cpow (s : ℂ) (x : ℝ) :
    dirichletCutoffCorrection s x =
      -(I / 2 * ((1 / Real.sin (Real.pi * (s.im / (2 * Real.pi * x))) -
        1 / (Real.pi * (s.im / (2 * Real.pi * x))) : ℝ) : ℂ)) * (x : ℂ) ^ (-s) := by
  rw [dirichletCutoffCorrection_def]
  dsimp only
  rw [div_div, ← ofReal_mul, ← ofReal_sin, ← ofReal_one, ← ofReal_div, ← ofReal_div, ← ofReal_sub]
  have hdiv : (1 : ℂ) / (2 * I) = -(I / 2) := by
    rw [div_eq_iff (mul_ne_zero two_ne_zero I_ne_zero)]
    ring_nf
    simp
  calc (x : ℂ) ^ (-s) / (2 * I) *
        ((1 / Real.sin (Real.pi * (s.im / (2 * Real.pi * x))) -
          1 / (Real.pi * (s.im / (2 * Real.pi * x))) : ℝ) : ℂ)
      = ((1 : ℂ) / (2 * I)) *
        ((1 / Real.sin (Real.pi * (s.im / (2 * Real.pi * x))) -
          1 / (Real.pi * (s.im / (2 * Real.pi * x))) : ℝ) : ℂ) * (x : ℂ) ^ (-s) := by ring
    _ = -(I / 2 * ((1 / Real.sin (Real.pi * (s.im / (2 * Real.pi * x))) -
          1 / (Real.pi * (s.im / (2 * Real.pi * x))) : ℝ) : ℂ)) * (x : ℂ) ^ (-s) := by
        rw [hdiv]
        ring

/-- For `|s.im| ≤ 2 * x`, the cosecant boundary correction decays as
`‖dirichletCutoffCorrection s x‖ ≤ |s.im| / 20 * x ^ (-s.re - 1)`. -/
theorem norm_dirichletCutoffCorrection_le {s : ℂ} {x : ℝ} (hix : |s.im| ≤ 2 * x) :
    ‖dirichletCutoffCorrection s x‖ ≤ |s.im| / 20 * x ^ (-s.re - 1) := by
  rcases eq_or_ne s.im 0 with him | him
  · simp [him]
  have hx : 0 < x := by
    have : 0 < |s.im| := abs_pos.mpr him
    linarith
  let u : ℝ := s.im / (2 * x)
  have hu1 : |u| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * x), div_le_one (by positivity)]
    exact hix
  have hπu : Real.pi * (s.im / (2 * Real.pi * x)) = u := by
    dsimp only [u]
    field_simp [Real.pi_ne_zero, hx.ne']
  rw [dirichletCutoffCorrection_eq_neg_mul_cpow, hπu, norm_mul, norm_neg, norm_mul, norm_div,
    norm_I, norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos hx, neg_re,
    Complex.norm_ofNat]
  have hsub : x ^ (-s.re - 1) = x ^ (-s.re) * x⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_neg_one]
  calc 1 / 2 * |1 / Real.sin u - 1 / u| * x ^ (-s.re)
      ≤ 1 / 2 * (|u| / 5) * x ^ (-s.re) := by
        gcongr
        exact abs_one_div_sin_sub_one_div_le hu1
    _ = |s.im| / 20 * (x ^ (-s.re) * x⁻¹) := by
        dsimp only [u]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * x)]
        field_simp [hx.ne']
        ring
    _ = |s.im| / 20 * x ^ (-s.re - 1) := by rw [hsub]

/-- When `-1 < s.re`, the cosecant boundary correction vanishes as the cutoff tends to `+∞`. -/
theorem tendsto_dirichletCutoffCorrection_atTop {s : ℂ} (hσ : -1 < s.re) :
    Tendsto (dirichletCutoffCorrection s) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpow : Tendsto (fun x : ℝ ↦ |s.im| / 20 * x ^ (-s.re - 1)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1)).const_mul (|s.im| / 20)
    rw [mul_zero] at h
    exact h.congr fun x ↦ by congr 2; ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hpow
  filter_upwards [eventually_ge_atTop (|s.im| / 2)] with x hix
  exact norm_dirichletCutoffCorrection_le (by linarith)

/-- The constant in the remainder bound at real part `σ` and normalized frequency `t`. -/
def dirichletCutoffErrorConstant (σ t : ℝ) : ℝ :=
  if t = 0 then σ / 6
  else σ / 2 * (1 / Real.sin (Real.pi * t) ^ 2 - 1 / (Real.pi * t) ^ 2) +
    |t| / (2 * Real.pi ^ 2) * (1 / (1 - |t|) ^ 3 + (2 * (riemannZeta 3).re - 1))

/-- The explicit formula for the remainder constant. -/
theorem dirichletCutoffErrorConstant_def (σ t : ℝ) :
    dirichletCutoffErrorConstant σ t =
      if t = 0 then σ / 6
      else σ / 2 * (1 / Real.sin (Real.pi * t) ^ 2 - 1 / (Real.pi * t) ^ 2) +
        |t| / (2 * Real.pi ^ 2) * (1 / (1 - |t|) ^ 3 + (2 * (riemannZeta 3).re - 1)) := by
  unfold dirichletCutoffErrorConstant
  rfl

/-- At zero frequency the remainder constant is `σ / 6`. -/
@[simp] theorem dirichletCutoffErrorConstant_zero (σ : ℝ) :
    dirichletCutoffErrorConstant σ 0 = σ / 6 := by
  simp [dirichletCutoffErrorConstant_def]

private theorem cutoffErrorConstant_eq (σ t : ℝ) :
    (σ * squaredCutoffSum t + |t| * cubicCutoffBound t) / (2 * Real.pi ^ 2) =
      dirichletCutoffErrorConstant σ t := by
  by_cases h0 : t = 0
  · subst t
    rw [squaredCutoffSum, ite_eq_left rfl]
    simp only [abs_zero, zero_mul, add_zero, dirichletCutoffErrorConstant_zero]
    field_simp [Real.pi_ne_zero]
    ring
  simp only [squaredCutoffSum, cubicCutoffBound, dirichletCutoffErrorConstant_def, ite_eq_right h0]
  by_cases hsin : Real.sin (Real.pi * t) = 0
  · simp only [hsin]
    field_simp [Real.pi_ne_zero, h0]
  · field_simp [Real.pi_ne_zero, h0, hsin]

private def cutoffBoundarySeries (s : ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  -((x : ℂ) ^ (-s) / (2 * (Real.pi : ℂ) * I)) * (-1 : ℂ) ^ (n + 1) *
    cotTerm ((s.im / (2 * Real.pi) / x : ℝ) : ℂ) n

private theorem hasSum_cutoffBoundarySeries {s : ℂ} {x : ℝ}
    (ht : |s.im / (2 * Real.pi) / x| < 1) :
    HasSum (cutoffBoundarySeries s x) (-dirichletCutoffCorrection s x) := by
  let t : ℂ := (s.im / (2 * Real.pi) / x : ℝ)
  let πc : ℂ := (Real.pi : ℂ)
  have hπ : πc ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have H (z : ℂ) : πc / sin (πc * z) - 1 / z =
      πc * (1 / sin (πc * z) - 1 / (πc * z)) := by
    rw [mul_sub]
    congr 1
    · exact (mul_one_div _ _).symm
    · rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hπ, one_mul]
  have hsum : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * cotTerm t n)
      (πc / sin (πc * t) - 1 / t) := by
    by_cases h0 : s.im / (2 * Real.pi) / x = 0
    · simp only [t, h0, ofReal_zero]
      simp
    · exact hasSumLocallyUniformlyOn_alternating_cotTerm.hasSum
        (ofReal_mem_integerComplement_of_abs_lt_one ht h0)
  have h := hsum.mul_left (-((x : ℂ) ^ (-s) / (2 * πc * I)))
  convert h using 1
  · funext n
    simp only [cutoffBoundarySeries, πc, t, mul_assoc]
  · rw [dirichletCutoffCorrection_def]
    -- Fold the normalized frequency and the cast of π to match the partial-fraction formula.
    change -((x : ℂ) ^ (-s) / (2 * I) * (1 / sin (πc * t) - 1 / (πc * t))) = _
    rw [H t]
    field_simp [hπ, I_ne_zero]

private theorem hasSum_cutoffMajorant {σ a t : ℝ} (ha : 0 ≤ a ^ (-σ - 1)) (ht : |t| < 1) :
    ∃ C : ℝ, HasSum (fun n ↦ a ^ (-σ - 1) / (2 * Real.pi ^ 2) *
      (σ * pairedShiftPower 2 t n + |t| * pairedShiftPower 3 t n)) C ∧
      C ≤ a ^ (-σ - 1) * dirichletCutoffErrorConstant σ t := by
  have hquad : HasSum (pairedShiftPower 2 t) (squaredCutoffSum t) := by
    unfold pairedShiftPower squaredCutoffSum
    apply hasSum_one_div_sub_sq_add_one_div_add_sq_real
    by_cases h0 : t = 0
    · exact Or.inl h0
    · exact Or.inr (ofReal_mem_integerComplement_of_abs_lt_one ht h0)
  have hcubic : Summable (pairedShiftPower 3 t) :=
    (hasSum_one_div_sub_pow_add_one_div_add_pow (by decide : 1 < 3) t).summable
  have hcl : ∑' n, pairedShiftPower 3 t n ≤ cubicCutoffBound t :=
    tsum_one_div_sub_pow_add_one_div_add_pow_le (by decide : 1 < 3) ht.le
  refine ⟨_, ((hquad.mul_left σ).add (hcubic.hasSum.mul_left |t|)).mul_left _, ?_⟩
  rw [← cutoffErrorConstant_eq σ t, div_mul_eq_mul_div, mul_div_assoc]
  gcongr

/-- The paired nonzero Fourier modes have a sum equal to the difference of the two cosecant
boundary contributions, up to a bounded remainder. -/
theorem hasSum_cutoffFourier_pair_with_error {s : ℂ} {a b : ℝ}
    (hσ : 0 ≤ s.re) (hab : a ≤ b) (haHalf : ∃ k : ℤ, a = (k : ℝ) + 1 / 2)
    (hbHalf : ∃ k : ℤ, b = (k : ℝ) + 1 / 2) (ha : |s.im / (2 * Real.pi)| < a) :
    let f := (Icc a b).indicator (fun x : ℝ ↦ (x : ℂ) ^ (-s))
    ∃ E : ℂ, HasSum (fun n : ℕ ↦ 𝓕 f ((n : ℝ) + 1) + 𝓕 f (-((n : ℝ) + 1)))
      (dirichletCutoffCorrection s a - dirichletCutoffCorrection s b + E) ∧
      ‖E‖ ≤ a ^ (-s.re - 1) *
        dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a) := by
  dsimp only
  let f := (Icc a b).indicator (fun x : ℝ ↦ (x : ℂ) ^ (-s))
  let F (n : ℕ) := 𝓕 f ((n : ℝ) + 1) + 𝓕 f (-((n : ℝ) + 1))
  let θ := s.im / (2 * Real.pi) / a
  let B (n : ℕ) := cutoffBoundarySeries s b n - cutoffBoundarySeries s a n
  let E (n : ℕ) := F n - B n
  let M (n : ℕ) := a ^ (-s.re - 1) / (2 * Real.pi ^ 2) *
    (s.re * pairedShiftPower 2 θ n + |θ| * pairedShiftPower 3 θ n)
  have ha0 : 0 < a := (abs_nonneg _).trans_lt ha
  have hShift {x : ℝ} (hax : a ≤ x) : |s.im / (2 * Real.pi) / x| < 1 := by
    have hx : 0 < x := ha0.trans_le hax
    rw [abs_div, abs_of_pos hx, div_lt_one hx]
    exact ha.trans_le hax
  have hM (n : ℕ) : ‖E n‖ ≤ M n := by
    have hn : |s.im / (2 * Real.pi)| < ((n : ℝ) + 1) * a :=
      ha.trans_le (le_mul_of_one_le_left ha0.le (le_add_of_nonneg_left (Nat.cast_nonneg n)))
    simpa only [E, F, f, B, M, θ, cutoffBoundarySeries, pairedShiftPower, mul_assoc] using
      norm_cutoffFourier_pair_sub_boundary_le hσ hab haHalf hbHalf n hn
  obtain ⟨C, hsumM, hC⟩ :=
    hasSum_cutoffMajorant (Real.rpow_nonneg ha0.le (-s.re - 1)) (hShift le_rfl)
  have hsumEnorm : Summable fun n ↦ ‖E n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hM hsumM.summable
  have hsumE : Summable E := hsumEnorm.of_norm
  refine ⟨∑' n, E n, ?_, ?_⟩
  · have hB := (hasSum_cutoffBoundarySeries (hShift hab)).sub
      (hasSum_cutoffBoundarySeries (hShift le_rfl))
    have h := hB.add hsumE.hasSum
    rw [neg_sub_neg] at h
    exact h.congr_fun fun n ↦ by
      dsimp only [E, B, F, f]
      abel
  · exact (norm_tsum_le_tsum_norm hsumEnorm).trans
      ((hsumM.tsum_eq ▸ hsumEnorm.tsum_le_tsum hM hsumM.summable).trans hC)

/-- The finite Dirichlet sum between two half-integers differs from its interval integral and
its cosecant boundary correction by at most the explicit remainder bound at the lower endpoint. -/
theorem norm_dirichletSum_sub_cutoffIntegral_le {s : ℂ} {a b : ℝ}
    (hσ : 0 ≤ s.re) (hab : a ≤ b)
    (haHalf : ∃ k : ℤ, a = (k : ℝ) + 1 / 2) (hbHalf : ∃ k : ℤ, b = (k : ℝ) + 1 / 2)
    (ha : |s.im / (2 * Real.pi)| < a) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℂ) ^ (-s)) -
      ((∫ t in a..b, (t : ℂ) ^ (-s)) +
        (dirichletCutoffCorrection s a - dirichletCutoffCorrection s b))‖ ≤
      a ^ (-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a) := by
  obtain ⟨E, hsum, hE⟩ := hasSum_cutoffFourier_pair_with_error hσ hab haHalf hbHalf ha
  have ha0 : 0 < a := (abs_nonneg _).trans_lt ha
  have hpoisson := tendsto_sum_fourier_indicator_Icc_cpow_integral (s := s) ha0 hab
    (notMem_range_intCast_of_halfInteger haHalf) (notMem_range_intCast_of_halfInteger hbHalf)
  dsimp only at hpoisson
  simp_rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_Ico_eq_sum_range] at hpoisson
  simp only [Order.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    add_comm 1] at hpoisson
  have heq := tendsto_nhds_unique hpoisson hsum.tendsto_sum_nat
  rwa [← sub_sub, heq, add_sub_cancel_left]

/-- For `s ≠ 1`, evaluating the interval integral gives the finite Dirichlet-sum
approximation in terms of powers and the cosecant boundary correction. -/
theorem norm_dirichletSum_sub_cutoffApprox_le {s : ℂ} {a b : ℝ}
    (hσ : 0 ≤ s.re) (hs : s ≠ 1) (hab : a ≤ b)
    (haHalf : ∃ k : ℤ, a = (k : ℝ) + 1 / 2) (hbHalf : ∃ k : ℤ, b = (k : ℝ) + 1 / 2)
    (ha : |s.im / (2 * Real.pi)| < a) :
    ‖(∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (n : ℂ) ^ (-s)) -
      (((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) +
        (dirichletCutoffCorrection s a - dirichletCutoffCorrection s b))‖ ≤
      a ^ (-s.re - 1) * dirichletCutoffErrorConstant s.re (s.im / (2 * Real.pi) / a) := by
  have ha0 : 0 < a := (abs_nonneg _).trans_lt ha
  rw [← integral_cpow_neg_of_pos ha0 (ha0.trans_le hab) hs]
  exact norm_dirichletSum_sub_cutoffIntegral_le hσ hab haHalf hbHalf ha

end TauCeti
