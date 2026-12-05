/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.PSeries.Shifted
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

* `TauCeti.dirichletCutoffCorrection`: the contribution at a single endpoint.
* `TauCeti.dirichletCutoffErrorConstant`: the constant in the finite cutoff remainder bound.
* `TauCeti.hasSum_cutoffFourier_pair_with_error`: the paired Fourier series and its error bound.
* `TauCeti.norm_dirichletSum_sub_cutoffIntegral_le`: the finite Dirichlet-sum estimate with
  an interval integral.
* `TauCeti.norm_dirichletSum_sub_cutoffApprox_le`: the estimate with an evaluated integral.

## References

* Alex Kontorovich, Terence Tao and contributors, *Prime Number Theorem and More*,
  [`lemma_abadsumas`][Axiom-cutoff]. The paired boundary summation and remainder
  comparison are adapted to Tau Ceti's native Fourier and reciprocal-power results.

[Axiom-cutoff]: https://github.com/AxiomMath/PrimeNumberTheoremAnd/blob/d71f7b41560c1487cc6b9fbbe6914b55fd8aac13/PrimeNumberTheoremAnd/IEANTN/ZetaAppendix.lean#L4674-L4965
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped FourierTransform Topology

namespace TauCeti

private theorem ofReal_mem_integerComplement_of_abs_lt_one {t : ℝ} (ht : |t| < 1)
    (ht0 : t ≠ 0) : (t : ℂ) ∈ integerComplement := by
  rintro ⟨k, hk⟩
  have he : (k : ℝ) = t := by exact_mod_cast hk
  have hklt : |k| < 1 := by exact_mod_cast (show |(k : ℝ)| < 1 by rw [he]; exact ht)
  rw [abs_lt] at hklt
  have hk0 : k = 0 := by omega
  exact ht0 (by simpa [hk0] using he.symm)

private theorem not_mem_range_intCast_of_halfInteger {x : ℝ}
    (hx : ∃ k : ℤ, x = (k : ℝ) + 1 / 2) : x ∉ Set.range (Int.cast : ℤ → ℝ) := by
  rintro ⟨m, hm⟩
  obtain ⟨k, hk⟩ := hx
  have he : (2 * m : ℤ) = 2 * k + 1 := by
    exact_mod_cast (show 2 * (m : ℝ) = 2 * (k : ℝ) + 1 by linarith)
  omega

private theorem cotTerm_zero (n : ℕ) : cotTerm (0 : ℂ) n = 0 := by
  simp only [cotTerm, zero_sub, zero_add]
  rw [one_div_neg_eq_neg_one_div, neg_add_cancel]

private def pairedShiftPower (k : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1 - t) ^ k + 1 / ((n : ℝ) + 1 + t) ^ k

private def squaredCutoffSum (t : ℝ) : ℝ :=
  if t = 0 then Real.pi ^ 2 / 3 else Real.pi ^ 2 / Real.sin (Real.pi * t) ^ 2 - 1 / t ^ 2

private def cubicCutoffBound (t : ℝ) : ℝ :=
  1 / (1 - |t|) ^ 3 + (2 * (riemannZeta 3).re - 1)

private theorem hasSum_pairedShiftSquare {t : ℝ}
    (ht : t = 0 ∨ (t : ℂ) ∈ integerComplement) :
    HasSum (pairedShiftPower 2 t) (squaredCutoffSum t) := by
  by_cases h0 : t = 0
  · subst t
    have h : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
      simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    convert h.add h using 1
    · funext n
      simp [pairedShiftPower]
    · simp [squaredCutoffSum]
      ring
  · have hc := hasSum_one_div_sub_sq_add_one_div_add_sq (ht.resolve_left h0)
    have he (n : ℕ) : ((t : ℂ) - (n + 1)) ^ 2 = (((n : ℂ) + 1) - (t : ℂ)) ^ 2 := by
      ring
    have h := Complex.hasSum_re (hc.congr_fun fun n ↦ by rw [he])
    change HasSum (fun n : ℕ ↦
      1 / ((n : ℝ) + 1 - t) ^ 2 + 1 / ((n : ℝ) + 1 + t) ^ 2) (squaredCutoffSum t)
    simpa only [squaredCutoffSum, ite_eq_right h0, ← ofReal_natCast, ← ofReal_one, ← ofReal_add,
      ← ofReal_sub, ← ofReal_mul, ← ofReal_div, ← ofReal_pow, ← ofReal_sin, ofReal_re, add_comm t]
      using h

/-- The nonzero-mode contribution at the lower cutoff `x`. The contribution at the upper cutoff
has the opposite sign. The expression is zero when `s.im = 0`. -/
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
theorem dirichletCutoffCorrection_eq_zero_of_im_eq_zero {s : ℂ} (hs : s.im = 0) (x : ℝ) :
    dirichletCutoffCorrection s x = 0 := by
  simp [dirichletCutoffCorrection_def, hs]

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
    simp [squaredCutoffSum]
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

private theorem hasSum_cutoffMajorant {σ a t : ℝ} (ha : 0 ≤ a ^ (-σ - 1)) (ht : |t| < 1) :
    ∃ C : ℝ, HasSum (fun n ↦ a ^ (-σ - 1) / (2 * Real.pi ^ 2) *
      (σ * pairedShiftPower 2 t n + |t| * pairedShiftPower 3 t n)) C ∧
      C ≤ a ^ (-σ - 1) * dirichletCutoffErrorConstant σ t := by
  have hquad := hasSum_pairedShiftSquare (t := t) (by
    by_cases h0 : t = 0
    · exact Or.inl h0
    · exact Or.inr (ofReal_mem_integerComplement_of_abs_lt_one ht h0))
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
  have hBoundary {x : ℝ} (hax : a ≤ x) :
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
      · have ht0 : t = 0 := by
          change ((s.im / (2 * Real.pi) / x : ℝ) : ℂ) = 0
          rw [h0, ofReal_zero]
        simp [ht0, cotTerm_zero]
      · exact hasSumLocallyUniformlyOn_alternating_cotTerm.hasSum
          (ofReal_mem_integerComplement_of_abs_lt_one (hShift hax) h0)
    have h := hsum.mul_left (-((x : ℂ) ^ (-s) / (2 * πc * I)))
    convert h using 1
    · funext n
      simp only [cutoffBoundarySeries, πc, t, mul_assoc]
    · rw [dirichletCutoffCorrection_def]
      change -((x : ℂ) ^ (-s) / (2 * I) * (1 / sin (πc * t) - 1 / (πc * t))) = _
      rw [H t]
      field_simp [hπ, I_ne_zero]
  refine ⟨∑' n, E n, ?_, ?_⟩
  · have hB := (hBoundary hab).sub (hBoundary le_rfl)
    have h := hB.add hsumE.hasSum
    rw [neg_sub_neg] at h
    exact h.congr_fun fun n ↦ by
      change F n = B n + (F n - B n)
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
    (not_mem_range_intCast_of_halfInteger haHalf) (not_mem_range_intCast_of_halfInteger hbHalf)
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
  have hpow : ∫ t in a..b, (t : ℂ) ^ (-s) =
      ((b : ℂ) ^ (1 - s) - (a : ℂ) ^ (1 - s)) / (1 - s) := by
    rw [integral_cpow (Or.inr ⟨fun h ↦ hs (by linear_combination -h), fun h ↦
      (ha0.trans_le (Set.uIcc_of_le hab ▸ h).1).ne' rfl⟩), neg_add_eq_sub]
  rw [← hpow]
  exact norm_dirichletSum_sub_cutoffIntegral_le hσ hab haHalf hbHalf ha

end TauCeti
