/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.RandomField.MetricEntropy
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Real.Sqrt

/-!
# Metric entropy under a logarithmic modulus of continuity

Let `f : E → Ω → ℝ` be a random field on a finite-dimensional real seminormed space `E` (for
instance `ℝ^N`), and `T ⊆ E` a bounded set on which the increments satisfy the logarithmic modulus
`E (f s − f t)² ≤ C |log ‖s − t‖|^{−1−α}` for `‖s − t‖ < η`, with `α > 0` and `η > 0`. This file
shows that the metric entropy of `T` for the canonical pseudometric `d` of `f` grows slowly
enough for the entropy integral to converge.

The canonical distance is small on Euclidean balls of radius `exp(−(C/ε²)^{1/(1+α)})`, so the
covering number `N(ε)` of `T` for `d` is at most a Euclidean covering number at that radius,
which is `exp(O(ε^{−2/(1+α)}))`. Hence `H(ε)^{1/2} = (log N(ε))^{1/2} ≤ a + K ε^{−1/(1+α)}`, and the
exponent `1/(1+α)` is below `1`, so `∫_0^δ H(ε)^{1/2} dε < ∞`.

By Dudley's theory a Gaussian field with a finite entropy integral has a continuous
modification, and Dudley's bound on its modulus of continuity tends to `0`; the estimate here
makes both available for Gaussian fields with a logarithmic modulus, which is the regularity
condition of the Gaussian Kac–Rice formula (Adler–Taylor, (11.2.6)–(11.2.7), p. 268).

## Main results

* `TauCeti.canonicalDist_le_of_logModulus`: points of `T` at distance at most
  `min (min η 1 / 2) (exp(−(max C 1 / ε²)^{1/(1+α)}))` are at canonical distance at most `ε`.
* `TauCeti.exists_sqrtEntropy_le_of_logModulus`: `H(ε)^{1/2} ≤ a + K ε^{−1/(1+α)}` for every
  `ε > 0`, which holds for every `α > −1`.
* `TauCeti.entropyIntegral_lt_top_of_logModulus`: for `α > 0`, the entropy integral up to every
  finite `δ` is finite.
* `TauCeti.IsSecondOrderField.canonicalDiam_lt_top_of_logModulus` and
  `TauCeti.IsSecondOrderField.entropyIntegral_canonicalDiam_div_two_lt_top_of_logModulus`: for a
  second-order field the diameter of `T` for `d` is finite, and for `α > 0` so is the entropy
  integral up to half of it.

## References

* R. J. Adler, J. E. Taylor, *Random Fields and Geometry*, Springer, 2007, Theorem 1.4.1 and
  (1.4.4), pp. 20–21, and (11.2.6)–(11.2.7), p. 268.
-/

public section

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {C α η : ℝ}

/-- **Canonical closeness under a logarithmic modulus.** If a field `f` indexed by a pseudometric
space satisfies `E (f s − f t)² ≤ C |log dist(s, t)|^{−1−α}` for `s, t ∈ T` with
`dist(s, t) < η`, where `α > −1` and `η > 0`, then two points of `T` at distance at most
`min (min η 1 / 2) (exp (−(max C 1 / ε²)^{1/(1+α)}))` are at canonical distance at most `ε`. -/
theorem canonicalDist_le_of_logModulus {X : Type*} [PseudoMetricSpace X] {f : X → Ω → ℝ}
    {T : Set X} (hα : -1 < α) (hη : 0 < η)
    (hmod : ∀ s ∈ T, ∀ t ∈ T, dist s t < η →
      ∫ ω, (f s ω - f t ω) ^ 2 ∂P ≤ C * |Real.log (dist s t)| ^ (-1 - α))
    {ε : ℝ} (hε : 0 < ε) {s t : X} (hs : s ∈ T) (ht : t ∈ T)
    (hst : dist s t ≤ min (min η 1 / 2) (Real.exp (-(max C 1 / ε ^ 2) ^ (1 + α)⁻¹))) :
    canonicalDist f P s t ≤ ε := by
  -- Work with `max C 1 > 0`, for which the modulus still holds.
  have hC : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hmod' : ∀ s ∈ T, ∀ t ∈ T, dist s t < η →
      ∫ ω, (f s ω - f t ω) ^ 2 ∂P ≤ max C 1 * |Real.log (dist s t)| ^ (-1 - α) :=
    fun s hs t ht hst ↦
      (hmod s hs t ht hst).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  set L := (max C 1 / ε ^ 2) ^ (1 + α)⁻¹ with hL
  have hα' : 0 < 1 + α := by linarith
  have hL0 : 0 < L := by positivity
  have hlt : dist s t < η := by
    have := min_le_left η 1
    linarith [min_le_left (min η 1 / 2) (Real.exp (-L))]
  have hbound : max C 1 * |Real.log (dist s t)| ^ (-1 - α) ≤ ε ^ 2 := by
    rcases (dist_nonneg (x := s) (y := t)).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero, abs_zero, Real.zero_rpow (by linarith), mul_zero]
      positivity
    have hlog : L ≤ |Real.log (dist s t)| := by
      have : Real.log (dist s t) ≤ -L :=
        (Real.log_le_iff_le_exp hpos).mpr (hst.trans (min_le_right _ _))
      rw [abs_of_neg (by linarith)]
      linarith
    calc max C 1 * |Real.log (dist s t)| ^ (-1 - α) ≤ max C 1 * L ^ (-1 - α) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL0 hlog (by linarith)) hC.le
      _ = ε ^ 2 := by
          have hexp : (1 + α)⁻¹ * (-1 - α) = -1 := by field_simp; ring
          rw [hL, ← Real.rpow_mul (by positivity), hexp, Real.rpow_neg_one, inv_div]
          field_simp
  rw [canonicalDist_def]
  exact Real.sqrt_le_iff.mpr ⟨hε.le, (hmod' s hs t ht hlt).trans hbound⟩

/-- The arithmetic of the entropy estimate: a count `N ≤ (1 + 2R/r)^n` at a radius
`r ≥ (η/2) e^{−L}` has `(log N)^{1/2} ≤ (n log(1 + 4R/η))^{1/2} + (n L)^{1/2}`. -/
private theorem sqrt_log_le_of_le_pow {N n : ℕ} {R r η L : ℝ} (hR : 0 ≤ R) (hη : 0 < η)
    (hL : 0 ≤ L) (hr : η / 2 * Real.exp (-L) ≤ r) (hN : (N : ℝ) ≤ (1 + 2 * R / r) ^ n) :
    √(Real.log N) ≤ √(n * Real.log (1 + 4 * R / η)) + √n * √L := by
  have hA : 0 ≤ Real.log (1 + 4 * R / η) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have hr0 : 0 < η / 2 * Real.exp (-L) := by positivity
  -- `1 + 2R/r ≤ (1 + 4R/η) e^L`, since `1 ≤ e^L` and `2R/r ≤ 2R / ((η/2) e^{−L})`.
  have hbase : 1 + 2 * R / r ≤ (1 + 4 * R / η) * Real.exp L := by
    have h1 : 2 * R / r ≤ 2 * R / (η / 2 * Real.exp (-L)) :=
      div_le_div_of_nonneg_left (by positivity) hr0 hr
    have h2 : 2 * R / (η / 2 * Real.exp (-L)) = 4 * R / η * Real.exp L := by
      rw [Real.exp_neg]
      field_simp
      ring
    nlinarith [Real.one_le_exp hL, show 0 ≤ 4 * R / η by positivity]
  have hlog : Real.log N ≤ n * Real.log (1 + 4 * R / η) + n * L := by
    rcases N.eq_zero_or_pos with rfl | hN0
    · simp only [Nat.cast_zero, Real.log_zero]
      positivity
    calc Real.log N ≤ Real.log ((1 + 2 * R / r) ^ n) :=
          Real.log_le_log (by exact_mod_cast hN0) hN
      _ = n * Real.log (1 + 2 * R / r) := Real.log_pow _ _
      _ ≤ n * Real.log ((1 + 4 * R / η) * Real.exp L) := by
          gcongr
          have : 0 ≤ 2 * R / r := div_nonneg (by positivity) (hr0.le.trans hr)
          linarith
      _ = n * Real.log (1 + 4 * R / η) + n * L := by
          rw [Real.log_mul (by positivity) (Real.exp_pos L).ne', Real.log_exp, mul_add]
  calc √(Real.log N) ≤ √(n * Real.log (1 + 4 * R / η) + n * L) := Real.sqrt_le_sqrt hlog
    _ ≤ √(n * Real.log (1 + 4 * R / η)) + √(n * L) := Real.sqrt_add_le_add_sqrt _ _
    _ = √(n * Real.log (1 + 4 * R / η)) + √n * √L := by rw [Real.sqrt_mul (Nat.cast_nonneg n) L]

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → Ω → ℝ} {T : Set E}

/-- **The entropy estimate under a logarithmic modulus.** If a field `f` satisfies
`E (f s − f t)² ≤ C |log ‖s − t‖|^{−1−α}` for `s, t` in a bounded set `T` with `‖s − t‖ < η`,
where `α > −1` and `η > 0`, then the square root of the metric entropy of `T` for the canonical
pseudometric of `f` satisfies `H(ε)^{1/2} ≤ a + K ε^{−1/(1+α)}` for all `ε > 0`, for some
constants `a` and `K`. -/
theorem exists_sqrtEntropy_le_of_logModulus (hT : Bornology.IsBounded T) (hα : -1 < α)
    (hη : 0 < η)
    (hmod : ∀ s ∈ T, ∀ t ∈ T, dist s t < η →
      ∫ ω, (f s ω - f t ω) ^ 2 ∂P ≤ C * |Real.log (dist s t)| ^ (-1 - α)) :
    ∃ a K : ℝ, ∀ ε > 0,
      sqrtEntropy (fun t : T ↦ f t) P ε ≤ ENNReal.ofReal (a + K * ε ^ (-(1 + α)⁻¹)) := by
  set C' := max C 1
  have hC'0 : 0 < C' := lt_max_of_lt_right one_pos
  obtain ⟨R, hR⟩ := hT.subset_closedBall 0
  have hTR : T ⊆ closedBall 0 R.toNNReal :=
    hR.trans (closedBall_subset_closedBall (Real.le_coe_toNNReal R))
  set η' := min η 1
  have hη'0 : 0 < η' := lt_min hη one_pos
  refine ⟨√(finrank ℝ E * Real.log (1 + 4 * R.toNNReal / η')),
    √(finrank ℝ E) * C' ^ ((1 + α)⁻¹ / 2), fun ε hε ↦ ?_⟩
  set L := (C' / ε ^ 2) ^ (1 + α)⁻¹ with hL
  set r := min (η' / 2) (Real.exp (-L))
  have hr0 : 0 < r := lt_min (by positivity) (Real.exp_pos _)
  -- A Euclidean `r`-net of `T` inside `T` gives a cover of `T` by canonical `ε`-balls.
  obtain ⟨N, hNT, hNcov, hNcard⟩ :=
    exists_finset_isCover_of_subset_closedBall (ε := r.toNNReal) (by simpa using hr0) hTR
  have hcov : canonicalCoveringNumber (fun t : T ↦ f t) P ε ≤ N.card :=
    canonicalCoveringNumber_le_card_of_isCover hNT hNcov fun s hs t ht hst ↦
      canonicalDist_le_of_logModulus hα hη hmod hε hs ht
        (by rwa [Real.coe_toNNReal r hr0.le] at hst)
  have hne : canonicalCoveringNumber (fun t : T ↦ f t) P ε ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcov
  rw [sqrtEntropy_of_ne_top hne]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : ((canonicalCoveringNumber (fun t : T ↦ f t) P ε).toNat : ℝ) ≤
      (1 + 2 * R.toNNReal / r) ^ finrank ℝ E := by
    refine le_trans ?_ (by simpa [Real.coe_toNNReal _ hr0.le] using hNcard)
    exact_mod_cast ENat.toNat_le_of_le_natCast hcov
  have hrL : η' / 2 * Real.exp (-L) ≤ r := le_min
    (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ L := by positivity
      linarith)))
    (mul_le_of_le_one_left (Real.exp_pos _).le (by linarith [min_le_right η 1]))
  refine (sqrt_log_le_of_le_pow (NNReal.coe_nonneg _) hη'0 (by positivity) hrL hcard).trans_eq ?_
  -- `√L = C'^{γ/2} ε^{−γ}` with `γ = 1/(1+α)`.
  have hsqrtL : √L = C' ^ ((1 + α)⁻¹ / 2) * ε ^ (-(1 + α)⁻¹) := by
    rw [hL, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      Real.div_rpow hC'0.le (by positivity), ← Real.rpow_two, ← Real.rpow_mul hε.le,
      div_eq_mul_inv, Real.rpow_neg hε.le]
    ring_nf
  rw [hsqrtL]
  ring

/-- **Finite entropy integral under a logarithmic modulus.** If a field `f` satisfies
`E (f s − f t)² ≤ C |log ‖s − t‖|^{−1−α}` for `s, t` in a bounded set `T` with `‖s − t‖ < η`,
where `α > 0` and `η > 0`, then the entropy integral `∫_0^δ H(ε)^{1/2} dε` of `T` for the
canonical pseudometric of `f` is finite for every finite `δ`. -/
theorem entropyIntegral_lt_top_of_logModulus (hT : Bornology.IsBounded T) (hα : 0 < α)
    (hη : 0 < η)
    (hmod : ∀ s ∈ T, ∀ t ∈ T, dist s t < η →
      ∫ ω, (f s ω - f t ω) ^ 2 ∂P ≤ C * |Real.log (dist s t)| ^ (-1 - α))
    {δ : ℝ≥0∞} (hδ : δ ≠ ⊤) :
    entropyIntegral (fun t : T ↦ f t) P δ < ⊤ := by
  obtain ⟨a, K, hH⟩ := exists_sqrtEntropy_le_of_logModulus hT (by linarith) hη hmod
  have hγ : -1 < -(1 + α)⁻¹ := neg_lt_neg (inv_lt_one_of_one_lt₀ (by linarith))
  have hint : IntegrableOn (fun ε : ℝ ↦ a + K * ε ^ (-(1 + α)⁻¹)) (Ioc 0 δ.toReal) :=
    (integrableOn_const measure_Ioc_lt_top.ne).add
      (((intervalIntegral.intervalIntegrable_rpow' hγ).1).const_mul K)
  calc entropyIntegral (fun t : T ↦ f t) P δ
      = ∫⁻ ε in {ε : ℝ | 0 < ε ∧ ENNReal.ofReal ε ≤ δ}, sqrtEntropy (fun t : T ↦ f t) P ε :=
        entropyIntegral_def _ _ _
    _ ≤ ∫⁻ ε in Ioc 0 δ.toReal, sqrtEntropy (fun t : T ↦ f t) P ε :=
        lintegral_mono_set fun ε hε ↦ ⟨hε.1, (ENNReal.ofReal_le_iff_le_toReal hδ).mp hε.2⟩
    _ ≤ ∫⁻ ε in Ioc 0 δ.toReal, ENNReal.ofReal (a + K * ε ^ (-(1 + α)⁻¹)) :=
        setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ hH ε hε.1
    _ < ⊤ := hint.lintegral_lt_top

/-- **Finite diameter under a logarithmic modulus.** For a second-order field satisfying the
logarithmic modulus `E (f s − f t)² ≤ C |log ‖s − t‖|^{−1−α}` on a bounded set `T` for
`‖s − t‖ < η`, where `α > −1` and `η > 0`, the diameter of `T` for the canonical pseudometric is
finite. -/
theorem IsSecondOrderField.canonicalDiam_lt_top_of_logModulus
    (hf : IsSecondOrderField (fun t : T ↦ f t) P) (hT : Bornology.IsBounded T) (hα : -1 < α)
    (hη : 0 < η)
    (hmod : ∀ s ∈ T, ∀ t ∈ T, dist s t < η →
      ∫ ω, (f s ω - f t ω) ^ 2 ∂P ≤ C * |Real.log (dist s t)| ^ (-1 - α)) :
    canonicalDiam (fun t : T ↦ f t) P < ⊤ := by
  obtain ⟨a, K, hH⟩ := exists_sqrtEntropy_le_of_logModulus hT hα hη hmod
  refine hf.canonicalDiam_lt_top_of_canonicalCoveringNumber_lt_top (ε := 1) ?_
  exact lt_top_iff_ne_top.mpr fun h ↦ ENNReal.ofReal_ne_top
    (top_unique ((sqrtEntropy_eq_top_iff.mpr h).symm.trans_le (hH 1 one_pos)))

/-- **Finite entropy integral up to half the diameter.** For a second-order field satisfying the
logarithmic modulus `E (f s − f t)² ≤ C |log ‖s − t‖|^{−1−α}` on a bounded set `T` for
`‖s − t‖ < η`, where `α > 0` and `η > 0`, the entropy integral `J(diam T / 2)` for the canonical
pseudometric is finite. -/
theorem IsSecondOrderField.entropyIntegral_canonicalDiam_div_two_lt_top_of_logModulus
    (hf : IsSecondOrderField (fun t : T ↦ f t) P) (hT : Bornology.IsBounded T) (hα : 0 < α)
    (hη : 0 < η)
    (hmod : ∀ s ∈ T, ∀ t ∈ T, dist s t < η →
      ∫ ω, (f s ω - f t ω) ^ 2 ∂P ≤ C * |Real.log (dist s t)| ^ (-1 - α)) :
    entropyIntegral (fun t : T ↦ f t) P (canonicalDiam (fun t : T ↦ f t) P / 2) < ⊤ :=
  entropyIntegral_lt_top_of_logModulus hT hα hη hmod
    (ENNReal.div_lt_top (hf.canonicalDiam_lt_top_of_logModulus hT (by linarith) hη hmod).ne
      two_ne_zero).ne

end TauCeti
