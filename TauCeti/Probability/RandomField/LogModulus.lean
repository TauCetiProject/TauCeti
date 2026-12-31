/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.RandomField.MetricEntropy
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Analysis.Real.Sqrt

/-!
# Metric entropy under a logarithmic or Hölder modulus of continuity

Let `f : E → Ω → ℝ` be a random field on a finite-dimensional real seminormed space `E` (for
instance `ℝ^N`), and `T ⊆ E` a bounded set on which the increments satisfy the logarithmic modulus
`E (f s − f t)² ≤ C |log ‖s − t‖|^{−1−α}` for `‖s − t‖ < η`, with `α > 0` and `η > 0`. This file
shows that the metric entropy of `T` for the canonical pseudometric `d` of `f` grows slowly
enough for the entropy integral to converge.

The canonical distance is small on Euclidean balls of radius `exp(−(C/ε²)^{1/(1+α)})`, so the
covering number `N(ε)` of `T` for `d` is at most a Euclidean covering number at that radius,
which is `exp(O(ε^{−2/(1+α)}))`. Hence `H(ε)^{1/2} = (log N(ε))^{1/2} ≤ a + K ε^{−1/(1+α)}`, and the
exponent `1/(1+α)` is below `1`, so `∫_0^δ H(ε)^{1/2} dε < ∞`.

A Hölder modulus `d(s, t) ≤ C ‖s − t‖^α` with `α > 0` is a logarithmic modulus of every order
near the diagonal, so it gives `H(ε)^{1/2} ≤ a + K ε^{−θ}` for every `θ > 0`, and an entropy
integral `∫_0^δ H(ε)^{1/2} dε ≤ a δ + K δ^{1−θ}`, which for `θ < 1` is small for small `δ`.

By Dudley's theory a Gaussian field with a finite entropy integral has a continuous
modification, and Dudley's bound on its modulus of continuity tends to `0`; the estimate here
makes both available for Gaussian fields with a logarithmic modulus, which is the regularity
condition of the Gaussian Kac–Rice formula (Adler–Taylor, (11.2.6)–(11.2.7), p. 268). The
power bound under a Hölder modulus is what turns Dudley's bound into Hölder continuity.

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
* `TauCeti.exists_sqrtEntropy_le_of_holderModulus` and
  `TauCeti.exists_entropyIntegral_le_of_holderModulus`: under a Hölder modulus,
  `H(ε)^{1/2} ≤ a + K ε^{−θ}` and `∫_0^δ H(ε)^{1/2} dε ≤ a δ + K δ^{1−θ}` for every `θ > 0`.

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

section HolderModulus

/-- A power is dominated by a negative power of the logarithm near `0`: for `|x| < 1`, `p > 0` and
`θ ≥ 0`, `x^p ≤ (p θ)^{−1/θ} |log x|^{−1/θ}`, from `|log x| |x|^{pθ} < 1/(pθ)`. -/
private theorem rpow_le_mul_abs_log_rpow {x p θ : ℝ} (hx : |x| < 1) (hp : 0 < p) (hθ : 0 ≤ θ) :
    x ^ p ≤ (p * θ) ^ (-θ⁻¹) * |Real.log x| ^ (-θ⁻¹) := by
  refine (le_abs_self _).trans <| (Real.abs_rpow_le_abs_rpow x p).trans ?_
  rcases hθ.eq_or_lt with rfl | hθ
  · simpa using Real.rpow_le_one (abs_nonneg x) hx.le hp.le
  rcases (abs_nonneg x).eq_or_lt with h0 | hx0
  · rw [← h0, Real.zero_rpow hp.ne']
    positivity
  have ht : 0 < p * θ := by positivity
  have hlog : 0 < |Real.log x| := by
    rw [← Real.log_abs]
    exact abs_pos.2 (Real.log_neg hx0 hx).ne
  have h := Real.abs_log_mul_self_rpow_lt |x| (p * θ) hx0 hx.le ht
  rw [Real.log_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)] at h
  -- Raise `|log x| |x|^{pθ} ≤ (pθ)⁻¹` to the power `1/θ`.
  have h' : |Real.log x| ^ θ⁻¹ * |x| ^ p ≤ (p * θ) ^ (-θ⁻¹) := by
    calc |Real.log x| ^ θ⁻¹ * |x| ^ p = (|Real.log x| * |x| ^ (p * θ)) ^ θ⁻¹ := by
          rw [Real.mul_rpow hlog.le (by positivity), ← Real.rpow_mul hx0.le,
            mul_inv_cancel_right₀ hθ.ne']
      _ ≤ (p * θ)⁻¹ ^ θ⁻¹ := by
          gcongr
          simpa using h.le
      _ = (p * θ) ^ (-θ⁻¹) := by rw [Real.inv_rpow ht.le, Real.rpow_neg ht.le]
  calc |x| ^ p = |Real.log x| ^ (-θ⁻¹) * (|Real.log x| ^ θ⁻¹ * |x| ^ p) := by
        rw [← mul_assoc, ← Real.rpow_add hlog, neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ |Real.log x| ^ (-θ⁻¹) * (p * θ) ^ (-θ⁻¹) := by gcongr
    _ = _ := mul_comm _ _

/-- **The entropy estimate under a Hölder modulus.** If the canonical pseudometric of a field `f`
satisfies `d(s, t) ≤ C ‖s − t‖^α` for `s, t` in a bounded set `T`, where `α > 0`, then for every
`θ > 0` the square root of the metric entropy of `T` for `d` satisfies
`H(ε)^{1/2} ≤ a + K ε^{−θ}` for all `ε > 0`, for some constants `a` and `K`. The Hölder modulus is
a logarithmic modulus of every order, `‖s − t‖^{2α} ≤ c |log ‖s − t‖|^{−1/θ}` near the diagonal. -/
theorem exists_sqrtEntropy_le_of_holderModulus (hT : Bornology.IsBounded T) (hα : 0 < α)
    (hd : ∀ s ∈ T, ∀ t ∈ T, canonicalDist f P s t ≤ C * dist s t ^ α) {θ : ℝ} (hθ : 0 < θ) :
    ∃ a K : ℝ, ∀ ε > 0,
      sqrtEntropy (fun t : T ↦ f t) P ε ≤ ENNReal.ofReal (a + K * ε ^ (-θ)) := by
  -- The logarithmic modulus of order `θ⁻¹ − 1 > −1` below distance `1`.
  have hmod : ∀ s ∈ T, ∀ t ∈ T, dist s t < 1 →
      ∫ ω, (f s ω - f t ω) ^ 2 ∂P ≤
        C ^ 2 * (2 * α * θ) ^ (-θ⁻¹) * |Real.log (dist s t)| ^ (-1 - (θ⁻¹ - 1)) := by
    intro s hs t ht hst
    rw [← canonicalDist_sq, show -1 - (θ⁻¹ - 1) = -θ⁻¹ by ring, mul_assoc]
    calc canonicalDist f P s t ^ 2 ≤ (C * dist s t ^ α) ^ 2 :=
          pow_le_pow_left₀ (canonicalDist_nonneg ..) (hd s hs t ht) 2
      _ = C ^ 2 * dist s t ^ (2 * α) := by
          rw [mul_pow, ← Real.rpow_mul_natCast dist_nonneg]
          ring_nf
      _ ≤ _ := by
          gcongr
          exact rpow_le_mul_abs_log_rpow (by rwa [abs_of_nonneg dist_nonneg]) (by positivity)
            hθ.le
  obtain ⟨a, K, h⟩ := exists_sqrtEntropy_le_of_logModulus hT
    (by linarith [inv_pos.2 hθ] : -1 < θ⁻¹ - 1) one_pos hmod
  exact ⟨a, K, fun ε hε ↦ by simpa [show 1 + (θ⁻¹ - 1) = θ⁻¹ by ring] using h ε hε⟩

/-- The entropy integral under a Hölder modulus for `θ ∈ (0, 1)`, by integrating the bound
`H(ε)^{1/2} ≤ a + K ε^{−θ}` of `exists_sqrtEntropy_le_of_holderModulus`. -/
private theorem exists_entropyIntegral_le_of_holderModulus_of_lt_one (hT : Bornology.IsBounded T)
    (hα : 0 < α) (hd : ∀ s ∈ T, ∀ t ∈ T, canonicalDist f P s t ≤ C * dist s t ^ α) {θ : ℝ}
    (hθ : 0 < θ) (hθ1 : θ < 1) :
    ∃ a K : ℝ, 0 ≤ a ∧ 0 ≤ K ∧ ∀ δ : ℝ,
      entropyIntegral (fun t : T ↦ f t) P (ENNReal.ofReal δ) ≤
        ENNReal.ofReal (a * δ + K * δ ^ (1 - θ)) := by
  obtain ⟨a, K, hH⟩ := exists_sqrtEntropy_le_of_holderModulus hT hα hd hθ
  refine ⟨|a|, |K| / (1 - θ), abs_nonneg a, div_nonneg (abs_nonneg K) (by linarith),
    fun δ ↦ ?_⟩
  rcases lt_or_ge δ 0 with hδ | hδ
  · simp [ENNReal.ofReal_of_nonpos hδ.le, entropyIntegral_zero]
  have hγ : -1 < -θ := by linarith
  have hrpow : IntegrableOn (fun ε : ℝ ↦ ε ^ (-θ)) (Ioc 0 δ) :=
    (intervalIntegral.intervalIntegrable_rpow' hγ).1
  have hint : IntegrableOn (fun ε : ℝ ↦ |a| + |K| * ε ^ (-θ)) (Ioc 0 δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).add (hrpow.const_mul |K|)
  -- `∫_0^δ (|a| + |K| ε^{−θ}) dε = |a| δ + |K| δ^{1−θ} / (1 − θ)`.
  have hval : ∫ ε in Ioc 0 δ, (|a| + |K| * ε ^ (-θ)) =
      |a| * δ + |K| / (1 - θ) * δ ^ (1 - θ) := by
    rw [← intervalIntegral.integral_of_le hδ, intervalIntegral.integral_add intervalIntegrable_const
      ((intervalIntegral.intervalIntegrable_rpow' hγ).const_mul |K|)]
    simp [integral_rpow (Or.inl hγ), show -θ + 1 = 1 - θ by ring,
      Real.zero_rpow (sub_ne_zero.2 hθ1.ne')]
    ring
  calc entropyIntegral (fun t : T ↦ f t) P (ENNReal.ofReal δ)
      = ∫⁻ ε in Ioc 0 δ, sqrtEntropy (fun t : T ↦ f t) P ε := by
        rw [entropyIntegral_def]
        congr 2
        ext ε
        simp [ENNReal.ofReal_le_ofReal_iff hδ]
    _ ≤ ∫⁻ ε in Ioc 0 δ, ENNReal.ofReal (|a| + |K| * ε ^ (-θ)) :=
        setLIntegral_mono' measurableSet_Ioc fun ε hε ↦ (hH ε hε.1).trans
          (ENNReal.ofReal_le_ofReal (add_le_add (le_abs_self a)
            (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.rpow_nonneg hε.1.le _))))
    _ = ENNReal.ofReal (|a| * δ + |K| / (1 - θ) * δ ^ (1 - θ)) := by
        rw [← hval, ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun ε hε ↦
            add_nonneg (abs_nonneg a) (mul_nonneg (abs_nonneg K)
              (Real.rpow_nonneg hε.1.le _))))]

/-- **The entropy integral under a Hölder modulus.** If the canonical pseudometric of a field `f`
satisfies `d(s, t) ≤ C ‖s − t‖^α` for `s, t` in a bounded set `T`, where `α > 0`, then for every
`θ > 0` there are constants `a, K ≥ 0` with `∫_0^δ H(ε)^{1/2} dε ≤ a δ + K δ^{1−θ}` for all
`δ ≥ 0`, and the entropy integral up to `ENNReal.ofReal δ = 0` vanishes for `δ < 0`. For
`θ ∈ (0, 1)` and small `δ > 0` the entropy integral is thus at most a multiple of `δ^{1−θ}`. -/
theorem exists_entropyIntegral_le_of_holderModulus (hT : Bornology.IsBounded T) (hα : 0 < α)
    (hd : ∀ s ∈ T, ∀ t ∈ T, canonicalDist f P s t ≤ C * dist s t ^ α) {θ : ℝ} (hθ : 0 < θ) :
    ∃ a K : ℝ, 0 ≤ a ∧ 0 ≤ K ∧ ∀ δ : ℝ,
      entropyIntegral (fun t : T ↦ f t) P (ENNReal.ofReal δ) ≤
        ENNReal.ofReal (a * δ + K * δ ^ (1 - θ)) := by
  rcases lt_or_ge θ 1 with hθ1 | hθ1
  · exact exists_entropyIntegral_le_of_holderModulus_of_lt_one hT hα hd hθ hθ1
  -- For `θ ≥ 1`, the bound `a δ + K δ^{1/2}` for `θ = 1/2` is at most `(a + K) δ + K δ^{1−θ}`.
  obtain ⟨a, K, ha, hK, hJ⟩ := exists_entropyIntegral_le_of_holderModulus_of_lt_one hT hα hd
    (θ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨a + K, K, by positivity, hK, fun δ ↦ ?_⟩
  rcases lt_or_ge δ 0 with hδ | hδ
  · simp [ENNReal.ofReal_of_nonpos hδ.le, entropyIntegral_zero]
  refine (hJ δ).trans (ENNReal.ofReal_le_ofReal ?_)
  have h : δ ^ (1 - 1 / 2 : ℝ) ≤ δ + δ ^ (1 - θ) := by
    rcases hδ.eq_or_lt with rfl | hδ
    · rw [Real.zero_rpow (by norm_num)]
      positivity
    rcases le_or_gt δ 1 with hδ1 | hδ1
    · linarith [Real.rpow_le_one hδ.le hδ1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2),
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith : 1 - θ ≤ 0)]
    · have := Real.rpow_le_rpow_of_exponent_le hδ1.le (by norm_num : (1 - 1 / 2 : ℝ) ≤ 1)
      rw [Real.rpow_one] at this
      linarith [Real.rpow_nonneg hδ.le (1 - θ)]
  nlinarith [mul_le_mul_of_nonneg_left h hK]

end HolderModulus

end TauCeti
