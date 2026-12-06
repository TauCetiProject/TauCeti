/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Independence.ConvolutionPower

/-!
# The hitting-time theorem

A random walk on `ℤ` whose steps are at least `-1` can only move down one unit at a time, so it
cannot jump over a level below its starting point. The hitting-time theorem computes the law of
the first time it reaches `0`: started at `k`, the walk first reaches `0` at time `t ≥ 1` with
probability `k / t` times the probability that it is at `0` at time `t`. We state it in the
multiplied form `t · P(first hit at t) = k · P(S_t = 0)`, which also holds at `t = 0`.

The theorem is the bridge between a Galton–Watson process and a random walk: exploring the
family tree one individual at a time, the number of individuals found but not yet explored moves
by the number of children of the explored individual minus one, and the total progeny is the
first time this walk, started at `1`, reaches `0`.

## Main results

* `TauCeti.Probability.natCast_mul_measure_pi_firstHit_eq`: the theorem for a walk with steps
  `xᵢ - 1`, where `x₀, …, x_{t-1}` are the coordinates of a product of copies of a σ-finite
  measure `ρ` on `ℕ`. The walk `k + x₀ + ⋯ + x_{s-1} - s` is positive at time `s` exactly when
  `s < k + x₀ + ⋯ + x_{s-1}`, so the statement involves only natural numbers.
* `TauCeti.Probability.natCast_mul_measure_pi_firstHit_eq_convolutionPower`: the same for a
  probability measure `ρ`, with the probability that the walk is at `0` written as a mass of the
  convolution power `ρ^{*t}`.
* `TauCeti.Probability.natCast_mul_measure_firstHit_eq`: the theorem for independent, identically
  distributed integer-valued steps `Y₀, Y₁, …` with `Yᵢ ≥ -1` almost surely, on any probability
  space.

## Implementation notes

The proof is that of van der Hofstad and Keane, by induction on `t`. Conditioning on the first
step `x₀ = a` turns the walk started at `k ≥ 1` into the walk started at `k + a - 1` with one step
fewer, and by exchangeability of the steps the mean of `x₀` on the event `{S_t = 0}` is `1 / t`
times the mean of `x₀ + ⋯ + x_{t-1} = t - k` there.

## References

* R. van der Hofstad and M. Keane, *An elementary proof of the hitting time theorem*, Amer. Math.
  Monthly 115 (2008), 753–756.
* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Theorem 3.14; the theorem is due to Otter for `k = 1` and to Kemperman and Dwass in
  general.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace TauCeti.Probability

variable {ρ : Measure ℕ} [SigmaFinite ρ]

/-- Integrating over a product of `t + 1` copies of a measure on `ℕ` by splitting off the first
coordinate. -/
private theorem lintegral_pi_fin_succ (t : ℕ) (f : (Fin (t + 1) → ℕ) → ℝ≥0∞) :
    ∫⁻ x, f x ∂Measure.pi (fun _ ↦ ρ) =
      ∑' a, (∫⁻ x, f (Fin.cons a x) ∂Measure.pi (fun _ ↦ ρ)) * ρ {a} := by
  rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ ρ) 0).symm.lintegral_comp
    (measurable_of_countable f), lintegral_prod _ (measurable_of_countable _).aemeasurable,
    lintegral_countable']
  simp

/-- The measure of a set under a product of `t + 1` copies of a measure on `ℕ`, by splitting off
the first coordinate. -/
private theorem measure_pi_fin_succ (t : ℕ) (E : Set (Fin (t + 1) → ℕ)) :
    Measure.pi (fun _ ↦ ρ) E = ∑' a, Measure.pi (fun _ ↦ ρ) {x | Fin.cons a x ∈ E} * ρ {a} := by
  rw [← lintegral_indicator_one MeasurableSet.of_discrete,
    lintegral_pi_fin_succ]
  congr 1 with a
  congr 1
  rw [← lintegral_indicator_one MeasurableSet.of_discrete]
  exact lintegral_congr fun x ↦ by by_cases hx : Fin.cons a x ∈ E <;> simp [hx]

/-- The walk started at `k ≥ 1` first reaches `0` at time `t + 1` with first step `a - 1`
exactly when the walk of the remaining steps, started at `k + a - 1`, first reaches `0` at
time `t`. -/
private theorem cons_preimage_firstHit {t k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    {x : Fin t → ℕ | (Fin.cons a x : Fin (t + 1) → ℕ) ∈ {x : Fin (t + 1) → ℕ |
        (∀ s < t + 1, s < k + ∑ i : Fin (t + 1) with i.val < s, x i) ∧ k + ∑ i, x i = t + 1}} =
      {x : Fin t → ℕ | (∀ s < t, s < k + a - 1 + ∑ i : Fin t with i.val < s, x i) ∧
        k + a - 1 + ∑ i, x i = t} := by
  ext x
  -- a partial sum of `Fin.cons a x` is `a` plus the partial sum of `x` with one term fewer
  have hcons (s : ℕ) : ∑ i : Fin (t + 1) with i.val < s + 1, (Fin.cons a x : Fin (t + 1) → ℕ) i =
      a + ∑ i : Fin t with i.val < s, x i := by
    simp [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Set.mem_ofPred_eq, Fin.sum_cons]
  refine and_congr ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩ (by omega)
  · have := h (s + 1) (by omega)
    rw [hcons] at this
    omega
  · rcases s with _ | s
    · simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
      omega
    · rw [hcons]
      have := h s (by omega)
      omega

/-- The walk started at `k ≥ 1` is at `0` at time `t + 1` with first step `a - 1` exactly when
the walk of the remaining steps, started at `k + a - 1`, is at `0` at time `t`. -/
private theorem cons_preimage_hit {t k : ℕ} (hk : 1 ≤ k) (a : ℕ) :
    {x : Fin t → ℕ | (Fin.cons a x : Fin (t + 1) → ℕ) ∈
      {x : Fin (t + 1) → ℕ | k + ∑ i, x i = t + 1}} =
      {x : Fin t → ℕ | k + a - 1 + ∑ i, x i = t} := by
  ext x
  simp only [Set.mem_ofPred_eq, Fin.sum_cons]
  omega

/-- Exchangeability of the steps: on the event that the walk started at `k` is at `0` at time
`t`, the steps add up to `t - k`, and each of them has the same mean there. -/
private theorem natCast_mul_setLIntegral_pi_hit (t k : ℕ) (j : Fin t) :
    (t : ℝ≥0∞) * ∫⁻ x in {x : Fin t → ℕ | k + ∑ i, x i = t}, (x j : ℝ≥0∞) ∂Measure.pi (fun _ ↦ ρ) =
      (t - k : ℕ) * Measure.pi (fun _ ↦ ρ) {x : Fin t → ℕ | k + ∑ i, x i = t} := by
  set B := {x : Fin t → ℕ | k + ∑ i, x i = t}
  have hB : MeasurableSet B := MeasurableSet.of_discrete
  have hswap (i : Fin t) : ∫⁻ x in B, (x i : ℝ≥0∞) ∂Measure.pi (fun _ ↦ ρ) =
      ∫⁻ x in B, (x j : ℝ≥0∞) ∂Measure.pi (fun _ ↦ ρ) := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin t ↦ ρ) (Equiv.swap j i)
    rw [← h.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
    congr 1
    · congr 1
      ext x
      simp only [B, Set.mem_preimage, Set.mem_ofPred_eq, MeasurableEquiv.coe_piCongrLeft]
      rw [← Equiv.sum_comp (Equiv.swap j i)]
      simp [Equiv.piCongrLeft_apply_eq_cast]
    · ext x
      have hx := Equiv.piCongrLeft_apply_apply (fun _ ↦ ℕ) (Equiv.swap j i) x j
      rw [Equiv.swap_apply_left] at hx
      rw [MeasurableEquiv.coe_piCongrLeft, hx]
  calc (t : ℝ≥0∞) * ∫⁻ x in B, (x j : ℝ≥0∞) ∂Measure.pi (fun _ ↦ ρ)
      = ∑ i : Fin t, ∫⁻ x in B, (x i : ℝ≥0∞) ∂Measure.pi (fun _ ↦ ρ) := by simp [hswap]
    _ = ∫⁻ x in B, ((∑ i, x i : ℕ) : ℝ≥0∞) ∂Measure.pi (fun _ ↦ ρ) := by
      rw [← lintegral_finsetSum _ fun i _ ↦ measurable_of_countable _]
      simp
    _ = ∫⁻ _ in B, ((t - k : ℕ) : ℝ≥0∞) ∂Measure.pi (fun _ ↦ ρ) := by
      refine setLIntegral_congr_fun hB fun x hx ↦ ?_
      simp only [B, Set.mem_ofPred_eq] at hx
      congr 1
      omega
    _ = (t - k : ℕ) * Measure.pi (fun _ ↦ ρ) B := setLIntegral_const _ _

/-- The mean of the first step on the event that the walk started at `k ≥ 1` is at `0` at time
`t + 1`, by splitting off the first step. -/
private theorem setLIntegral_pi_hit_eval_zero {t k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ x in {x : Fin (t + 1) → ℕ | k + ∑ i, x i = t + 1}, (x 0 : ℝ≥0∞) ∂Measure.pi (fun _ ↦ ρ) =
      ∑' a, (a * Measure.pi (fun _ ↦ ρ) {x : Fin t → ℕ | k + a - 1 + ∑ i, x i = t}) * ρ {a} := by
  rw [← lintegral_indicator MeasurableSet.of_discrete,
    lintegral_pi_fin_succ]
  congr 1 with a
  congr 1
  rw [← cons_preimage_hit hk a,
    ← lintegral_indicator_const MeasurableSet.of_discrete]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : k + (a + ∑ i, x i) = t + 1 <;> simp [hx]

/-- The first-step decomposition of the hitting-time theorem: if the theorem holds at time `t`
for every starting point, then `t P(first hit at t + 1) = (k - 1) P(S_{t+1} = 0) +
E[x₀; S_{t+1} = 0]` for the walk started at `k ≥ 1`. -/
private theorem natCast_mul_measure_pi_firstHit_succ {t k : ℕ} (hk : 1 ≤ k)
    (ih : ∀ k, (t : ℝ≥0∞) * Measure.pi (fun _ ↦ ρ) {x : Fin t → ℕ |
        (∀ s < t, s < k + ∑ i : Fin t with i.val < s, x i) ∧ k + ∑ i, x i = t} =
      k * Measure.pi (fun _ ↦ ρ) {x : Fin t → ℕ | k + ∑ i, x i = t}) :
    (t : ℝ≥0∞) * Measure.pi (fun _ ↦ ρ) {x : Fin (t + 1) → ℕ |
        (∀ s < t + 1, s < k + ∑ i : Fin (t + 1) with i.val < s, x i) ∧ k + ∑ i, x i = t + 1} =
      (k - 1 : ℕ) * Measure.pi (fun _ ↦ ρ) {x : Fin (t + 1) → ℕ | k + ∑ i, x i = t + 1} +
        ∫⁻ x in {x : Fin (t + 1) → ℕ | k + ∑ i, x i = t + 1}, (x 0 : ℝ≥0∞)
          ∂Measure.pi (fun _ ↦ ρ) := by
  rw [measure_pi_fin_succ, measure_pi_fin_succ, setLIntegral_pi_hit_eval_zero hk,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  simp_rw [cons_preimage_firstHit hk, cons_preimage_hit hk]
  congr 1 with a
  rw [← mul_assoc, ih, ← mul_assoc, ← add_mul, ← add_mul]
  congr 2
  norm_cast
  omega

/-- **The hitting-time theorem** for steps `xᵢ - 1`, where `x₀, …, x_{t-1}` are the coordinates
of a product of `t` copies of a σ-finite measure `ρ` on `ℕ`. The walk
`S_s = k + x₀ + ⋯ + x_{s-1} - s` started at `k` first reaches `0` at time `t` when `S_s > 0` for
every `s < t`, which reads `s < k + x₀ + ⋯ + x_{s-1}`, and `S_t = 0`, which reads
`k + x₀ + ⋯ + x_{t-1} = t`; the measure of this event times `t` is the measure of `{S_t = 0}`
times `k`. -/
theorem natCast_mul_measure_pi_firstHit_eq (t k : ℕ) :
    (t : ℝ≥0∞) * Measure.pi (fun _ ↦ ρ) {x : Fin t → ℕ |
        (∀ s < t, s < k + ∑ i : Fin t with i.val < s, x i) ∧ k + ∑ i, x i = t} =
      k * Measure.pi (fun _ ↦ ρ) {x : Fin t → ℕ | k + ∑ i, x i = t} := by
  induction t generalizing k with
  | zero =>
    cases k <;> simp
  | succ t ih =>
    -- From `k = 0` the walk is not positive at time `0`, and for `k > t + 1` it cannot reach `0`
    -- by time `t + 1`: both events are empty.
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h : {x : Fin (t + 1) → ℕ | (∀ s < t + 1, s < 0 + ∑ i : Fin (t + 1) with i.val < s, x i) ∧
          0 + ∑ i, x i = t + 1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ by simpa using hx.1 0 t.succ_pos
      rw [h]
      simp
    rcases lt_or_ge (t + 1) k with hkt | hkt
    · have h (x : Fin (t + 1) → ℕ) : k + ∑ i, x i ≠ t + 1 := by omega
      simp [h]
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · -- One step: the walk started at `k` is at `0` at time `1` only if `k = 1`.
      obtain rfl : k = 1 := by omega
      simp only [zero_add, Nat.cast_one, one_mul]
      congr 1 with x
      simp
    -- Multiply the first-step decomposition by `t + 1` and use exchangeability,
    -- `(t + 1) E[x₀; S_{t+1} = 0] = (t + 1 - k) P(S_{t+1} = 0)`, then cancel `t`.
    have hexch := natCast_mul_setLIntegral_pi_hit (ρ := ρ) (t + 1) k 0
    have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast ht.ne'
    refine (ENNReal.mul_right_inj ht0 (ENNReal.natCast_ne_top t)).1 ?_
    calc (t : ℝ≥0∞) * ((t + 1 : ℕ) * Measure.pi (fun _ ↦ ρ) {x : Fin (t + 1) → ℕ |
          (∀ s < t + 1, s < k + ∑ i : Fin (t + 1) with i.val < s, x i) ∧ k + ∑ i, x i = t + 1})
        = (t + 1 : ℕ) * ((k - 1 : ℕ) * Measure.pi (fun _ ↦ ρ)
            {x : Fin (t + 1) → ℕ | k + ∑ i, x i = t + 1}) + (t + 1 - k : ℕ) *
              Measure.pi (fun _ ↦ ρ) {x : Fin (t + 1) → ℕ | k + ∑ i, x i = t + 1} := by
          rw [← hexch, ← mul_add, ← natCast_mul_measure_pi_firstHit_succ hk ih]
          ring
      _ = t * (k * Measure.pi (fun _ ↦ ρ) {x : Fin (t + 1) → ℕ | k + ∑ i, x i = t + 1}) := by
          rw [← mul_assoc, ← mul_assoc, ← add_mul]
          congr 1
          norm_cast
          rw [Nat.mul_sub, Nat.mul_one]
          zify [hk, hkt, Nat.le_mul_of_pos_right (t + 1) hk]
          ring

omit [SigmaFinite ρ] in
/-- The hitting-time theorem for steps `xᵢ - 1` with `xᵢ` independent of law `ρ`, in terms of
the convolution power `ρ^{*(k + m)}`: the walk started at `k` first reaches `0` at time `k + m`
with probability `k / (k + m)` times `ρ^{*(k + m)} {m}`, the probability that `k + m` steps
`x₀, …, x_{k+m-1}` add up to `m`. For `k = 1` the right side is the mass `ρ^{*t} {t - 1}` of
Dwass's formula for the total progeny of a Galton–Watson process. -/
theorem natCast_mul_measure_pi_firstHit_eq_convolutionPower [IsProbabilityMeasure ρ] (k m : ℕ) :
    ((k + m : ℕ) : ℝ≥0∞) * Measure.pi (fun _ ↦ ρ) {x : Fin (k + m) → ℕ |
        (∀ s < k + m, s < k + ∑ i : Fin (k + m) with i.val < s, x i) ∧ k + ∑ i, x i = k + m} =
      k * ρ.convolutionPower (k + m) {m} := by
  rw [natCast_mul_measure_pi_firstHit_eq]
  simp_rw [Nat.add_left_cancel_iff]
  rw [(ρ.hasLaw_sum_pi_convolutionPower (k + m)).measure_eq (p := (· = m))
    MeasurableSet.of_discrete, Set.ofPred_eq_eq_singleton]

/-- **The hitting-time theorem** (Otter, Kemperman, Dwass). Let `Y₀, Y₁, …` be independent,
identically distributed integer-valued random variables with `Y₀ ≥ -1` almost surely, and let
`S_s = k + Y₀ + ⋯ + Y_{s-1}` be the walk started at `k`. Then `t` times the probability that the
walk first reaches `0` at time `t`, being positive at every time `s < t` and `0` at time `t`, is
`k` times the probability that it is at `0` at time `t`. For `t ≥ 1` this says that the walk first
reaches `0` at time `t` with probability `k / t` times the probability that it is at `0` then. -/
theorem natCast_mul_measure_firstHit_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {Y : ℕ → Ω → ℤ} (hindep : iIndepFun Y μ) (hident : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hY : ∀ᵐ ω ∂μ, -1 ≤ Y 0 ω) (k t : ℕ) :
    (t : ℝ≥0∞) * μ {ω | (∀ s < t, 0 < k + ∑ i ∈ range s, Y i ω) ∧
        k + ∑ i ∈ range t, Y i ω = 0} =
      k * μ {ω | k + ∑ i ∈ range t, Y i ω = 0} := by
  have := hindep.isProbabilityMeasure
  -- The steps are `ξᵢ - 1` for the independent, identically distributed `ℕ`-valued `ξᵢ = Yᵢ + 1`.
  set g : ℤ → ℕ := fun y ↦ (y + 1).toNat
  have hξ : HasLaw (fun ω (i : Fin t) ↦ g (Y i ω)) (Measure.pi fun _ ↦ μ.map (g ∘ Y 0)) μ :=
    ((hindep.comp (fun _ ↦ g) fun _ ↦ measurable_of_countable g).precomp
      Fin.val_injective).hasLaw_pi fun i ↦
        ⟨((hident i).comp (measurable_of_countable g)).aemeasurable_fst,
          ((hident i).comp (measurable_of_countable g)).map_eq⟩
  have hY' : ∀ᵐ ω ∂μ, ∀ i, (g (Y i ω) : ℤ) = Y i ω + 1 := by
    refine ae_all_iff.2 fun i ↦ ?_
    filter_upwards [(hident i).symm.ae_snd (p := fun y ↦ -1 ≤ y) MeasurableSet.of_discrete hY]
      with ω hω
    exact Int.toNat_of_nonneg (by omega)
  have hsum : ∀ᵐ ω ∂μ, ∀ s ≤ t,
      ((∑ i : Fin t with i.val < s, g (Y i ω) : ℕ) : ℤ) = ∑ i ∈ range s, Y i ω + s := by
    filter_upwards [hY'] with ω hω s hst
    have hrange : ∑ i : Fin t with i.val < s, g (Y i ω) = ∑ i ∈ range s, g (Y i ω) := by
      rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if i < s then g (Y i ω) else 0),
        ← Finset.sum_filter]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hrange]
    push_cast
    simp [hω, Finset.sum_add_distrib]
  have hA : μ {ω | (∀ s < t, 0 < k + ∑ i ∈ range s, Y i ω) ∧ k + ∑ i ∈ range t, Y i ω = 0} =
      μ {ω | (fun i : Fin t ↦ g (Y i ω)) ∈ {x : Fin t → ℕ |
        (∀ s < t, s < k + ∑ i : Fin t with i.val < s, x i) ∧ k + ∑ i, x i = t}} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hsum] with ω hω
    refine and_congr ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩ ?_
    · have := h s hs; have := hω s hs.le; omega
    · have := h s hs; have := hω s hs.le; omega
    · have := hω t le_rfl
      simp only [Finset.filter_true_of_mem fun (i : Fin t) _ ↦ i.isLt] at this
      omega
  have hB : μ {ω | k + ∑ i ∈ range t, Y i ω = 0} =
      μ {ω | (fun i : Fin t ↦ g (Y i ω)) ∈ {x : Fin t → ℕ | k + ∑ i, x i = t}} := by
    refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
    filter_upwards [hsum] with ω hω
    have := hω t le_rfl
    simp only [Finset.filter_true_of_mem fun (i : Fin t) _ ↦ i.isLt] at this
    omega
  rw [hA, hB, hξ.measure_eq MeasurableSet.of_discrete,
    hξ.measure_eq MeasurableSet.of_discrete]
  exact natCast_mul_measure_pi_firstHit_eq t k

end TauCeti.Probability
