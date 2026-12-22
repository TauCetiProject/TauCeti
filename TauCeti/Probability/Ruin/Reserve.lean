/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.Basic
public import TauCeti.Probability.Ruin.Basic

/-!
# Ruin of the reserve happens at claim instants

An insurance company starts with capital `u`, earns premiums at rate `c` and pays the claims
`Z 0, Z 1, …`, the `i`-th of them at the arrival time `arrival T (i + 1)` of the renewal process
with waiting times `T 0, T 1, …`. With `N t = renewalCount T t` the number of claims in `[0, t]`,
its reserve at time `t ≥ 0` is

```text
u + c t − (Z 0 + ⋯ + Z (N t − 1)).
```

Between two claims the reserve moves linearly. For `c ≥ 0` it can therefore first become
negative only at a claim. For `c < 0` it falls between claims, so, when the claims are
nonnegative, a reserve that is negative at some time is also negative at the next claim.
This file shows that, for nonnegative claims, the reserve is strictly negative at some time
exactly when the embedded walk with increments `Z i − c T i` strictly exceeds `u` at some time.
This reduces ruin of the continuous-time reserve to the ruin probability
`TauCeti.Probability.ruinProb` of a random walk.

## Main results

* `TauCeti.Probability.exists_reserve_neg_iff_exists_lt_sum` — the reduction along one path,
  for nonnegative claims and infinitely many positive waiting times.
* `TauCeti.Probability.measure_exists_reserve_neg_eq_ruinProb_of_ae_frequently_pos` — when almost
  surely infinitely many waiting times are positive and the claims are almost surely nonnegative,
  the probability that the reserve is ever strictly negative is the ruin probability of the
  embedded walk.
* `TauCeti.Probability.measure_exists_reserve_neg_eq_ruinProb` — the same for independent,
  identically distributed waiting times that are not almost surely zero.

None of these results needs the claims or the event of a negative reserve, a union over
uncountably many times, to be measurable. Both hypotheses on the claims and on the waiting times
are needed. If `T 0 = 1` and `T i = 0` for every `i ≥ 1`, then from time `1` on every count is
infinite, so the reserve is never read there; with capital `u = 1`, premium rate `c = 0` and
claims `1`, the reserve stays nonnegative while the walk exceeds `u` at time two. If the claims
can be negative, two claims arriving together can cancel in the reserve while the walk, which
adds them one at a time, already exceeds the capital after the first. The process may explode:
infinitely many positive waiting times allow bounded arrival times.

## References

* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, §11.1, p. 72: ruin occurs at a claim, which reduces ruin to the
  embedded walk.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace TauCeti.Probability

variable {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {Z : ℕ → Ω → ℝ} {c u : ℝ} {ω : Ω}

/-- The embedded walk at time `n` is the total of the first `n` claims minus the premium earned
up to the `n`-th arrival. -/
private lemma sum_sub_mul_eq_sub_mul_arrival (n : ℕ) :
    ∑ i ∈ Finset.range n, (Z i ω - c * T i ω) =
      ∑ i ∈ Finset.range n, Z i ω - c * arrival T n ω := by
  simp [arrival_def, Finset.sum_sub_distrib, Finset.mul_sum]

/-- **Ruin happens at claim instants**, along one path. If the claims are nonnegative and
infinitely many waiting times are positive, the reserve `u + c t − (Z 0 + ⋯ + Z (N t − 1))` is
strictly negative at some time `t ≥ 0` exactly when some partial sum of the increments
`Z i − c T i` strictly exceeds `u`. The premium rate `c` may have either sign. -/
theorem exists_reserve_neg_iff_exists_lt_sum (hZ : ∀ i, 0 ≤ Z i ω)
    (hT : ∃ᶠ i in atTop, 0 < T i ω) :
    (∃ t : ℝ≥0, ∃ n : ℕ, renewalCount T t ω = n ∧ u + c * t < ∑ i ∈ Finset.range n, Z i ω) ↔
      ∃ n, u < ∑ i ∈ Finset.range n, (Z i ω - c * T i ω) := by
  simp only [sum_sub_mul_eq_sub_mul_arrival]
  constructor
  · rintro ⟨t, n, hn, ht⟩
    obtain ⟨h₁, h₂⟩ := renewalCount_eq_natCast_iff.1 hn
    rcases le_or_gt 0 c with hc | hc
    · -- For `c ≥ 0` the reserve on `[arrival T n, arrival T (n + 1))` is smallest at its start.
      have : c * arrival T n ω ≤ c * t := mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) hc
      exact ⟨n, by linarith⟩
    · -- For `c < 0` it exceeds its value just before the next claim, where the walk has also
      -- counted the nonnegative claim `Z n`.
      have : c * arrival T (n + 1) ω < c * t :=
        mul_lt_mul_of_neg_left (by exact_mod_cast h₂) hc
      refine ⟨n + 1, ?_⟩
      rw [Finset.sum_range_succ]
      linarith [hZ n]
  · rintro ⟨m, hm⟩
    -- At the `m`-th arrival finitely many claims have arrived, since a later waiting time is
    -- positive, and every claim up to the last one arriving at that instant is paid.
    obtain ⟨i, hmi, hi⟩ := frequently_atTop.1 hT m
    have hfin : renewalCount T (arrival T m ω) ω ≠ ⊤ := by
      refine (renewalCount_lt_top_iff.2 ⟨i + 1, ?_⟩).ne
      rw [arrival_succ]
      exact (monotone_arrival T ω hmi).trans_lt (lt_add_of_pos_right _ hi)
    obtain ⟨n, hn⟩ := exists_renewalCount_eq_natCast hfin
    have hmn : m ≤ n := by
      by_contra! h
      exact (renewalCount_eq_natCast_iff.1 hn).2.not_ge (monotone_arrival T ω h)
    have : ∑ i ∈ Finset.range m, Z i ω ≤ ∑ i ∈ Finset.range n, Z i ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hmn) fun i _ _ ↦ hZ i
    exact ⟨arrival T m ω, n, hn, by linarith⟩

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- If almost surely infinitely many waiting times are positive and the claims are almost surely
nonnegative, the probability that the reserve `u + c t − (Z 0 + ⋯ + Z (N t − 1))` is strictly
negative at some time `t ≥ 0` is the ruin probability from capital `u` of the embedded walk with
increments `Z i − c T i`. -/
theorem measure_exists_reserve_neg_eq_ruinProb_of_ae_frequently_pos
    (hT : ∀ᵐ ω ∂P, ∃ᶠ i in atTop, 0 < T i ω) (hZ : ∀ n, 0 ≤ᵐ[P] Z n) :
    P {ω | ∃ t : ℝ≥0, ∃ n : ℕ, renewalCount T t ω = n ∧
        u + c * t < ∑ i ∈ Finset.range n, Z i ω} =
      ruinProb P (fun i ω ↦ Z i ω - c * T i ω) u := by
  rw [ruinProb_def]
  refine measure_congr (Eventually.set_eq ?_)
  filter_upwards [hT, ae_all_iff.2 hZ] with ω hTω hZω
  exact exists_reserve_neg_iff_exists_lt_sum hZω hTω

/-- **Ruin happens at claim instants.** Let the waiting times `T i` be independent, identically
distributed and not almost surely zero, and let the claims `Z i` be almost surely nonnegative.
Then the probability that the reserve `u + c t − (Z 0 + ⋯ + Z (N t − 1))`, with `N t` the number
of claims in `[0, t]`, is strictly negative at some time `t ≥ 0` is the ruin probability from
capital `u` of the embedded walk with increments `Z i − c T i`. -/
theorem measure_exists_reserve_neg_eq_ruinProb (hindep : iIndepFun T P)
    (hid : ∀ n, IdentDistrib (T n) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hZ : ∀ n, 0 ≤ᵐ[P] Z n) :
    P {ω | ∃ t : ℝ≥0, ∃ n : ℕ, renewalCount T t ω = n ∧
        u + c * t < ∑ i ∈ Finset.range n, Z i ω} =
      ruinProb P (fun i ω ↦ Z i ω - c * T i ω) u :=
  measure_exists_reserve_neg_eq_ruinProb_of_ae_frequently_pos
    ((ae_tendsto_arrival_atTop hindep hid hzero).mono fun _ ↦
      frequently_pos_of_tendsto_arrival_atTop) hZ

end TauCeti.Probability
