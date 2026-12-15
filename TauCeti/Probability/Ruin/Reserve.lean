/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Ruin.Basic
public import TauCeti.Probability.Renewal.Basic

/-!
# Ruin of the reserve happens at claim instants

An insurance company starts with capital `u`, earns premiums at the constant rate `c` and pays
the claims `Z 0, Z 1, …`, the claim `Z i` arriving after the waiting time `T i`. With
`N t = renewalCount T t` the number of claims in `[0, t]`, its reserve at time `t ≥ 0` is

```text
u + c t - (Z 0 + ⋯ + Z (N t - 1)).
```

The count `N t` takes values in `ℝ≥0∞`, so the reserve is read only at times where the count
is a natural number `n`; the reserve becomes strictly negative at some time when there are
`t : ℝ≥0` and `n : ℕ` with `renewalCount T t = n` and `u + c t - (Z 0 + ⋯ + Z (n - 1)) < 0`.

Between two claims the reserve moves only through the premiums, so ruin can be detected at the
claim instants: it occurs exactly when the walk with increments `Z i - c T i` strictly exceeds
`u` at some time, i.e. on the event whose probability is `ruinProb`. This reduces ruin of the
continuous-time reserve to ruin of the embedded random walk, for every real premium rate `c`.

Two hypotheses are needed. The claims must be nonnegative: otherwise claims arriving at the
same instant can cancel in the reserve while the walk, which sees them one at a time, exceeds
`u` in between. Infinitely many waiting times must be positive: if `T i = 0` for every `i ≥ 1`,
then from time `T 0` on every count is infinite and the reserve is never read, while the walk
may already exceed `u` at time `1`. For independent, identically distributed waiting times that
are not almost surely zero this holds almost surely, by Tau Ceti's nonexplosion theorem
`TauCeti.Probability.ae_tendsto_arrival_atTop`. It allows explosion: the arrival times may stay
bounded.

## Main results

* `TauCeti.Probability.exists_reserve_neg_iff_exists_lt_sum` — on a single path with infinitely
  many positive waiting times and nonnegative claims, the reserve becomes negative exactly when
  the walk exceeds `u`.
* `TauCeti.Probability.measure_exists_reserve_neg_eq_ruinProb_of_ae_frequently_pos` — the
  probability that the reserve ever becomes negative is the ruin probability of the walk, when
  almost surely infinitely many waiting times are positive and the claims are almost surely
  nonnegative.
* `TauCeti.Probability.measure_exists_reserve_neg_eq_ruinProb` — the same for independent,
  identically distributed waiting times that are not almost surely zero.

Neither the event of the reserve, a union over uncountably many times, nor the claims are
assumed measurable.

## References

* P. Kevei, *Financial mathematics and risk theory*, lecture notes, University of Szeged,
  version of 19 November 2026, §11.1, p. 72: ruin occurs at a claim and reduces to the embedded
  walk.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {T : ℕ → Ω → ℝ≥0} {Z : ℕ → Ω → ℝ} {c u : ℝ} {ω : Ω}

/-- The walk with increments `Z i - c T i` at time `n` is the total of the first `n` claims minus
the premium earned up to the `n`-th arrival. -/
private lemma sum_sub_mul_eq (n : ℕ) :
    ∑ i ∈ Finset.range n, (Z i ω - c * T i ω) =
      ∑ i ∈ Finset.range n, Z i ω - c * arrival T n ω := by
  simp [arrival_def, Finset.sum_sub_distrib, Finset.mul_sum]

/-- **Ruin happens at claim instants, pathwise.** On a path on which infinitely many waiting
times are positive and every claim is nonnegative, the reserve
`u + c t - (Z 0 + ⋯ + Z (N t - 1))` is strictly negative at some time `t ≥ 0` exactly when the
walk with increments `Z i - c T i` strictly exceeds `u` at some time. The premium rate `c` and
the capital `u` are arbitrary reals. -/
theorem exists_reserve_neg_iff_exists_lt_sum (hT : ∃ᶠ i in atTop, 0 < T i ω)
    (hZ : ∀ i, 0 ≤ Z i ω) :
    (∃ t : ℝ≥0, ∃ n : ℕ, renewalCount T t ω = n ∧
      u + c * t - ∑ i ∈ Finset.range n, Z i ω < 0) ↔
      ∃ n, u < ∑ i ∈ Finset.range n, (Z i ω - c * T i ω) := by
  simp only [sum_sub_mul_eq]
  constructor
  · rintro ⟨t, n, hn, hneg⟩
    obtain ⟨h₁, h₂⟩ := renewalCount_eq_natCast_iff.1 hn
    rcases le_or_gt 0 c with hc | hc
    · -- For `c ≥ 0` the reserve on `[arrival T n, arrival T (n + 1))` is smallest at the claim.
      have : c * arrival T n ω ≤ c * t := mul_le_mul_of_nonneg_left (by exact_mod_cast h₁) hc
      exact ⟨n, by linarith⟩
    · -- For `c < 0` it is larger than the reserve right after the next claim, which is
      -- `u` minus the walk at time `n + 1`, since the claim `Z n` is nonnegative.
      have : c * arrival T (n + 1) ω < c * t :=
        mul_lt_mul_of_neg_left (by exact_mod_cast h₂) hc
      have := hZ n
      exact ⟨n + 1, by rw [Finset.sum_range_succ]; linarith⟩
  · rintro ⟨n, hn⟩
    -- At the `n`-th arrival at least `n` claims have arrived, finitely many since a later
    -- waiting time is positive, and further claims only lower the reserve.
    obtain ⟨i, hni, hi⟩ := frequently_atTop.1 hT n
    have hfin : renewalCount T (arrival T n ω) ω ≠ ⊤ := by
      refine (renewalCount_lt_top_iff.2 ⟨i + 1, ?_⟩).ne
      rw [arrival_succ]
      exact (monotone_arrival T ω hni).trans_lt (lt_add_of_pos_right _ hi)
    obtain ⟨m, hm⟩ := exists_renewalCount_eq_natCast hfin
    have hnm : n ≤ m := by
      simpa [hm] using natCast_le_renewalCount_iff.2 (le_refl (arrival T n ω))
    have : ∑ i ∈ Finset.range n, Z i ω ≤ ∑ i ∈ Finset.range m, Z i ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnm) fun i _ _ ↦ hZ i
    exact ⟨arrival T n ω, m, hm, by linarith⟩

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- If almost surely infinitely many waiting times are positive and the claims are almost surely
nonnegative, the probability that the reserve `u + c t - (Z 0 + ⋯ + Z (N t - 1))` is strictly
negative at some time `t ≥ 0` is the ruin probability of the walk with increments
`Z i - c T i`. No measurability is assumed. -/
theorem measure_exists_reserve_neg_eq_ruinProb_of_ae_frequently_pos
    (hT : ∀ᵐ ω ∂P, ∃ᶠ i in atTop, 0 < T i ω) (hZ : ∀ i, 0 ≤ᵐ[P] Z i) :
    P {ω | ∃ t : ℝ≥0, ∃ n : ℕ, renewalCount T t ω = n ∧
        u + c * t - ∑ i ∈ Finset.range n, Z i ω < 0} =
      ruinProb P (fun i ω ↦ Z i ω - c * T i ω) u := by
  rw [ruinProb_def]
  refine measure_congr (Eventually.set_eq ?_)
  filter_upwards [hT, ae_all_iff.2 hZ] with ω hTω hZω
  exact exists_reserve_neg_iff_exists_lt_sum hTω hZω

/-- **Ruin happens at claim instants.** Let the waiting times `T i` be independent, identically
distributed and not almost surely zero, and the claims `Z i` almost surely nonnegative. Then the
probability that the reserve `u + c t - (Z 0 + ⋯ + Z (N t - 1))`, with `N t = renewalCount T t`,
is strictly negative at some time `t ≥ 0` is the ruin probability of the walk with increments
`Z i - c T i`, for every real premium rate `c` and capital `u`. -/
theorem measure_exists_reserve_neg_eq_ruinProb (hindep : iIndepFun T P)
    (hid : ∀ i, IdentDistrib (T i) (T 0) P P) (hzero : P {ω | T 0 ω = 0} < 1)
    (hZ : ∀ i, 0 ≤ᵐ[P] Z i) :
    P {ω | ∃ t : ℝ≥0, ∃ n : ℕ, renewalCount T t ω = n ∧
        u + c * t - ∑ i ∈ Finset.range n, Z i ω < 0} =
      ruinProb P (fun i ω ↦ Z i ω - c * T i ω) u :=
  measure_exists_reserve_neg_eq_ruinProb_of_ae_frequently_pos
    ((ae_tendsto_arrival_atTop hindep hid hzero).mono fun _ ↦
      frequently_pos_of_tendsto_arrival_atTop) hZ

end TauCeti.Probability
