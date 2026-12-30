/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.CycleSum
import TauCeti.Probability.MarkovChain.Excursion
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Truncation
import TauCeti.Probability.Process.Occupation

/-!
# The ratio limit theorem for recurrent Markov chains

Let `κ` be an irreducible Markov kernel on a countable state space, recurrent at a state `x`, and
let `μ` be a `κ`-invariant measure, finite or not. The **ratio limit theorem** says that for
`μ`-integrable real functions `f` and `g` with `∫ g ∂μ ≠ 0`, from every initial law, almost surely

```text
(∑_{k < n} f (X_k)) / (∑_{k < n} g (X_k))  →  (∫ f ∂μ) / (∫ g ∂μ).
```

Since the invariant measure may be infinite, this covers null recurrent chains, such as the simple
random walk on `ℤ` with counting measure. The numerator `f` may also take values in a Banach space,
in the form `(∑_{k < n} g (X_k))⁻¹ • ∑_{k < n} f (X_k) → (∫ g ∂μ)⁻¹ • ∫ f ∂μ`. For an invariant
probability `π` and `g = 1` it is the **strong law of large numbers**
`n⁻¹ • ∑_{k < n} f (X_k) → ∫ f ∂π` for every `π`-integrable `f`, from every initial law and without
aperiodicity. For observables with values in `[0, ∞]` no integrability is needed:
`n⁻¹ * ∑_{k < n} f (X_k) → ∫⁻ f ∂π` in `ℝ≥0∞`, the averages tending to `∞` when `f` has infinite
mean. This follows from the integrable case applied to the truncations `min f M`, whose means
increase to `∫⁻ f ∂π` by monotone convergence.

The proof is regenerative. Cut the path at its visits to `x`. The sum of `h (X_k)` over `k < n` is
the sum before the first visit, plus the sums over the completed return cycles
(`TauCeti.sum_range_visitTime_eq_add_sum_excursion`), up to a part of the last cycle whose size is
at most the cycle sum of `‖h‖`. From every initial law, once the chain enters `x` the averages of
its cycle sums converge to `∫ h ∂λ_x`, where `λ_x = κ.cycleOccupation x` is the cycle occupation
measure, by the strong law
(`ProbabilityTheory.Kernel.IsRecurrent.ae_tendsto_inv_smul_sum_excursion`), and the last cycle is
negligible. Dividing by the number `N_n` of visits to `x` before `n` gives
`N_n⁻¹ ∑_{k < n} h (X_k) → ∫ h ∂λ_x`. Finally `μ = μ {x} • λ_x` with
`0 < μ {x} < ∞` when `∫ g ∂μ ≠ 0`, and the ratio of the limits for `f` and `g` is
`∫ f ∂μ / ∫ g ∂μ`.

## Main statements

* `TauCeti.tendsto_inv_visitCount_smul_sum_range`: the deterministic step, for a single sequence
  whose cycle averages converge.
* `ProbabilityTheory.Kernel.IsRecurrent.ae_tendsto_inv_visitCount_smul_sum_range`: at a recurrent
  state `x`, from every initial law, the sums of `h` along the path divided by the number of visits
  to `x` converge almost surely to `∫ h ∂λ_x` on the event that the chain enters `x`.
* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_inv_sum_smul_sum`: the ratio limit theorem for
  `f` with values in a Banach space, `(∑_{k < n} g (X_k))⁻¹ • ∑_{k < n} f (X_k)` converging to
  `(∫ g ∂μ)⁻¹ • ∫ f ∂μ`.
* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_sum_div_sum`: the **ratio limit theorem**.
* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_visitCount_div_visitCount`: its case of occupation
  counts, `N_n(y) / N_n(z) → μ {y} / μ {z}`.
* `ProbabilityTheory.Kernel.Invariant.ae_frequently_lt_abs_sum_div_sum`: the hypothesis
  `∫ g ∂μ ≠ 0` is needed. If `∫ g ∂μ = 0` with `g ≠ 0` and `∫ f ∂μ ≠ 0`, the ratios are almost
  surely unbounded.
* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_inv_smul_sum_range_markovChainLaw`: the **strong
  law of large numbers** for an irreducible chain with an invariant probability, for observables
  with values in a Banach space.
* `ProbabilityTheory.Kernel.Invariant.ae_tendsto_inv_mul_sum_range_markovChainLaw`: the strong
  law for observables with values in `[0, ∞]`, including those of infinite mean.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Cambridge University Press, 2019,
  Theorems 5.5.7 and 5.5.9, Exercises 5.6.5 and 5.6.7.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Theorem 1.10.2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti TauCeti.Probability

open scoped ENNReal Topology

namespace TauCeti

variable {α E : Type*} [SeminormedAddCommGroup E] {x : ℕ → α} {a : α}

/-- **The last return cycle before `n`.** If the `m`-th visit of `x` to `a` is the last one before
`n` and the next visit exists, the sum of `f (x k)` over `k < n` differs from the sum before the
first visit plus the sums over the first `m + 1` return cycles by at most the sum of `‖f‖` over the
`m`-th cycle, the one containing the time `n - 1`. -/
theorem norm_sum_range_sub_add_sum_excursion_le {n m : ℕ} (hn : visitCount x a n = m + 1)
    (h : ∃ t, x t = a ∧ visitCount x a t = m + 1) (f : α → E) :
    ‖∑ k ∈ range n, f (x k) - (∑ k ∈ range (visitTime x a 0), f (x k) +
        ∑ j ∈ range (m + 1), (f a + ((excursion x a j).map f).sum))‖ ≤
      ‖f a‖ + ((excursion x a m).map fun y => ‖f y‖).sum := by
  obtain ⟨t, ht, htc⟩ := h
  have hτt : visitTime x a (m + 1) = t := htc ▸ visitTime_visitCount ht
  have hτn : visitTime x a m < n := visitTime_lt_of_lt_visitCount (by omega)
  -- The `(m + 1)`-st visit happens at or after `n`, since only `m + 1` visits precede `n`.
  have hnτ : n ≤ visitTime x a (m + 1) := by
    rw [hτt]
    by_contra! htn
    have hle := visitCount_monotone x a (Nat.succ_le_of_lt htn)
    rw [visitCount_succ_of_eq ht, htc, hn] at hle
    omega
  rw [← sum_range_visitTime_eq_add_sum_excursion ⟨t, ht, htc⟩ f,
    ← sum_range_add_sum_Ico _ hnτ, sub_add_cancel_left, norm_neg]
  calc ‖∑ k ∈ Ico n (visitTime x a (m + 1)), f (x k)‖
      ≤ ∑ k ∈ Ico n (visitTime x a (m + 1)), ‖f (x k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Ico (visitTime x a m) (visitTime x a (m + 1)), ‖f (x k)‖ :=
        sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left hτn.le) fun _ _ _ => norm_nonneg _
    _ = _ := sum_Ico_visitTime_eq_add_sum_excursion ⟨t, ht, htc⟩ fun y => ‖f y‖

variable [NormedSpace ℝ E]

/-- **Averages along a sequence, per visit.** Let `x` visit `a` infinitely often. If the averages
of the sums of `f` over the successive return cycles of `x` to `a` converge to `m`, and those of
`‖f‖` converge, then the sums of `f (x k)` over `k < n`, divided by the number of visits to `a`
before `n`, converge to `m`. -/
theorem tendsto_inv_visitCount_smul_sum_range (h : {n | x n = a}.Infinite) {f : α → E} {m : E}
    {c : ℝ}
    (hf : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ j ∈ range N, (f a + ((excursion x a j).map f).sum))
      atTop (𝓝 m))
    (hnorm : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ •
      ∑ j ∈ range N, (‖f a‖ + ((excursion x a j).map fun y => ‖f y‖).sum)) atTop (𝓝 c)) :
    Tendsto (fun n => (visitCount x a n : ℝ)⁻¹ • ∑ k ∈ range n, f (x k)) atTop (𝓝 m) := by
  set D : ℕ → ℝ := fun j => ‖f a‖ + ((excursion x a j).map fun y => ‖f y‖).sum
  set S₀ := ∑ k ∈ range (visitTime x a 0), f (x k)
  set r : ℕ → E := fun n => ∑ k ∈ range n, f (x k) - (S₀ +
    ∑ j ∈ range (visitCount x a n), (f a + ((excursion x a j).map f).sum))
  have hN := tendsto_visitCount_atTop h
  have hinv : Tendsto (fun n => (visitCount x a n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  -- The last, possibly incomplete, cycle is negligible: `M⁻¹ * D (M - 1) → 0`.
  have hlast : Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * D (M - 1)) atTop (𝓝 0) :=
    tendsto_inv_smul_sub_one (tendsto_inv_smul_of_cesaro hnorm)
  have hr : Tendsto (fun n => (visitCount x a n : ℝ)⁻¹ • r n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hlast.comp hN)
    filter_upwards [hN.eventually_ge_atTop 1] with n hn
    obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le' hn
    have hle := norm_sum_range_sub_add_sum_excursion_le hM (exists_visitCount_of_infinite h _) f
    rw [← hM] at hle
    rw [norm_smul, norm_inv, Real.norm_natCast, Function.comp_apply, hM, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hlim := ((hinv.smul_const S₀).add (hf.comp hN)).add hr
  rw [zero_smul, zero_add, add_zero] at hlim
  refine hlim.congr fun n => ?_
  simp only [Function.comp_apply, r, ← smul_add, add_sub_cancel]

end TauCeti

namespace ProbabilityTheory.Kernel

variable {α E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] {κ : Kernel α α}
  [IsMarkovKernel κ] {x : α} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Averages along the path, per visit to a recurrent state.** Let `x` be a recurrent state of a
chain on a countable state space, and let `h`, with values in a Banach space, be integrable for the
cycle occupation measure `λ_x` of `x`. From every initial measure, almost surely on the event that
the chain enters `x`, the sum of `h (X_k)` over `k < n` divided by the number of visits to `x`
before `n` converges to `∫ h ∂λ_x`. -/
theorem IsRecurrent.ae_tendsto_inv_visitCount_smul_sum_range [Countable α] (hx : κ.IsRecurrent x)
    {h : α → E} (hh : Integrable h (κ.cycleOccupation x)) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ, Function.hittingAfter w {x} 0 ≠ ⊤ →
      Tendsto (fun n => (visitCount w x n : ℝ)⁻¹ • ∑ k ∈ range n, h (w k)) atTop
        (𝓝 (∫ y, h y ∂κ.cycleOccupation x)) := by
  filter_upwards [Measure.ae_infinite_setOf_eq_of_hittingAfter_ne_top ν κ (isRecurrent_iff.mp hx),
    hx.ae_tendsto_inv_smul_sum_excursion hh ν,
    hx.ae_tendsto_inv_smul_sum_excursion hh.norm ν] with w hinf hf hnorm hH
  exact tendsto_inv_visitCount_smul_sum_range (hinf hH) (hf hH) (hnorm hH)

variable [IsIrreducible Measure.count κ] {μ : Measure α}

/-- **The ratio limit theorem, vector form.** Let `κ` be an irreducible chain, recurrent at a
state `x`, and let `μ` be an invariant measure, finite or not. For `μ`-integrable `f` with values in
a Banach space, real `g` with `∫ g ∂μ ≠ 0` and every initial measure, almost surely
`(∑_{k < n} g (X_k))⁻¹ • ∑_{k < n} f (X_k) → (∫ g ∂μ)⁻¹ • ∫ f ∂μ`. -/
theorem Invariant.ae_tendsto_inv_sum_smul_sum (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x)
    {f : α → E} {g : α → ℝ} (hf : Integrable f μ) (hg0 : ∫ y, g y ∂μ ≠ 0) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Tendsto (fun n => (∑ k ∈ range n, g (w k))⁻¹ • ∑ k ∈ range n, f (w k)) atTop
        (𝓝 ((∫ y, g y ∂μ)⁻¹ • ∫ y, f y ∂μ)) := by
  have := countable_of_isIrreducible_count (κ := κ)
  have hg := Integrable.of_integral_ne_zero hg0
  have hμ0 := hμ.apply_singleton_ne_zero_of_integral_ne_zero hg0 x
  have hμt := hμ.apply_singleton_ne_top_of_integral_ne_zero hg hg0 x
  -- Integrals against `μ` are `μ {x}` times integrals against the cycle occupation measure.
  have hintf : ∫ y, f y ∂μ = μ.real {x} • ∫ y, f y ∂κ.cycleOccupation x := by
    rw [hμ.integral_eq_measureReal_smul_integral_cycleSum hx hf,
      hx.integral_cycleSum (hμ.integrable_cycleOccupation hμ0 hf)]
  have hintg : ∫ y, g y ∂μ = μ.real {x} • ∫ y, g y ∂κ.cycleOccupation x := by
    rw [hμ.integral_eq_measureReal_smul_integral_cycleSum hx hg,
      hx.integral_cycleSum (hμ.integrable_cycleOccupation hμ0 hg)]
  have hc : μ.real {x} ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hμ0, hμt⟩
  have hb : ∫ y, g y ∂κ.cycleOccupation x ≠ 0 := fun h0 => hg0 (by rw [hintg, h0, smul_zero])
  filter_upwards [hx.ae_tendsto_inv_visitCount_smul_sum_range
      (hμ.integrable_cycleOccupation hμ0 hf) ν,
    hx.ae_tendsto_inv_visitCount_smul_sum_range (hμ.integrable_cycleOccupation hμ0 hg) ν,
    hx.ae_hittingAfter_ne_top_of_isIrreducible ν x] with w hwf hwg hH
  -- The factor `μ {x}` cancels from the limit.
  have hcancel : (μ.real {x} • ∫ y, g y ∂κ.cycleOccupation x)⁻¹ * μ.real {x} =
      (∫ y, g y ∂κ.cycleOccupation x)⁻¹ := by
    rw [smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rw [hintf, hintg, smul_smul, hcancel]
  refine (((hwg hH).inv₀ hb).smul (hwf hH)).congr' ?_
  -- Once the chain has entered `x`, the number of visits to `x` is positive and cancels.
  obtain ⟨n₀, hn₀⟩ := WithTop.ne_top_iff_exists.mp hH
  have hw₀ : w n₀ = x := by
    have hmem := Function.hittingAfter_mem_of_ne_top hH
    rwa [← hn₀, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe,
      Set.mem_singleton_iff] at hmem
  filter_upwards [eventually_gt_atTop n₀] with n hn
  have hpos : (visitCount w x n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (visitCount_pos_iff.2 ⟨n₀, hn, hw₀⟩).ne'
  rw [smul_smul, smul_eq_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel₀ hpos, mul_one]

/-- **The ratio limit theorem.** Let `κ` be an irreducible chain, recurrent at a state `x`, and let
`μ` be an invariant measure, finite or not. For `μ`-integrable real `f` and real `g` with
`∫ g ∂μ ≠ 0` and every initial measure, almost surely
`(∑_{k < n} f (X_k)) / (∑_{k < n} g (X_k)) → (∫ f ∂μ) / (∫ g ∂μ)`. -/
theorem Invariant.ae_tendsto_sum_div_sum (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x)
    {f g : α → ℝ} (hf : Integrable f μ) (hg0 : ∫ y, g y ∂μ ≠ 0) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Tendsto (fun n => (∑ k ∈ range n, f (w k)) / ∑ k ∈ range n, g (w k)) atTop
        (𝓝 ((∫ y, f y ∂μ) / ∫ y, g y ∂μ)) := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using hμ.ae_tendsto_inv_sum_smul_sum hx hf hg0 ν

/-- **Ratios of occupation counts.** Let `κ` be an irreducible chain, recurrent at a state `x`, and
let `μ` be an invariant measure, finite or not, with `μ {x}` positive and finite. From every initial
measure, almost surely, for all states `y` and `z`, the number of visits to `y` before `n` divided
by the number of visits to `z` before `n` tends to `μ {y} / μ {z}`. -/
theorem Invariant.ae_tendsto_visitCount_div_visitCount (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x)
    (hμx : μ.real {x} ≠ 0) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ y z,
      Tendsto (fun n => (visitCount w y n : ℝ) / visitCount w z n) atTop
        (𝓝 (μ.real {y} / μ.real {z})) := by
  have := countable_of_isIrreducible_count (κ := κ)
  have hint (y : α) : ∫ u, ({y} : Set α).indicator (1 : α → ℝ) u ∂μ = μ.real {y} :=
    integral_indicator_one (measurableSet_singleton y)
  rw [← hint] at hμx
  have hne0 := hμ.apply_singleton_ne_zero_of_integral_ne_zero hμx
  have hnet := hμ.apply_singleton_ne_top_of_integral_ne_zero (.of_integral_ne_zero hμx) hμx
  refine ae_all_iff.2 fun y => ae_all_iff.2 fun z => ?_
  have h := hμ.ae_tendsto_sum_div_sum hx (f := ({y} : Set α).indicator 1)
    (g := ({z} : Set α).indicator 1)
    ((integrable_indicator_iff (measurableSet_singleton y)).2
      (integrableOn_const (hnet y)))
    (by rw [hint]; exact ENNReal.toReal_ne_zero.2 ⟨hne0 z, hnet z⟩) ν
  simpa only [hint, ← cast_visitCount_eq_sum_indicator] using h

/-- **The ratio limit theorem fails when the denominator has integral zero.** Let `κ` be an
irreducible chain, recurrent at a state `x`, and let `μ` be an invariant measure, finite or not. If
`∫ f ∂μ ≠ 0`, while `g` is `μ`-integrable with `∫ g ∂μ = 0` but is not the zero function, then from
every initial measure, almost surely the ratios `(∑_{k < n} f (X_k)) / (∑_{k < n} g (X_k))` are
unbounded: they exceed every constant in absolute value at infinitely many times `n`. In particular
they have no real limit. -/
theorem Invariant.ae_frequently_lt_abs_sum_div_sum (hμ : κ.Invariant μ) (hx : κ.IsRecurrent x)
    {f g : α → ℝ} (hf : ∫ y, f y ∂μ ≠ 0) (hgi : Integrable g μ) (hg : ∫ y, g y ∂μ = 0)
    (hg0 : g ≠ 0) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ, ∀ C : ℝ,
      ∃ᶠ n in atTop, C < |(∑ k ∈ range n, f (w k)) / ∑ k ∈ range n, g (w k)| := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hg0
  filter_upwards [hμ.ae_tendsto_sum_div_sum hx hgi hf ν,
    hμ.ae_tendsto_sum_div_sum hx (Integrable.of_integral_ne_zero hf) hf ν,
    hx.ae_forall_infinite_setOf_eq ν] with w hgf hff hinf C
  rw [hg, zero_div] at hgf
  rw [div_self hf] at hff
  -- A visit to `y` changes the denominator, so the denominator is nonzero infinitely often.
  have hfreq : ∃ᶠ n in atTop, ∑ k ∈ range n, g (w k) ≠ 0 := by
    refine frequently_atTop.2 fun N => ?_
    obtain ⟨n, hn, hNn⟩ := (hinf y).exists_gt N
    by_cases h0 : ∑ k ∈ range n, g (w k) = 0
    · refine ⟨n + 1, by omega, ?_⟩
      rw [sum_range_succ, h0, zero_add, hn]
      exact hy
    · exact ⟨n, hNn.le, h0⟩
  -- At those times the ratio is the inverse of a small nonzero number.
  refine (hfreq.and_eventually ((hff.eventually_ne one_ne_zero).and
    (hgf.abs.eventually_lt_const (u := (|C| + 1)⁻¹) (by rw [abs_zero]; positivity)))).mono ?_
  rintro n ⟨hG, hF, hlt⟩
  have hF0 : ∑ k ∈ range n, f (w k) ≠ 0 := fun h => hF (by simp [h])
  have hpos : 0 < |(∑ k ∈ range n, g (w k)) / ∑ k ∈ range n, f (w k)| :=
    abs_pos.2 (div_ne_zero hG hF0)
  rw [← inv_div, abs_inv]
  calc C < |C| + 1 := (le_abs_self C).trans_lt (lt_add_one _)
    _ < _ := (lt_inv_comm₀ hpos (by positivity)).1 hlt

/-- **The strong law of large numbers for an irreducible Markov chain.** If `π` is an invariant
probability of an irreducible chain, then for every `π`-integrable `f` with values in a Banach
space and every initial measure, almost surely `n⁻¹ • ∑_{k < n} f (X_k) → ∫ f ∂π`. The chain need
not be aperiodic, nor start from `π`, and the state space need not be finite. -/
theorem Invariant.ae_tendsto_inv_smul_sum_range_markovChainLaw {π : Measure α}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) {f : α → E} (hf : Integrable f π)
    (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ k ∈ range n, f (w k)) atTop (𝓝 (∫ y, f y ∂π)) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
  simpa using hπ.ae_tendsto_inv_sum_smul_sum (hπ.isPositiveRecurrent x).isRecurrent hf
    (g := fun _ => 1) (by simp) ν

/-- The strong law for a `[0, ∞]`-valued observable of finite mean: such an observable is finite
at every state, and the real strong law applies to its real part. -/
private theorem Invariant.ae_tendsto_inv_mul_sum_range_of_lintegral_ne_top {π : Measure α}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) {f : α → ℝ≥0∞} (hf : ∫⁻ y, f y ∂π ≠ ∞)
    (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ k ∈ range n, f (w k)) atTop
        (𝓝 (∫⁻ y, f y ∂π)) := by
  have := countable_of_isIrreducible_count (κ := κ)
  have hfm : Measurable f := measurable_of_countable f
  -- Every state has positive mass, so `f` is finite everywhere.
  have hfin (y : α) : f y ≠ ∞ :=
    (ae_iff_of_countable.1 (ae_lt_top hfm hf) y (hπ.apply_singleton_pos y).ne').ne
  filter_upwards [hπ.ae_tendsto_inv_smul_sum_range_markovChainLaw
    (integrable_toReal_of_lintegral_ne_top hfm.aemeasurable hf) ν] with w hw
  have hlim := ENNReal.tendsto_ofReal hw
  rw [integral_toReal hfm.aemeasurable (ae_lt_top hfm hf), ENNReal.ofReal_toReal hf] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [smul_eq_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast hn), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
  simp only [ENNReal.ofReal_toReal (hfin _)]

/-- **The strong law of large numbers for `[0, ∞]`-valued observables.** If `π` is an invariant
probability of an irreducible chain, then for every `f : α → ℝ≥0∞` and every initial measure,
almost surely `n⁻¹ * ∑_{k < n} f (X_k) → ∫⁻ f ∂π` in `ℝ≥0∞`. No integrability is assumed: when
`∫⁻ f ∂π = ∞` the averages tend to `∞`. -/
theorem Invariant.ae_tendsto_inv_mul_sum_range_markovChainLaw {π : Measure α}
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) (f : α → ℝ≥0∞) (ν : Measure α) :
    ∀ᵐ w ∂markovChainLaw ν κ,
      Tendsto (fun n : ℕ => (n : ℝ≥0∞)⁻¹ * ∑ k ∈ range n, f (w k)) atTop
        (𝓝 (∫⁻ y, f y ∂π)) := by
  by_cases hf : ∫⁻ y, f y ∂π = ∞
  swap
  · exact hπ.ae_tendsto_inv_mul_sum_range_of_lintegral_ne_top hf ν
  -- Infinite mean: the truncations `min f M` have finite means increasing to `∞`.
  have htrunc (M : ℕ) : ∫⁻ y, min (f y) M ∂π ≠ ∞ :=
    ((lintegral_mono fun y => min_le_right (f y) M).trans_lt (by simp)).ne
  have hT := (tendsto_lintegral_min_atTop (f := f) (μ := π)).comp tendsto_natCast_atTop_atTop
  rw [hf] at hT ⊢
  filter_upwards [ae_all_iff.2 fun M : ℕ =>
    hπ.ae_tendsto_inv_mul_sum_range_of_lintegral_ne_top (htrunc M) ν] with w hw
  refine ENNReal.tendsto_nhds_top fun b => ?_
  obtain ⟨M, hM⟩ := (hT.eventually (lt_mem_nhds (ENNReal.natCast_lt_top b))).exists
  filter_upwards [(hw M).eventually (lt_mem_nhds hM)] with n hn
  refine hn.trans_le ?_
  gcongr with k
  exact min_le_left _ _

end ProbabilityTheory.Kernel
