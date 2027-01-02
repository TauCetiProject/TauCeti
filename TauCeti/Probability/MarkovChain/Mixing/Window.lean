/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Mixing

/-!
# The cutoff window of a family of Markov chains

A sequence of Markov chains, indexed by `i`, has a *cutoff* at the times `a i` with a window of
order `w i` if `a i → ∞`, the window is negligible compared with these times, that is `w = o(a)`,
and the distance to stationarity is close to `1` well before `a i` and close to `0` well after
`a i`, where "well" means a large multiple of `w i`. The last condition is usually proved by an
upper bound `u c` for the distance after the time `a i + c * w i` and a lower bound `l c` for the
distance before the time `a i - c * w i`, both uniform in `i`, with `u c → 0` and `l c → 1` as
`c → ∞`.

This file translates such bounds into a statement about mixing times: for every `0 < ε < 1` there is
a constant `C` with `⌈a i - C * w i⌉₊ ≤ t_mix(ε) ≤ ⌈a i + C * w i⌉₊` for all `i`
(`ProbabilityTheory.Kernel.exists_forall_ceil_le_mixingTime_and_mixingTime_le_ceil`). This holds for
arbitrary `a` and `w`, so by itself it does not say that there is a cutoff. If moreover `a i → ∞`
and `w = o(a)`, then `t_mix(ε)` is asymptotic to `a` for every `0 < ε < 1`, by
`Asymptotics.isEquivalent_toNat_of_ceil_le_of_le_ceil`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 18.1.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace ProbabilityTheory.Kernel

/-- **From bounds on the distance to bounds on the mixing times.** Suppose that for all large `c`,
uniformly in `i`, the distance to the reference measure is at most `u c` after the time
`a i + c * w i` and at least `l c` before the time `a i - c * w i`. If `u c → 0` and `l c → 1` as
`c → ∞`, then for every `0 < ε < 1` there is a constant `C`, which does not depend on `i`, such that
the mixing times `t_mix(ε)` lie between `⌈a i - C * w i⌉₊` and `⌈a i + C * w i⌉₊`. Because of the
rounding, for `a i ≥ 0` and `C * w i ≥ 0` this determines `t_mix(ε)` up to an error of at most
`C * w i + 1`. -/
theorem exists_forall_ceil_le_mixingTime_and_mixingTime_le_ceil {ι : Type*} {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {κ : ∀ i, Kernel (α i) (α i)} {π : ∀ i, Measure (α i)}
    {a w : ι → ℝ} {u l : ℝ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hl : Tendsto l atTop (𝓝 1))
    (hupper : ∀ᶠ c in atTop, ∀ i (t : ℕ), a i + c * w i ≤ t →
      (κ i).tvToStationary (π i) t ≤ u c)
    (hlower : ∀ᶠ c in atTop, ∀ i (t : ℕ), t ≤ a i - c * w i →
      l c ≤ (κ i).tvToStationary (π i) t)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C : ℝ, ∀ i, (⌈a i - C * w i⌉₊ : ℕ∞) ≤ (κ i).mixingTime (π i) ε ∧
      (κ i).mixingTime (π i) ε ≤ ⌈a i + C * w i⌉₊ := by
  obtain ⟨C, hCu, hCl, hu', hl'⟩ := (hupper.and (hlower.and
    ((hu.eventually_le_const hε₀).and (hl.eventually_const_lt hε₁)))).exists
  exact ⟨C, fun i ↦ ⟨ceil_le_mixingTime_of_forall_lt_tvToStationary fun t ht ↦
    hl'.trans_le (hCl i t ht.le),
    mixingTime_le_of_tvToStationary_le ((hCu i _ (Nat.le_ceil _)).trans hu')⟩⟩

end ProbabilityTheory.Kernel
