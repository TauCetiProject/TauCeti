/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Bandit.Stochastic

/-!
# Consistent bandit policies

A policy `π` is consistent over a set `E` of stochastic bandits if on every `ν ∈ E` its regret
grows more slowly than every positive power of the horizon: `regret ν π n / n ^ p → 0` for every
real `p > 0`. Consistency is the hypothesis of the asymptotic lower bounds of Lai and Robbins:
suppose a policy is also consistent at a bandit `ν'` that replaces only the law `ν a` of a
suboptimal arm `a` by a law `Q` with `klDiv (ν a) Q < ∞`, making `a` the unique optimal arm of
`ν'`, where every arm of `ν'` has a finite mean. Then the expected number of pulls of `a` on `ν`
cannot grow much more slowly than logarithmically in the horizon, because the policy must be able
to tell the two bandits apart.

## Main definitions

* `TauCeti.Bandit.IsConsistent E π`: the policy `π` is consistent over the set `E` of bandits.

## Main statements

* `TauCeti.Bandit.IsConsistent.mono`, `TauCeti.Bandit.isConsistent_empty`,
  `TauCeti.Bandit.isConsistent_union`: consistency is antitone in the class of bandits.
* `TauCeti.Bandit.isConsistent_const_iff`: over bandits with finite means, the constant policy at
  `a` is consistent exactly when `a` is optimal in every bandit of the class.
* `TauCeti.Bandit.IsConsistent.update`: a policy consistent over a product class of bandits is
  consistent at every bandit obtained by giving one arm a law within the class, provided the
  other arms already have laws within the class.
* `TauCeti.Bandit.IsConsistent.eventually_mul_log_le`: the asymptotic step of the Lai–Robbins
  bound. If `π` is consistent at `ν'` and a sequence `E n` satisfies
  `exp (-(k * E n)) ≤ (c * E n + C * regret ν' π n) / n` eventually, with `k, c ≥ 0`, then
  `r * log n ≤ E n` eventually for every `r` with `r * k < 1`.
* `TauCeti.Bandit.eventually_mul_log_le_regret`: if every arm has a finite mean, logarithmic
  lower bounds on the expected pull counts of the arms of a set `F`, valid for every `r` with
  `r * k a < 1`, give the lower bound `r * log n ≤ regret ν π n` eventually for every
  `r < ∑ a ∈ F, gap ν a / k a`.

## References

* T. L. Lai and H. Robbins, *Asymptotically efficient adaptive allocation rules*, Adv. in Appl.
  Math. 6 (1985), 4–22.
* T. Lattimore and C. Szepesvári, *Bandit Algorithms* (2020), Definition 16.1 and Theorem 16.2.
* A. Garivier, P. Ménard and G. Stoltz, *Explore first, exploit next: the true shape of regret in
  bandit problems*, Math. Oper. Res. 44 (2019), 377–399, Definition 1 and Theorem 1.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Topology

namespace TauCeti.Bandit

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]

/-- The policy `π` is consistent over the set `E` of stochastic bandits: on every bandit of `E`
its regret after `n` rounds is `o (n ^ p)` for every real `p > 0`. -/
def IsConsistent (E : Set (ι → ProbabilityMeasure ℝ)) (π : Policy ι) : Prop :=
  ∀ ν ∈ E, ∀ p : ℝ, 0 < p → Tendsto (fun n : ℕ ↦ regret ν π n / (n : ℝ) ^ p) atTop (𝓝 0)

variable {E E' : Set (ι → ProbabilityMeasure ℝ)} {π : Policy ι} {ν : ι → ProbabilityMeasure ℝ}

/-- Unfolding `TauCeti.Bandit.IsConsistent`. -/
theorem isConsistent_iff : IsConsistent E π ↔
    ∀ ν ∈ E, ∀ p : ℝ, 0 < p → Tendsto (fun n : ℕ ↦ regret ν π n / (n : ℝ) ^ p) atTop (𝓝 0) :=
  Iff.rfl

/-- On a bandit of a class over which `π` is consistent, the regret is `o (n ^ p)` for every
`p > 0`. -/
theorem IsConsistent.tendsto (hπ : IsConsistent E π) (hν : ν ∈ E) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ regret ν π n / (n : ℝ) ^ p) atTop (𝓝 0) :=
  hπ ν hν p hp

/-- A policy consistent over a class of bandits is consistent over every smaller class. -/
theorem IsConsistent.mono (hπ : IsConsistent E π) (hE : E' ⊆ E) : IsConsistent E' π :=
  fun ν hν ↦ hπ ν (hE hν)

/-- Every policy is consistent over the empty class of bandits. -/
@[simp]
theorem isConsistent_empty (π : Policy ι) : IsConsistent ∅ π :=
  fun _ h ↦ h.elim

/-- A policy is consistent over a union of two classes exactly when it is consistent over both. -/
@[simp]
theorem isConsistent_union : IsConsistent (E ∪ E') π ↔ IsConsistent E π ∧ IsConsistent E' π :=
  Set.forall_mem_union

/-- Over a class of bandits with finite means, the constant policy at `a` is consistent exactly
when `a` is an optimal arm of every bandit of the class. -/
theorem isConsistent_const_iff (hE : ∀ ν ∈ E, ∀ b, Integrable (fun x ↦ x) (ν b : Measure ℝ))
    (a : ι) : IsConsistent E (Policy.const a) ↔ ∀ ν ∈ E, gap ν a = 0 := by
  refine ⟨fun h ν hν ↦ ?_, fun h ν hν p _ ↦ ?_⟩
  · -- At `p = 1` the ratio `regret / n` is the gap of `a` for every `n ≥ 1`.
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (h.tendsto hν one_pos)
    filter_upwards [eventually_ne_atTop 0] with n hn
    rw [regret_const (hE ν hν), Real.rpow_one, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hn)]
  · simp [regret_const (hE ν hν), h ν hν]

/-- A policy consistent over the product class of the bandits whose arms `b` have laws in `M b`
is consistent at the bandit obtained from a bandit `ν`, whose arms other than `a` have laws in the
class, by giving the arm `a` a law `Q ∈ M a`. -/
theorem IsConsistent.update [DecidableEq ι] {M : ι → Set (ProbabilityMeasure ℝ)}
    (hπ : IsConsistent {ν | ∀ b, ν b ∈ M b} π) {a : ι} (hν : ∀ b, b ≠ a → ν b ∈ M b)
    {Q : ProbabilityMeasure ℝ} (hQ : Q ∈ M a) : IsConsistent {Function.update ν a Q} π :=
  hπ.mono (Set.singleton_subset_iff.2
    ((Function.forall_update_iff ν fun b Q ↦ Q ∈ M b).2 ⟨hQ, hν⟩))

/-- **The asymptotic step of the Lai–Robbins bound.** Let `π` be consistent at the bandit `ν'`,
let `k ≥ 0` and `c ≥ 0`, and let the sequence `E` satisfy, eventually in `n`,
`exp (-(k * E n)) ≤ (c * E n + C * regret ν' π n) / n`. Then for every real `r` with
`r * k < 1`, eventually `r * log n ≤ E n`.

In the Lai–Robbins argument `E n` is the expected pull count of an arm and the hypothesis comes
from the divergence decomposition; the conclusion holds for every real `r` satisfying
`r * k < 1`, including all `r ≤ 0`. -/
theorem IsConsistent.eventually_mul_log_le {ν' : ι → ProbabilityMeasure ℝ}
    (hπ : IsConsistent {ν'} π) {E : ℕ → ℝ} {k c C r : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hr : r * k < 1)
    (h : ∀ᶠ n : ℕ in atTop, Real.exp (-(k * E n)) ≤ (c * E n + C * regret ν' π n) / n) :
    ∀ᶠ n : ℕ in atTop, r * Real.log n ≤ E n := by
  set p := 1 - r * k with hp_def
  have hp : 0 < p := sub_pos.2 hr
  -- Both `Real.log n` and the regret on `ν'` are `o (n ^ p)`.
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ p) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ (c * r * Real.log n + C * regret ν' π n) / (n : ℝ) ^ p) atTop
      (𝓝 0) := by
    have := (hlog.const_mul (c * r)).add ((hπ.tendsto rfl hp).const_mul C)
    simp only [mul_zero, add_zero] at this
    refine this.congr fun n ↦ ?_
    rw [add_div, mul_div_assoc, mul_div_assoc]
  filter_upwards [h, hlim.eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0]
    with n hn hlt hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine not_lt.1 fun hE ↦ ?_
  -- If `E n < r * Real.log n`, then `n ^ (-(r * k)) ≤ Real.exp (-(k * E n))`, so that
  -- `n ^ p ≤ c * r * Real.log n + C * regret ν' π n`, against the choice of `n`.
  have hexp : (n : ℝ) ^ (-(r * k)) ≤ Real.exp (-(k * E n)) := by
    rw [Real.rpow_def_of_pos hn0', Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left hE.le hk]
  have hle : (n : ℝ) ^ p ≤ c * r * Real.log n + C * regret ν' π n := by
    have h1 : (n : ℝ) ^ (-(r * k)) * n ≤ c * (r * Real.log n) + C * regret ν' π n :=
      (le_div_iff₀ hn0').1 (hexp.trans (hn.trans (div_le_div_of_nonneg_right (by gcongr) hn0'.le)))
    rw [show p = -(r * k) + 1 by rw [hp_def]; ring, Real.rpow_add hn0', Real.rpow_one]
    linarith
  rw [div_lt_one (Real.rpow_pos_of_pos hn0' p)] at hlt
  linarith

/-- **Regret lower bound from logarithmic pull counts.** Let every arm have a finite mean, let
`F` be a set of arms and `k : ι → ℝ`, and suppose that for every `a ∈ F` and every real `r` with
`r * k a < 1`, eventually `r * log n ≤ E[pullCount a n]`. Then for every
`r < ∑ a ∈ F, gap ν a / k a`, eventually `r * log n ≤ regret ν π n`.

An arm with `k a = 0` contributes `0` to the sum, by Lean's `x / 0 = 0`. -/
theorem eventually_mul_log_le_regret [DecidableEq ι]
    (hν : ∀ a, Integrable (fun x ↦ x) (ν a : Measure ℝ))
    {F : Finset ι} {k : ι → ℝ}
    (h : ∀ a ∈ F, ∀ r : ℝ, r * k a < 1 →
      ∀ᶠ n : ℕ in atTop, r * Real.log n ≤ ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π)
    {r : ℝ} (hr : r < ∑ a ∈ F, gap ν a / k a) :
    ∀ᶠ n : ℕ in atTop, r * Real.log n ≤ regret ν π n := by
  set S := ∑ a ∈ F, gap ν a / k a
  -- Apply the hypothesis at `θ / k a` for one `θ < 1` with `r ≤ θ * S`.
  set θ := if 0 < S then r / S else 0
  have hθ : θ < 1 := by
    by_cases hS : 0 < S
    · simpa [θ, hS] using (div_lt_one hS).2 hr
    · simp [θ, hS]
  have hrθ : r ≤ θ * S := by
    by_cases hS : 0 < S
    · simp [θ, hS, div_mul_cancel₀ _ hS.ne']
    · simp only [θ, hS, ite_false, zero_mul]
      linarith [not_lt.1 hS]
  have hka (a : ι) : θ / k a * k a < 1 := by
    rcases eq_or_ne (k a) 0 with hk | hk
    · simp [hk]
    · rwa [div_mul_cancel₀ _ hk]
  filter_upwards [(eventually_all_finset F).2 fun a ha ↦ h a ha _ (hka a)] with n hn
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hT (a : ι) : 0 ≤ ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π :=
    integral_nonneg fun _ ↦ Nat.cast_nonneg _
  calc r * Real.log n ≤ θ * S * Real.log n := mul_le_mul_of_nonneg_right hrθ hlog
    _ = ∑ a ∈ F, gap ν a * (θ / k a * Real.log n) := by
        simp only [S, mul_sum, sum_mul]
        exact sum_congr rfl fun a _ ↦ by ring
    _ ≤ ∑ a ∈ F, gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π :=
        sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (hn a ha) (gap_nonneg ν a)
    _ ≤ ∑ a, gap ν a * ∫ ω, (pullCount a n ω : ℝ) ∂banditLaw ν π :=
        sum_le_sum_of_subset_of_nonneg (subset_univ F) fun a _ _ ↦
          mul_nonneg (gap_nonneg ν a) (hT a)
    _ = regret ν π n := (regret_eq_sum_gap_mul_integral_pullCount π hν n).symm

end TauCeti.Bandit
