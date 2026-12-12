/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Halving schedules

Elimination schemes for best-arm identification, such as sequential halving and median
elimination, run in phases. In phase `ℓ` every surviving arm is played a fixed number `T ℓ` of
times, and then `⌈m / 2⌉` of the `m` surviving arms are kept, namely those with the largest sums
of rewards in the phase. This file develops the bookkeeping of such a schedule on a bandit
trajectory `ω : ℕ → ι × ℝ`, whose round `t` played the arm `(ω t).1` and received the reward
`(ω t).2`.

Starting from `k` arms, `ℓ` halvings leave `halvingSize k ℓ = ⌈k / 2 ^ ℓ⌉` arms
(`eq_halvingSize`), so phase `ℓ` occupies the rounds from `phaseStart k T ℓ` to
`phaseStart k T (ℓ + 1)`. When `0 < k ≤ 2 ^ L`, exactly one arm is left after `L` halvings
(`halvingSize_eq_one_iff`). Within a phase, `phaseSum a u v ω` is the sum of the rewards of arm
`a` in the rounds `u ≤ s < v`, the statistic by which arms are compared, and `phaseCount a u t ω`
the number of rounds `u ≤ s < t` in which `a` was played.

The main combinatorial fact is the pigeonhole principle behind every such schedule: if in each
of the `#A * T` rounds of a phase the trajectory plays an arm of `A` with fewer than `T` plays in
the phase, then every arm of `A` is played exactly `T` times in the phase
(`phaseCount_eq_of_forall_mem`); and at each round of the phase such an arm exists
(`exists_mem_phaseCount_lt`).

## Main definitions

* `TauCeti.Bandit.halvingSize k ℓ`: the number `⌈k / 2 ^ ℓ⌉` of arms left after `ℓ` halvings.
* `TauCeti.Bandit.phaseStart k T ℓ`: the first round of phase `ℓ` of a halving schedule on `k`
  arms with `T j` plays per arm in phase `j`.
* `TauCeti.Bandit.phaseSum a u v ω`, `TauCeti.Bandit.phaseCount a u t ω`: the sum of the rewards
  of arm `a`, and its number of plays, in a range of rounds of the trajectory `ω`.
* `TauCeti.Bandit.IsHalvingSurvivors`: the pathwise survivor and recommendation conditions.

## Main results

* `TauCeti.Bandit.halvingSize_succ`: `halvingSize k (ℓ + 1) = (halvingSize k ℓ + 1) / 2`.
* `TauCeti.Bandit.eq_halvingSize`: sizes that halve with `⌈m / 2⌉` are `halvingSize`.
* `TauCeti.Bandit.halvingSize_le_two_pow_sub`, `TauCeti.Bandit.halvingSize_two_pow`: for at most
  `2 ^ L` arms, at most `2 ^ (L - ℓ)` are left after `ℓ` halvings, with equality for `2 ^ L`.
* `TauCeti.Bandit.phaseCount_eq_of_forall_mem`: the exact number of plays of each arm in a phase.
* `TauCeti.Bandit.IsHalvingSurvivors.card_eq_halvingSize`: the cardinality of each survivor set,
  by `eq_halvingSize`.
* `TauCeti.Bandit.IsHalvingSurvivors.last_eq_singleton`: the last survivor set is the singleton
  containing the recommendation if the initial number of arms is at most `2 ^ L`.

## References

* Z. Karnin, T. Koren and O. Somekh, *Almost optimal exploration in multi-armed bandits*, Proc.
  ICML 2013, PMLR **28**(3), Algorithm 2.
* E. Even-Dar, S. Mannor and Y. Mansour, *Action elimination and stopping conditions for the
  multi-armed bandit and reinforcement learning problems*, J. Mach. Learn. Res. **7** (2006),
  Algorithm 4.
* T. Lattimore and Cs. Szepesvári, *Bandit algorithms*, Cambridge University Press, 2020,
  Algorithm 22.
-/

public section

namespace TauCeti.Bandit

open Finset

/-! ### The number of surviving arms -/

/-- The number `⌈k / 2 ^ ℓ⌉` of arms left after `ℓ` halvings of `k` arms, when each halving
keeps `⌈m / 2⌉` of `m` arms. -/
def halvingSize (k ℓ : ℕ) : ℕ := k ⌈/⌉ 2 ^ ℓ

theorem halvingSize_eq_add_pred_div (k ℓ : ℕ) : halvingSize k ℓ = (k + 2 ^ ℓ - 1) / 2 ^ ℓ :=
  Nat.ceilDiv_eq_add_pred_div _ _

/-- `halvingSize k ℓ` is the least `m` with `k ≤ 2 ^ ℓ * m`. -/
theorem halvingSize_le_iff {k ℓ m : ℕ} : halvingSize k ℓ ≤ m ↔ k ≤ 2 ^ ℓ * m :=
  ceilDiv_le_iff_le_mul (by positivity)

theorem le_two_pow_mul_halvingSize (k ℓ : ℕ) : k ≤ 2 ^ ℓ * halvingSize k ℓ :=
  halvingSize_le_iff.1 le_rfl

@[simp]
theorem halvingSize_zero_right (k : ℕ) : halvingSize k 0 = k := by
  simp [halvingSize_eq_add_pred_div]

@[simp]
theorem halvingSize_zero_left (ℓ : ℕ) : halvingSize 0 ℓ = 0 :=
  zero_ceilDiv _

/-- Each halving keeps `⌈m / 2⌉` of the `m` arms left. -/
theorem halvingSize_succ (k ℓ : ℕ) : halvingSize k (ℓ + 1) = (halvingSize k ℓ + 1) / 2 := by
  refine eq_of_forall_ge_iff fun m ↦ ?_
  rw [halvingSize_le_iff, show (halvingSize k ℓ + 1) / 2 ≤ m ↔ halvingSize k ℓ ≤ 2 * m by omega,
    halvingSize_le_iff, pow_succ, mul_assoc]

theorem halvingSize_succ_le (k ℓ : ℕ) : halvingSize k (ℓ + 1) ≤ halvingSize k ℓ := by
  rw [halvingSize_succ]
  omega

theorem antitone_halvingSize (k : ℕ) : Antitone (halvingSize k) :=
  antitone_nat_of_succ_le (halvingSize_succ_le k)

@[simp]
theorem halvingSize_pos_iff {k ℓ : ℕ} : 0 < halvingSize k ℓ ↔ 0 < k := by
  simp only [Nat.pos_iff_ne_zero, ne_eq, ← Nat.le_zero, halvingSize_le_iff, mul_zero]

/-- After `ℓ` halvings of `k` arms a single arm is left exactly when `0 < k ≤ 2 ^ ℓ`. -/
theorem halvingSize_eq_one_iff {k ℓ : ℕ} : halvingSize k ℓ = 1 ↔ 0 < k ∧ k ≤ 2 ^ ℓ := by
  rw [← halvingSize_pos_iff (ℓ := ℓ), ← mul_one (2 ^ ℓ), ← halvingSize_le_iff]
  omega

/-- A sequence of sizes in which each step keeps `⌈m / 2⌉` of `m`, up to step `L`, is the
sequence `halvingSize` of its first term up to step `L`. -/
theorem eq_halvingSize {m : ℕ → ℕ} {L : ℕ} (h : ∀ ℓ < L, m (ℓ + 1) = (m ℓ + 1) / 2) {ℓ : ℕ}
    (hℓ : ℓ ≤ L) : m ℓ = halvingSize (m 0) ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [h ℓ (by omega), ih (by omega), halvingSize_succ]

/-- From at most `2 ^ L` arms, at most `2 ^ (L - ℓ)` are left after `ℓ` halvings. -/
theorem halvingSize_le_two_pow_sub {k L : ℕ} (hk : k ≤ 2 ^ L) (ℓ : ℕ) :
    halvingSize k ℓ ≤ 2 ^ (L - ℓ) := by
  rw [halvingSize_le_iff, ← pow_add]
  exact hk.trans (Nat.pow_le_pow_right two_pos (by omega))

/-- From `2 ^ L` arms, exactly `2 ^ (L - ℓ)` are left after `ℓ` halvings. -/
theorem halvingSize_two_pow (L ℓ : ℕ) : halvingSize (2 ^ L) ℓ = 2 ^ (L - ℓ) := by
  refine (halvingSize_le_two_pow_sub le_rfl ℓ).antisymm ?_
  rcases le_total ℓ L with h | h
  · refine Nat.le_of_mul_le_mul_left ?_ (pow_pos two_pos ℓ)
    rw [← pow_add, Nat.add_sub_cancel' h]
    exact le_two_pow_mul_halvingSize _ _
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact halvingSize_pos_iff.2 (by positivity)

/-! ### Phases -/

/-- The first round of phase `ℓ` of a halving schedule on `k` arms in which each of the
`halvingSize k j` arms of phase `j` is played `T j` times. -/
def phaseStart (k : ℕ) (T : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  ∑ j ∈ range ℓ, halvingSize k j * T j

theorem phaseStart_def (k : ℕ) (T : ℕ → ℕ) (ℓ : ℕ) :
    phaseStart k T ℓ = ∑ j ∈ range ℓ, halvingSize k j * T j :=
  (rfl)

@[simp]
theorem phaseStart_zero (k : ℕ) (T : ℕ → ℕ) : phaseStart k T 0 = 0 := by
  simp [phaseStart]

/-- Phase `ℓ` has `halvingSize k ℓ * T ℓ` rounds. -/
theorem phaseStart_succ (k : ℕ) (T : ℕ → ℕ) (ℓ : ℕ) :
    phaseStart k T (ℓ + 1) = phaseStart k T ℓ + halvingSize k ℓ * T ℓ := by
  simp [phaseStart, sum_range_succ]

theorem monotone_phaseStart (k : ℕ) (T : ℕ → ℕ) : Monotone (phaseStart k T) :=
  monotone_nat_of_le_succ fun ℓ ↦ by simp [phaseStart_succ]

/-! ### Sums and counts within a phase -/

variable {ι : Type*} [DecidableEq ι]

/-- The sum of the rewards of arm `a` in the rounds `u ≤ s < v` of the trajectory `ω`. -/
def phaseSum (a : ι) (u v : ℕ) (ω : ℕ → ι × ℝ) : ℝ :=
  ∑ s ∈ Ico u v, if (ω s).1 = a then (ω s).2 else 0

/-- The number of rounds `u ≤ s < t` of the trajectory `ω` in which arm `a` is played. -/
def phaseCount (a : ι) (u t : ℕ) (ω : ℕ → ι × ℝ) : ℕ :=
  #{s ∈ Ico u t | (ω s).1 = a}

variable {a : ι} {u v w : ℕ} {ω : ℕ → ι × ℝ}

theorem phaseSum_def (a : ι) (u v : ℕ) (ω : ℕ → ι × ℝ) :
    phaseSum a u v ω = ∑ s ∈ Ico u v, if (ω s).1 = a then (ω s).2 else 0 :=
  (rfl)

theorem phaseCount_def (a : ι) (u t : ℕ) (ω : ℕ → ι × ℝ) :
    phaseCount a u t ω = #{s ∈ Ico u t | (ω s).1 = a} :=
  (rfl)

/-- A phase sum depends only on the rounds in its interval. -/
theorem dependsOn_phaseSum (a : ι) (u v : ℕ) :
    DependsOn (phaseSum a u v) (Set.Ico u v) := by
  intro ω ω' h
  apply sum_congr rfl
  intro s hs
  rw [h s (mem_Ico.1 hs)]

/-- A phase count depends only on the rounds in its interval. -/
theorem dependsOn_phaseCount (a : ι) (u v : ℕ) :
    DependsOn (phaseCount a u v) (Set.Ico u v) := by
  intro ω ω' h
  unfold phaseCount
  congr 1
  apply filter_congr
  intro s hs
  rw [h s (mem_Ico.1 hs)]

/-- Phase sums are measurable functions of the trajectory. -/
@[fun_prop]
theorem measurable_phaseSum [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (a : ι) (u v : ℕ) : Measurable (phaseSum a u v) := by
  unfold phaseSum
  exact (Ico u v).measurable_sum fun s _ ↦
    Measurable.ite ((measurable_fst.comp (measurable_pi_apply s)) (measurableSet_singleton a))
      (measurable_snd.comp (measurable_pi_apply s)) measurable_const

/-- Phase counts are measurable functions of the trajectory. -/
@[fun_prop]
theorem measurable_phaseCount [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (a : ι) (u v : ℕ) : Measurable (phaseCount a u v) := by
  unfold phaseCount
  simp only [card_filter]
  exact (Ico u v).measurable_sum fun s _ ↦
    Measurable.ite ((measurable_fst.comp (measurable_pi_apply s)) (measurableSet_singleton a))
      measurable_const measurable_const

@[simp]
theorem phaseSum_self (a : ι) (u : ℕ) (ω : ℕ → ι × ℝ) : phaseSum a u u ω = 0 := by
  simp [phaseSum]

theorem phaseSum_succ (h : u ≤ v) :
    phaseSum a u (v + 1) ω = phaseSum a u v ω + if (ω v).1 = a then (ω v).2 else 0 :=
  sum_Ico_succ_top h _

theorem phaseSum_add_phaseSum (huv : u ≤ v) (hvw : v ≤ w) :
    phaseSum a u v ω + phaseSum a v w ω = phaseSum a u w ω :=
  sum_Ico_consecutive _ huv hvw

@[simp]
theorem phaseCount_self (a : ι) (u : ℕ) (ω : ℕ → ι × ℝ) : phaseCount a u u ω = 0 := by
  simp [phaseCount]

theorem phaseCount_succ (h : u ≤ v) :
    phaseCount a u (v + 1) ω = phaseCount a u v ω + if (ω v).1 = a then 1 else 0 := by
  simp only [phaseCount, card_filter]
  exact sum_Ico_succ_top h _

theorem phaseCount_add_phaseCount (huv : u ≤ v) (hvw : v ≤ w) :
    phaseCount a u v ω + phaseCount a v w ω = phaseCount a u w ω := by
  simp only [phaseCount, card_filter]
  exact sum_Ico_consecutive _ huv hvw

theorem phaseCount_le_sub (a : ι) (u v : ℕ) (ω : ℕ → ι × ℝ) : phaseCount a u v ω ≤ v - u :=
  (card_filter_le _ _).trans (Nat.card_Ico u v).le

/-- The plays of the arms of `A` in the rounds `u ≤ s < t` add up to the number of those rounds
that play an arm of `A`. -/
theorem sum_phaseCount (A : Finset ι) (u t : ℕ) (ω : ℕ → ι × ℝ) :
    ∑ a ∈ A, phaseCount a u t ω = #{s ∈ Ico u t | (ω s).1 ∈ A} :=
  sum_card_fiberwise_eq_card_filter _ _ _

theorem sum_phaseCount_le (A : Finset ι) (u t : ℕ) (ω : ℕ → ι × ℝ) :
    ∑ a ∈ A, phaseCount a u t ω ≤ t - u := by
  rw [sum_phaseCount]
  exact (card_filter_le _ _).trans (Nat.card_Ico u t).le

/-- If every round `u ≤ s < t` plays an arm of `A`, the plays of the arms of `A` in these rounds
add up to `t - u`. -/
theorem sum_phaseCount_of_forall_mem {A : Finset ι} {u t : ℕ} {ω : ℕ → ι × ℝ}
    (h : ∀ s, u ≤ s → s < t → (ω s).1 ∈ A) : ∑ a ∈ A, phaseCount a u t ω = t - u := by
  rw [sum_phaseCount, filter_true_of_mem fun s hs ↦ h s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2,
    Nat.card_Ico]

/-- At each of the first `#A * T` rounds from round `u` on, some arm of `A` has fewer than `T`
plays since round `u`. -/
theorem exists_mem_phaseCount_lt {A : Finset ι} {u t T : ℕ} (hut : u ≤ t)
    (ht : t < u + #A * T) (ω : ℕ → ι × ℝ) : ∃ a ∈ A, phaseCount a u t ω < T := by
  by_contra! hcon
  have h1 := card_nsmul_le_sum A (fun a ↦ phaseCount a u t ω) T hcon
  have h2 := sum_phaseCount_le A u t ω
  rw [smul_eq_mul] at h1
  omega

/-- **Pigeonhole for a phase.** If each of the `#A * T` rounds from round `u` on plays an arm of
`A` with fewer than `T` plays since round `u`, then every arm of `A` is played exactly `T` times
in these rounds. -/
theorem phaseCount_eq_of_forall_mem {A : Finset ι} {u T : ℕ} {ω : ℕ → ι × ℝ}
    (h : ∀ t, u ≤ t → t < u + #A * T → (ω t).1 ∈ A ∧ phaseCount (ω t).1 u t ω < T) {a : ι}
    (ha : a ∈ A) : phaseCount a u (u + #A * T) ω = T := by
  -- No arm exceeds `T` plays, since an arm is played only while it has fewer than `T`.
  have hle : ∀ b i, i ≤ #A * T → phaseCount b u (u + i) ω ≤ T := by
    intro b i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [← add_assoc, phaseCount_succ (by omega)]
      split_ifs with hb
      · exact hb ▸ (h (u + i) (by omega) (by omega)).2
      · simpa using ih (by omega)
  -- The plays of the arms of `A` add up to `#A * T`, so each arm has exactly `T`.
  have hsum : ∑ b ∈ A, phaseCount b u (u + #A * T) ω = ∑ _b ∈ A, T := by
    rw [sum_phaseCount_of_forall_mem fun s hs hs' ↦ (h s hs hs').1, sum_const, smul_eq_mul]
    omega
  exact (sum_eq_sum_iff_of_le fun b _ ↦ hle b _ le_rfl).1 hsum a ha

/-! ### Survivor sets and recommendations -/

/-- Pathwise survivor conditions for `L` halving phases on a trajectory `ω`. The initial set
contains all arms, each phase keeps half the current arms rounded up by ranking them by
`phaseSum` (ties allowed), and the last set contains the recommendation `ψ`.
`T` only fixes the phase boundaries `phaseStart (Fintype.card ι) T ℓ`; the predicate does not
require equal play counts. The ranking agrees with that by empirical means in Karnin, Koren
and Somekh (2013, Algorithm 2) when each current arm is played the same positive number of times,
as supplied by `phaseCount_eq_of_forall_mem` when its hypotheses hold with a positive quota. -/
structure IsHalvingSurvivors [Fintype ι] (L : ℕ) (T : ℕ → ℕ) (A : ℕ → Finset ι)
    (ω : ℕ → ι × ℝ) (ψ : ι) : Prop where
  /-- All arms survive before phase zero. -/
  first_eq : A 0 = univ
  /-- A discarded arm cannot return in the next phase. -/
  subset : ∀ ℓ < L, A (ℓ + 1) ⊆ A ℓ
  /-- Each phase keeps half the preceding arms, rounded up. -/
  card_succ : ∀ ℓ < L, #(A (ℓ + 1)) = (#(A ℓ) + 1) / 2
  /-- In each phase, every kept arm scores at least as much as every discarded arm. -/
  top : ∀ ℓ < L, ∀ a ∈ A (ℓ + 1), ∀ b ∈ A ℓ \ A (ℓ + 1),
    phaseSum b (phaseStart (Fintype.card ι) T ℓ) (phaseStart (Fintype.card ι) T (ℓ + 1)) ω ≤
      phaseSum a (phaseStart (Fintype.card ι) T ℓ) (phaseStart (Fintype.card ι) T (ℓ + 1)) ω
  /-- The recommendation is one of the final survivors. -/
  mem_last : ψ ∈ A L

/-- After `ℓ ≤ L` phases satisfying `IsHalvingSurvivors`, exactly
`halvingSize (Fintype.card ι) ℓ` arms survive. -/
theorem IsHalvingSurvivors.card_eq_halvingSize [Fintype ι] {L : ℕ} {T : ℕ → ℕ} {A : ℕ → Finset ι}
    {ψ : ι} (h : IsHalvingSurvivors L T A ω ψ) {ℓ : ℕ} (hℓ : ℓ ≤ L) :
    #(A ℓ) = halvingSize (Fintype.card ι) ℓ := by
  have hcard : #(A ℓ) = halvingSize (#(A 0)) ℓ :=
    eq_halvingSize (m := fun j ↦ #(A j)) h.card_succ hℓ
  simpa only [h.first_eq, card_univ] using hcard

/-- If there are at most `2 ^ L` arms, the last survivor set of an `IsHalvingSurvivors`
schedule consists only of its recommendation `ψ`. -/
theorem IsHalvingSurvivors.last_eq_singleton [Fintype ι] {L : ℕ} {T : ℕ → ℕ} {A : ℕ → Finset ι}
    {ψ : ι} (h : IsHalvingSurvivors L T A ω ψ) (hK : Fintype.card ι ≤ 2 ^ L) : A L = {ψ} := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨ψ⟩
  have hcard : #(A L) = 1 :=
    (h.card_eq_halvingSize le_rfl).trans (halvingSize_eq_one_iff.mpr ⟨hpos, hK⟩)
  obtain ⟨a, ha⟩ := card_eq_one.mp hcard
  have heq : ψ = a := by simpa only [ha, mem_singleton] using h.mem_last
  rw [ha, heq]

end TauCeti.Bandit
