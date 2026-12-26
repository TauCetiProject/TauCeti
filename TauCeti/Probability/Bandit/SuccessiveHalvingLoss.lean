/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Successive halving on deterministic loss sequences

This file formalizes the deterministic guarantee of successive halving for identifying a
near-optimal arm among `n ≥ 1` convergent loss sequences `loss : Fin n → ℕ → ℝ` with limits
`ν : Fin n → ℝ` (smaller is better). Given an antitone deviation envelope `γ : ℕ → ℝ` with
`|loss i t - ν i| ≤ γ t`, we define its strict right-continuous inverse
`TauCeti.Bandit.envelopeInv γ y = sInf {t | γ t < y}` and the successive halving condition
`TauCeti.Bandit.IsSuccessiveHalving loss B S` over `L = Nat.clog 2 n` rounds, where round `j`
evaluates each surviving arm at resource `⌊B / (|S j| * L)⌋` and retains `⌈|S j| / 2⌉` arms of
smallest loss with arbitrary tie-breaking.

Two subtle points from the literature are made exact here:

* Using the strict inverse `sInf {t | γ t < y}` rather than `sInf {t | γ t ≤ y}` prevents ties
  between arm `0` and strictly worse arms at the threshold, so the guarantee holds under every
  tie-breaking rule.
* Retaining `⌈|S j| / 2⌉` arms in each of the `Nat.clog 2 n` rounds guarantees that the final
  survivor set has cardinality `1` for every `n ≥ 1`, whereas `⌊|S j| / 2⌋` empties the set when
  `n` is not a power of `2`.

No ordering of the arms is assumed: the guarantee compares every surviving arm against arm `0`
(when arms are ordered by increasing limit, arm `0` is a best arm and `i + 1` is the rank of
arm `i`).

## Main definitions

* `TauCeti.Bandit.envelopeInv γ y`: the least `t : ℕ` with `γ t < y` (or `0` if none exists).
* `TauCeti.Bandit.IsSuccessiveHalving loss B S`: the `Nat.clog 2 n`-round successive halving
  condition on surviving sets `S : ℕ → Finset (Fin n)` with total budget `B`.

## Main results

* `TauCeti.Bandit.IsSuccessiveHalving.card_eq`,
  `TauCeti.Bandit.IsSuccessiveHalving.card_clog_eq_one`:
  the exact cardinality `(n + 2 ^ j - 1) / 2 ^ j` at round `j ≤ Nat.clog 2 n`, equal to `1` at
  round `Nat.clog 2 n` when `n ≥ 1`.
* `TauCeti.Bandit.exists_isSuccessiveHalving`: successive halving survivor sequences exist for
  every loss table and budget.
* `TauCeti.Bandit.IsSuccessiveHalving.limit_sub_le`: sharp deterministic guarantee for `ε ≥ 0`
  under the exact integer-division budget threshold and pointwise strict-crossing hypothesis.
* `TauCeti.Bandit.IsSuccessiveHalving.limit_le_zero`: exact best-arm identification (`ε = 0`).
* `TauCeti.Bandit.limit_sub_le_of_isSuccessiveHalving`: headline guarantee for antitone `γ → 0`,
  `ε > 0`, and budget
  `B > 2 * L * max_{i ≠ 0} (i + 1) * (1 + envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2)))`.
* `TauCeti.Bandit.envelopeInv_one_div_add_one`: explicit formula `⌊1 / y⌋₊` for the learning-curve
  envelope `t ↦ 1 / (t + 1)`.

## References

* K. Jamieson and A. Talwalkar, *Non-stochastic best arm identification and hyperparameter
  optimization*, Proc. AISTATS 2016, PMLR **51**, 240-248, Theorem 1.
* L. Li, K. Jamieson, G. DeSalvo, A. Rostamizadeh and A. Talwalkar, *Hyperband: a novel
  bandit-based approach to hyperparameter optimization*, J. Mach. Learn. Res. **18** (2018),
  no. 185, Theorem 1 and Appendix B.1.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti.Bandit

/-! ### Strict inverse of an envelope -/

/-- `γ⁻¹ y`, the first index `t` with `γ t < y` (strict), and `0` if there is none. -/
noncomputable def envelopeInv (γ : ℕ → ℝ) (y : ℝ) : ℕ :=
  sInf {t | γ t < y}

theorem envelopeInv_def (γ : ℕ → ℝ) (y : ℝ) :
    envelopeInv γ y = sInf {t | γ t < y} := by
  rfl

/-- If `γ` never drops strictly below `y`, its strict inverse takes the junk value `0`. -/
theorem envelopeInv_eq_zero_of_forall_le {γ : ℕ → ℝ} {y : ℝ} (h : ∀ t, y ≤ γ t) :
    envelopeInv γ y = 0 := by
  have hempty : {t | γ t < y} = ∅ := Set.eq_empty_of_forall_notMem fun t ht ↦ not_le.2 ht (h t)
  simp [envelopeInv, hempty]

/-- Any index where `γ t < y` is an upper bound on `envelopeInv γ y`. -/
theorem envelopeInv_le_of_lt {γ : ℕ → ℝ} {y : ℝ} {t : ℕ} (ht : γ t < y) :
    envelopeInv γ y ≤ t :=
  Nat.sInf_le ht

/-- Whenever `γ` eventually drops strictly below `y`, it does so at `envelopeInv γ y`. -/
theorem apply_envelopeInv_lt {γ : ℕ → ℝ} {y : ℝ} (h : ∃ t, γ t < y) :
    γ (envelopeInv γ y) < y :=
  Nat.sInf_mem (s := {t | γ t < y}) h

/-- Every index strictly smaller than `envelopeInv γ y` has `y ≤ γ t`. -/
theorem le_apply_of_lt_envelopeInv {γ : ℕ → ℝ} {y : ℝ} {t : ℕ} (ht : t < envelopeInv γ y) :
    y ≤ γ t :=
  le_of_not_gt fun hlt ↦ not_le.2 ht (envelopeInv_le_of_lt hlt)

/-- For an antitone envelope `γ` that drops strictly below `y`, every `t ≥ envelopeInv γ y`
satisfies `γ t < y`. -/
theorem apply_lt_of_envelopeInv_le {γ : ℕ → ℝ} (hγ : Antitone γ) {y : ℝ}
    (h : ∃ s, γ s < y) {t : ℕ} (ht : envelopeInv γ y ≤ t) :
    γ t < y :=
  lt_of_le_of_lt (hγ ht) (apply_envelopeInv_lt h)

/-- Characterization of `envelopeInv γ y ≤ t` for an antitone envelope `γ` crossing below `y`. -/
theorem envelopeInv_le_iff {γ : ℕ → ℝ} (hγ : Antitone γ) {y : ℝ} (h : ∃ s, γ s < y) {t : ℕ} :
    envelopeInv γ y ≤ t ↔ γ t < y :=
  ⟨apply_lt_of_envelopeInv_le hγ h, envelopeInv_le_of_lt⟩

/-- `envelopeInv γ` is antitone on thresholds that `γ` actually crosses below. -/
theorem envelopeInv_le_envelopeInv {γ : ℕ → ℝ} {y z : ℝ} (hy : ∃ t, γ t < y) (hyz : y ≤ z) :
    envelopeInv γ z ≤ envelopeInv γ y :=
  envelopeInv_le_of_lt ((apply_envelopeInv_lt hy).trans_le hyz)

/-- A pointwise smaller envelope has a smaller strict inverse at any threshold crossed by the
larger envelope. -/
theorem envelopeInv_le_of_le {γ₁ γ₂ : ℕ → ℝ} {y : ℝ} (hle : ∀ t, γ₁ t ≤ γ₂ t)
    (h₂ : ∃ t, γ₂ t < y) :
    envelopeInv γ₁ y ≤ envelopeInv γ₂ y :=
  envelopeInv_le_of_lt ((hle _).trans_lt (apply_envelopeInv_lt h₂))

/-- A sequence tending to `0` drops strictly below every positive threshold `y`. -/
theorem exists_lt_of_tendsto_zero {γ : ℕ → ℝ} (hγ0 : Tendsto γ atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) :
    ∃ t, γ t < y :=
  (hγ0.eventually (Iio_mem_nhds hy)).exists

/-- For an antitone sequence `γ` tending to `0` and `y > 0`, `γ t < y` whenever
`envelopeInv γ y ≤ t`. -/
theorem apply_lt_of_tendsto_zero {γ : ℕ → ℝ} (hγ : Antitone γ)
    (hγ0 : Tendsto γ atTop (𝓝 0)) {y : ℝ} (hy : 0 < y) {t : ℕ} (ht : envelopeInv γ y ≤ t) :
    γ t < y :=
  apply_lt_of_envelopeInv_le hγ (exists_lt_of_tendsto_zero hγ0 hy) ht

/-- When `γ` tends to `0`, `envelopeInv γ` is antitone on `(0, ∞)`. -/
theorem antitoneOn_envelopeInv {γ : ℕ → ℝ} (hγ0 : Tendsto γ atTop (𝓝 0)) :
    AntitoneOn (envelopeInv γ) (Set.Ioi 0) :=
  fun _ hy _ _ hyz ↦ envelopeInv_le_envelopeInv (exists_lt_of_tendsto_zero hγ0 hy) hyz

/-- For the learning-curve envelope `γ t = 1 / (t + 1)`, `envelopeInv γ y = ⌊1 / y⌋₊` for every
real `y` (both sides equal `0` when `y ≤ 0`). -/
theorem envelopeInv_one_div_add_one (y : ℝ) :
    envelopeInv (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) y = ⌊1 / y⌋₊ := by
  rcases le_or_gt y 0 with hy | hy
  · have hdiv : 1 / y ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hy
    rw [Nat.floor_of_nonpos hdiv]
    exact envelopeInv_eq_zero_of_forall_le fun t ↦ hy.trans (by positivity)
  · have hlt : 1 / ((⌊1 / y⌋₊ : ℝ) + 1) < y := by
      rw [div_lt_iff₀ (by positivity)]
      have hfl : 1 / y < (⌊1 / y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (1 / y)
      have hmul := mul_lt_mul_of_pos_left hfl hy
      rwa [mul_one_div_cancel hy.ne'] at hmul
    refine le_antisymm (envelopeInv_le_of_lt hlt) ?_
    have hmem : 1 / ((envelopeInv (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) y : ℝ) + 1) < y :=
      apply_envelopeInv_lt (γ := fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) (y := y) ⟨⌊1 / y⌋₊, hlt⟩
    have h1 : 1 / y < (envelopeInv (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) y : ℝ) + 1 := by
      rw [div_lt_iff₀ hy]
      rw [div_lt_iff₀ (by positivity)] at hmem
      linarith
    exact Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).2 (by exact_mod_cast h1))

/-- For `γ t = 1 / (t + 1)`, `envelopeInv γ y` is the least `t` with `1 / y < t + 1`, for every
real `y`. -/
theorem envelopeInv_one_div_add_one_le_iff (y : ℝ) {t : ℕ} :
    envelopeInv (fun s : ℕ ↦ 1 / ((s : ℝ) + 1)) y ≤ t ↔ 1 / y < (t : ℝ) + 1 := by
  rcases le_or_gt y 0 with hy | hy
  · have hdiv : 1 / y ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one hy
    rw [envelopeInv_one_div_add_one, Nat.floor_of_nonpos hdiv]
    exact iff_of_true (Nat.zero_le t) (hdiv.trans_lt (by positivity))
  · rw [envelopeInv_one_div_add_one, ← Nat.lt_succ_iff, Nat.floor_lt (by positivity)]
    norm_cast

/-! ### Successive halving on deterministic loss sequences -/

/-- Successive halving with budget `B` on `n` arms with loss sequences `loss i`: `L = ⌈log₂ n⌉`
rounds; the sets start with all arms; round `j` compares the losses `loss i r` at
`r = B / (|S j| * L)` and keeps `⌈|S j| / 2⌉` arms whose losses are at most those of every
discarded arm (ties broken in any way). -/
structure IsSuccessiveHalving {n : ℕ} (loss : Fin n → ℕ → ℝ) (B : ℕ) (S : ℕ → Finset (Fin n)) :
    Prop where
  /-- Round `0` starts with all arms. -/
  first_eq : S 0 = univ
  /-- Each round retains a subset of the currently surviving arms. -/
  subset : ∀ j < Nat.clog 2 n, S (j + 1) ⊆ S j
  /-- Round `j` retains `⌈|S j| / 2⌉` of the `|S j|` currently surviving arms. -/
  card_succ : ∀ j < Nat.clog 2 n, (S (j + 1)).card = ((S j).card + 1) / 2
  /-- Every surviving arm has loss at most that of every discarded arm at the round's resource. -/
  bottom : ∀ j < Nat.clog 2 n, ∀ a ∈ S (j + 1), ∀ b ∈ S j \ S (j + 1),
    loss a (B / ((S j).card * Nat.clog 2 n)) ≤ loss b (B / ((S j).card * Nat.clog 2 n))

private theorem ceilDiv_le_iff {n d k : ℕ} (hd : 0 < d) :
    (n + d - 1) / d ≤ k ↔ n ≤ d * k := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, mul_comm k d]
  omega

private theorem ceilDiv_two_pow_succ (n j : ℕ) :
    ((n + 2 ^ j - 1) / 2 ^ j + 1) / 2 = (n + 2 ^ (j + 1) - 1) / 2 ^ (j + 1) := by
  refine eq_of_forall_ge_iff fun k ↦ ?_
  have h2 : ((n + 2 ^ j - 1) / 2 ^ j + 1) / 2 ≤ k ↔ (n + 2 ^ j - 1) / 2 ^ j ≤ 2 * k := by omega
  rw [h2, ceilDiv_le_iff (by positivity), ceilDiv_le_iff (by positivity), pow_succ, mul_assoc]

/-- Survivor sets are nested across rounds up to `Nat.clog 2 n`. -/
theorem IsSuccessiveHalving.subset_of_le {n B : ℕ} {loss : Fin n → ℕ → ℝ}
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {j k : ℕ}
    (hjk : j ≤ k) (hk : k ≤ Nat.clog 2 n) :
    S k ⊆ S j := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj
    exact Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · exact Subset.rfl
    · exact (hS.subset k (by omega)).trans (ih (by omega) (by omega))

/-- After `j ≤ Nat.clog 2 n` rounds of successive halving on `n` arms, exactly
`⌈n / 2 ^ j⌉ = (n + 2 ^ j - 1) / 2 ^ j` arms survive. -/
theorem IsSuccessiveHalving.card_eq {n B : ℕ} {loss : Fin n → ℕ → ℝ}
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {j : ℕ}
    (hj : j ≤ Nat.clog 2 n) :
    (S j).card = (n + 2 ^ j - 1) / 2 ^ j := by
  induction j with
  | zero => simp [hS.first_eq]
  | succ j ih =>
    rw [hS.card_succ j (by omega), ih (by omega), ceilDiv_two_pow_succ]

/-- Every survivor set up to round `Nat.clog 2 n` is nonempty when `n ≥ 1`. -/
theorem IsSuccessiveHalving.nonempty {n B : ℕ} [NeZero n] {loss : Fin n → ℕ → ℝ}
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {j : ℕ}
    (hj : j ≤ Nat.clog 2 n) :
    (S j).Nonempty := by
  rw [← Finset.card_pos, hS.card_eq hj]
  have hpos : 0 < n := NeZero.pos n
  by_contra h
  have hle : (n + 2 ^ j - 1) / 2 ^ j ≤ 0 := Nat.le_of_not_lt h
  rw [ceilDiv_le_iff (by positivity), mul_zero] at hle
  omega

/-- After `Nat.clog 2 n` rounds on `n ≥ 1` arms, exactly one arm remains. -/
theorem IsSuccessiveHalving.card_clog_eq_one {n B : ℕ} [NeZero n] {loss : Fin n → ℕ → ℝ}
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) :
    (S (Nat.clog 2 n)).card = 1 := by
  rw [hS.card_eq le_rfl]
  have hle : (n + 2 ^ Nat.clog 2 n - 1) / 2 ^ Nat.clog 2 n ≤ 1 := by
    rw [ceilDiv_le_iff (by positivity), mul_one]
    exact Nat.le_pow_clog one_lt_two n
  have hpos : 0 < (n + 2 ^ Nat.clog 2 n - 1) / 2 ^ Nat.clog 2 n := by
    rw [← hS.card_eq le_rfl, Finset.card_pos]
    exact hS.nonempty le_rfl
  omega

/-- After `Nat.clog 2 n` rounds on `n ≥ 1` arms, the final survivor set is a singleton. -/
theorem IsSuccessiveHalving.exists_eq_singleton_clog {n B : ℕ} [NeZero n]
    {loss : Fin n → ℕ → ℝ} {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) :
    ∃ i, S (Nat.clog 2 n) = {i} :=
  Finset.card_eq_one.1 hS.card_clog_eq_one

private theorem exists_subset_card_bottom {n : ℕ} (A : Finset (Fin n)) (f : Fin n → ℝ)
    {k : ℕ} (hk : k ≤ A.card) :
    ∃ T ⊆ A, T.card = k ∧ ∀ a ∈ T, ∀ b ∈ A \ T, f a ≤ f b := by
  induction k with
  | zero => exact ⟨∅, empty_subset A, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨T, hTA, hTcard, hTbot⟩ := ih (by omega)
    have hsdiff : (A \ T).Nonempty := by
      rw [← Finset.card_pos, card_sdiff_of_subset hTA]
      omega
    obtain ⟨x, hx, hxmin⟩ := Finset.exists_min_image (A \ T) f hsdiff
    have hxA : x ∈ A := (mem_sdiff.1 hx).left
    have hxT : x ∉ T := (mem_sdiff.1 hx).right
    refine ⟨insert x T, insert_subset hxA hTA, by rw [card_insert_of_notMem hxT, hTcard], ?_⟩
    intro a ha b hb
    have hbAT : b ∈ A \ T := mem_sdiff.2
      ⟨(mem_sdiff.1 hb).left, fun h ↦ (mem_sdiff.1 hb).right (mem_insert_of_mem h)⟩
    rcases mem_insert.1 ha with rfl | haT
    · exact hxmin b hbAT
    · exact hTbot a haT b hbAT

/-- For every loss table `loss` and budget `B`, there exists a sequence of surviving sets
satisfying `IsSuccessiveHalving loss B S`. -/
theorem exists_isSuccessiveHalving {n : ℕ} (loss : Fin n → ℕ → ℝ) (B : ℕ) :
    ∃ S, IsSuccessiveHalving loss B S := by
  have hstep : ∀ A : Finset (Fin n), ∃ T ⊆ A, T.card = (A.card + 1) / 2 ∧
      ∀ a ∈ T, ∀ b ∈ A \ T,
        loss a (B / (A.card * Nat.clog 2 n)) ≤ loss b (B / (A.card * Nat.clog 2 n)) := fun A ↦
    exists_subset_card_bottom A (fun i ↦ loss i (B / (A.card * Nat.clog 2 n))) (by omega)
  let step : Finset (Fin n) → Finset (Fin n) := fun A ↦ Classical.choose (hstep A)
  have hspec (A : Finset (Fin n)) := Classical.choose_spec (hstep A)
  let S : ℕ → Finset (Fin n) := Nat.rec univ (fun _ A ↦ step A)
  refine ⟨S, rfl, fun j _ ↦ (hspec (S j)).left, fun j _ ↦ (hspec (S j)).right.left,
    fun j _ ↦ (hspec (S j)).right.right⟩

/-! ### Deterministic accuracy guarantee -/

private theorem exists_step_of_init_of_not_last {P : ℕ → Prop} {L : ℕ}
    (h0 : P 0) (hL : ¬ P L) :
    ∃ j < L, P j ∧ ¬ P (j + 1) := by
  induction L with
  | zero => exact (hL h0).elim
  | succ L ih =>
    by_cases hPL : P L
    · exact ⟨L, Nat.lt_succ_self L, hPL, hL⟩
    · obtain ⟨j, hjL, hPj, hPsucc⟩ := ih hPL
      exact ⟨j, Nat.lt_succ_of_lt hjL, hPj, hPsucc⟩

private theorem card_ge_two_of_mem_sdiff {n B : ℕ} {loss : Fin n → ℕ → ℝ}
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {j : ℕ}
    (hj : j < Nat.clog 2 n) {g : Fin n} (hg : g ∈ S j \ S (j + 1)) :
    2 ≤ (S j).card := by
  have hgS : g ∈ S j := (mem_sdiff.1 hg).left
  have hgn : g ∉ S (j + 1) := (mem_sdiff.1 hg).right
  have hpos : 0 < (S j).card := Finset.card_pos.2 ⟨g, hgS⟩
  by_contra hlt
  have hcard1 : (S j).card = 1 := by omega
  have hsucc1 : (S (j + 1)).card = 1 := by rw [hS.card_succ j hj, hcard1]
  have heq : S (j + 1) = S j :=
    Finset.eq_of_subset_of_card_le (hS.subset j hj) (by omega)
  exact hgn (heq ▸ hgS)

private theorem exists_late_mem_succ {n B : ℕ} [NeZero n] {loss : Fin n → ℕ → ℝ}
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {j : ℕ}
    (hj : j < Nat.clog 2 n) (h0 : (0 : Fin n) ∉ S (j + 1)) (hm : 2 ≤ (S j).card) :
    ∃ k ∈ S (j + 1), k ≠ 0 ∧ (S j).card ≤ 2 * ((k : ℕ) + 1) := by
  by_contra hall
  push Not at hall
  have hmaps : Set.MapsTo (fun a : Fin n ↦ (a : ℕ)) (S (j + 1) : Set (Fin n))
      (Finset.Ico 1 (((S j).card + 1) / 2) : Set ℕ) := by
    intro a ha
    have ha0 : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
    have hlt : 2 * ((a : ℕ) + 1) < (S j).card := hall a ha ha0
    have ha_pos : 1 ≤ (a : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
    have ha_lt : (a : ℕ) < ((S j).card + 1) / 2 := by omega
    exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨ha_pos, ha_lt⟩)
  have hcard : (S (j + 1)).card ≤ (Finset.Ico 1 (((S j).card + 1) / 2)).card :=
    Finset.card_le_card_of_injOn (fun a : Fin n ↦ (a : ℕ)) hmaps
      (fun _ _ _ _ h ↦ Fin.ext h)
  rw [Nat.card_Ico, hS.card_succ j hj] at hcard
  omega

private theorem limit_sub_le_two_mul_gamma {n : ℕ} {loss : Fin n → ℕ → ℝ} {ν : Fin n → ℝ}
    {γ : ℕ → ℝ} (hdev : ∀ i t, |loss i t - ν i| ≤ γ t) {a g : Fin n} {r : ℕ}
    (hloss : loss a r ≤ loss g r) :
    ν a - ν g ≤ 2 * γ r := by
  have ha := (abs_sub_le_iff.1 (hdev a r)).right
  have hg := (abs_sub_le_iff.1 (hdev g r)).left
  linarith

private theorem envelopeInv_le_resource {n B j : ℕ} [NeZero n]
    {S : ℕ → Finset (Fin n)} {f : Fin n → ℕ}
    (hj : j < Nat.clog 2 n) (hm : 2 ≤ (S j).card)
    (hB : 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦ ((i : ℕ) + 1) * f i) ≤ B)
    {k : Fin n} (hk0 : k ≠ 0) (hkm : (S j).card ≤ 2 * ((k : ℕ) + 1)) :
    f k ≤ B / ((S j).card * Nat.clog 2 n) := by
  have hL : 0 < Nat.clog 2 n := Nat.pos_of_ne_zero (by omega)
  have hsup : ((k : ℕ) + 1) * f k ≤
      (univ.erase 0).sup (fun i : Fin n ↦ ((i : ℕ) + 1) * f i) :=
    Finset.le_sup (f := fun i : Fin n ↦ ((i : ℕ) + 1) * f i) (mem_erase.2 ⟨hk0, mem_univ k⟩)
  have hmul : (S j).card * Nat.clog 2 n * f k ≤ B := calc
    (S j).card * Nat.clog 2 n * f k
        ≤ 2 * ((k : ℕ) + 1) * Nat.clog 2 n * f k := by
          gcongr
    _ = 2 * Nat.clog 2 n * (((k : ℕ) + 1) * f k) := by ring
    _ ≤ 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦ ((i : ℕ) + 1) * f i) :=
          Nat.mul_le_mul_left _ hsup
    _ ≤ B := hB
  exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hL)).2 (by rwa [mul_comm])

/-- **Tight deterministic guarantee of successive halving.** Let `γ` be an antitone deviation
envelope for `loss` around `ν`, and let `ε ≥ 0`. Suppose every arm `i` with `ν 0 < ν i` has
some resource `t` where `γ t < max (ε / 4) ((ν i - ν 0) / 2)`, and the budget satisfies the exact
integer-division threshold
`2 * L * max_{i ≠ 0} (i + 1) * envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2)) ≤ B`
with `L = Nat.clog 2 n`. Then every arm `i ∈ S L` satisfies `ν i - ν 0 ≤ ε / 2`. -/
theorem IsSuccessiveHalving.limit_sub_le {n : ℕ} [NeZero n] {loss : Fin n → ℕ → ℝ}
    {ν : Fin n → ℝ} {γ : ℕ → ℝ} (hγ : Antitone γ)
    (hdev : ∀ i t, |loss i t - ν i| ≤ γ t) {ε : ℝ} (hε : 0 ≤ ε)
    (hγ_lt : ∀ i : Fin n, ν 0 < ν i → ∃ t, γ t < max (ε / 4) ((ν i - ν 0) / 2))
    {B : ℕ} (hB : 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦
      ((i : ℕ) + 1) * envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2))) ≤ B)
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {i : Fin n}
    (hi : i ∈ S (Nat.clog 2 n)) :
    ν i - ν 0 ≤ ε / 2 := by
  by_cases hlast : ∃ g ∈ S (Nat.clog 2 n), ν g ≤ ν 0
  · obtain ⟨g, hg, hνg⟩ := hlast
    obtain ⟨u, hu⟩ := hS.exists_eq_singleton_clog
    rw [hu, mem_singleton] at hi hg
    subst hi; subst hg
    linarith
  · have hinit : ∃ g ∈ S 0, ν g ≤ ν 0 := ⟨0, by simp [hS.first_eq], le_rfl⟩
    obtain ⟨j, hjL, ⟨g, hgS, hνg⟩, hnext⟩ :=
      exists_step_of_init_of_not_last (P := fun j ↦ ∃ g ∈ S j, ν g ≤ ν 0) hinit hlast
    push Not at hnext
    have hg : g ∈ S j \ S (j + 1) := mem_sdiff.2 ⟨hgS, fun h ↦ not_lt.2 hνg (hnext g h)⟩
    have h0 : (0 : Fin n) ∉ S (j + 1) := fun h ↦ (lt_irrefl (ν 0)) (hnext 0 h)
    have hm : 2 ≤ (S j).card := card_ge_two_of_mem_sdiff hS hjL hg
    obtain ⟨k, hkS, hk0, hkm⟩ := exists_late_mem_succ hS hjL h0 hm
    have hτ : envelopeInv γ (max (ε / 4) ((ν k - ν 0) / 2)) ≤
        B / ((S j).card * Nat.clog 2 n) :=
      envelopeInv_le_resource hjL hm hB hk0 hkm
    have hγr : γ (B / ((S j).card * Nat.clog 2 n)) < max (ε / 4) ((ν k - ν 0) / 2) :=
      apply_lt_of_envelopeInv_le hγ (hγ_lt k (hnext k hkS)) hτ
    rcases le_total (ε / 4) ((ν k - ν 0) / 2) with hmax | hmax
    · rw [max_eq_right hmax] at hγr
      have hdiff := limit_sub_le_two_mul_gamma hdev (hS.bottom j hjL k hkS g hg)
      linarith
    · rw [max_eq_left hmax] at hγr
      have hi' : i ∈ S (j + 1) := hS.subset_of_le (Nat.succ_le_of_lt hjL) le_rfl hi
      have hdiff := limit_sub_le_two_mul_gamma hdev (hS.bottom j hjL i hi' g hg)
      linarith

/-- **Exact best-arm identification (`ε = 0`) by successive halving.** Under an antitone envelope
`γ` tending to `0`, if `2 * L * max_{i ≠ 0} (i + 1) * envelopeInv γ ((ν i - ν 0) / 2) ≤ B`, then
every arm `i ∈ S L` satisfies `ν i ≤ ν 0`. -/
theorem IsSuccessiveHalving.limit_le_zero {n : ℕ} [NeZero n] {loss : Fin n → ℕ → ℝ}
    {ν : Fin n → ℝ} {γ : ℕ → ℝ} (hγ : Antitone γ) (hγ0 : Tendsto γ atTop (𝓝 0))
    (hdev : ∀ i t, |loss i t - ν i| ≤ γ t)
    {B : ℕ} (hB : 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦
      ((i : ℕ) + 1) * envelopeInv γ ((ν i - ν 0) / 2)) ≤ B)
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {i : Fin n}
    (hi : i ∈ S (Nat.clog 2 n)) :
    ν i ≤ ν 0 := by
  have hnonneg : ∀ t, 0 ≤ γ t := fun t ↦ (abs_nonneg _).trans (hdev 0 t)
  have hB' : 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦
      ((i : ℕ) + 1) * envelopeInv γ (max ((0 : ℝ) / 4) ((ν i - ν 0) / 2))) ≤ B := by
    refine le_trans (Nat.mul_le_mul_left _ (Finset.sup_mono_fun fun k _ ↦ ?_)) hB
    by_cases hk : ν 0 ≤ ν k
    · have hmax : max ((0 : ℝ) / 4) ((ν k - ν 0) / 2) = (ν k - ν 0) / 2 := by
        rw [zero_div, max_eq_right (by linarith)]
      rw [hmax]
    · have h1 : envelopeInv γ (max ((0 : ℝ) / 4) ((ν k - ν 0) / 2)) = 0 :=
        envelopeInv_eq_zero_of_forall_le fun t ↦ by
          rw [zero_div, max_eq_left (by linarith)]
          exact hnonneg t
      rw [h1, mul_zero]
      exact Nat.zero_le _
  have hlt : ∀ k : Fin n, ν 0 < ν k → ∃ t, γ t < max ((0 : ℝ) / 4) ((ν k - ν 0) / 2) :=
    fun k hk ↦ exists_lt_of_tendsto_zero hγ0 (lt_max_of_lt_right (by linarith))
  have hres := hS.limit_sub_le hγ hdev le_rfl hlt hB' hi
  linarith

/-- **Deterministic guarantee of successive halving.** For loss sequences converging to limits `ν`
at the rate of an antitone envelope `γ` tending to `0`, if `ε > 0` and the budget `B` exceeds
`2 * L * max_{i ≠ 0} (i + 1) * (1 + envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2)))` with
`L = Nat.clog 2 n`, then every arm `i` of `S L` satisfies `ν i - ν 0 ≤ ε / 2`. No order of the
arms is assumed; listed in increasing order of limit, arm `0` is a best arm. -/
theorem limit_sub_le_of_isSuccessiveHalving {n : ℕ} [NeZero n] {loss : Fin n → ℕ → ℝ}
    {ν : Fin n → ℝ} {γ : ℕ → ℝ} (hγ : Antitone γ)
    (hγ0 : Tendsto γ atTop (𝓝 0)) (hdev : ∀ i t, |loss i t - ν i| ≤ γ t) {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} (hB : 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦
      ((i : ℕ) + 1) * (1 + envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2)))) < B)
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S) {i : Fin n}
    (hi : i ∈ S (Nat.clog 2 n)) :
    ν i - ν 0 ≤ ε / 2 := by
  have hB' : 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦
      ((i : ℕ) + 1) * envelopeInv γ (max (ε / 4) ((ν i - ν 0) / 2))) ≤ B := by
    refine le_trans (Nat.mul_le_mul_left _ (Finset.sup_mono_fun fun k _ ↦ ?_)) hB.le
    exact Nat.mul_le_mul_left _ (Nat.le_add_left _ 1)
  have hlt : ∀ k : Fin n, ν 0 < ν k → ∃ t, γ t < max (ε / 4) ((ν k - ν 0) / 2) :=
    fun _ _ ↦ exists_lt_of_tendsto_zero hγ0 (lt_max_of_lt_left (by linarith))
  exact hS.limit_sub_le hγ hdev hε.le hlt hB' hi

/-! ### Concrete checks and sharpness examples -/

section Examples

/-- Check: `⌈|S j| / 2⌉` produces the cardinality sequences `3 → 2 → 1` and `5 → 3 → 2 → 1`. -/
example {B : ℕ} {loss₃ : Fin 3 → ℕ → ℝ} {S₃ : ℕ → Finset (Fin 3)}
    (h₃ : IsSuccessiveHalving loss₃ B S₃) {loss₅ : Fin 5 → ℕ → ℝ} {S₅ : ℕ → Finset (Fin 5)}
    (h₅ : IsSuccessiveHalving loss₅ B S₅) :
    ((S₃ 0).card = 3 ∧ (S₃ 1).card = 2 ∧ (S₃ 2).card = 1) ∧
      ((S₅ 0).card = 5 ∧ (S₅ 1).card = 3 ∧ (S₅ 2).card = 2 ∧ (S₅ 3).card = 1) := by
  have hc3 : Nat.clog 2 3 = 2 := by decide
  have hc5 : Nat.clog 2 5 = 3 := by decide
  refine ⟨⟨h₃.card_eq (by omega), h₃.card_eq (by omega), h₃.card_eq (by omega)⟩,
    ⟨h₅.card_eq (by omega), h₅.card_eq (by omega), h₅.card_eq (by omega), h₅.card_eq (by omega)⟩⟩

/-- Check (`n = 1` boundary case): `Nat.clog 2 1 = 0`, the budget threshold is `0`, and arm `0`
survives with `ν 0 - ν 0 ≤ ε / 2` for every `ε ≥ 0` and every `B : ℕ`. -/
example (loss : Fin 1 → ℕ → ℝ) (ν : Fin 1 → ℝ) (B : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    {S : ℕ → Finset (Fin 1)} (hS : IsSuccessiveHalving loss B S) {i : Fin 1}
    (hi : i ∈ S (Nat.clog 2 1)) :
    Nat.clog 2 1 = 0 ∧ S (Nat.clog 2 1) = {0} ∧ ν i - ν 0 ≤ ε / 2 := by
  have hc : Nat.clog 2 1 = 0 := by decide
  have hS0 : S 0 = {0} := by
    rw [hS.first_eq]
    ext x
    simp [Fin.eq_zero x]
  refine ⟨hc, by simpa [hc] using hS0, ?_⟩
  rw [hc, hS0, mem_singleton] at hi
  subst hi
  linarith

private lemma envelopeInv_step_five :
    envelopeInv (fun t : ℕ ↦ if t < 5 then (1 / 2 : ℝ) else 0)
      (max ((1 : ℝ) / 4) (((1 : Fin 2) - (0 : Fin 2) : ℝ) / 2)) = 5 := by
  have hval : max ((1 : ℝ) / 4) (((1 : Fin 2) - (0 : Fin 2) : ℝ) / 2) = 1 / 2 := by norm_num
  rw [hval]
  refine le_antisymm (envelopeInv_le_of_lt (by norm_num)) ?_
  by_contra hlt
  have hlt5 : envelopeInv (fun t : ℕ ↦ if t < 5 then (1 / 2 : ℝ) else 0) (1 / 2) < 5 :=
    Nat.lt_of_not_ge hlt
  have hmem : (if envelopeInv (fun t : ℕ ↦ if t < 5 then (1 / 2 : ℝ) else 0) (1 / 2) < 5
      then (1 / 2 : ℝ) else 0) < 1 / 2 :=
    apply_envelopeInv_lt (γ := fun t : ℕ ↦ if t < 5 then (1 / 2 : ℝ) else 0) (y := 1 / 2)
      ⟨5, by norm_num⟩
  simp only [hlt5, ↓reduceIte, lt_self_iff_false] at hmem

/-- Sharpness check (tie-breaking repair): for `n = 2`, `ν = (0, 1)`, losses equal to `1 / 2` for
`t < 5` and equal to `ν i` for `t ≥ 5`, and `ε = 1`, the non-strict inverse gives threshold `4`
and fails at `B = 5` under worst-case tie-breaking, whereas the strict inverse gives threshold `24`
and guarantees `ν i - ν 0 ≤ 1 / 2` for every `B > 24`. -/
example :
    let ν : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    let loss : Fin 2 → ℕ → ℝ := fun i t ↦ if t < 5 then 1 / 2 else ν i
    let γ : ℕ → ℝ := fun t ↦ if t < 5 then 1 / 2 else 0
    (2 * Nat.clog 2 2 * (univ.erase 0).sup (fun i : Fin 2 ↦
        ((i : ℕ) + 1) * (1 + sInf {t | γ t ≤ max ((1 : ℝ) / 4) ((ν i - ν 0) / 2)})) = 4) ∧
      (2 * Nat.clog 2 2 * (univ.erase 0).sup (fun i : Fin 2 ↦
        ((i : ℕ) + 1) * (1 + envelopeInv γ (max ((1 : ℝ) / 4) ((ν i - ν 0) / 2)))) = 24) ∧
      (∃ S, IsSuccessiveHalving loss 5 S ∧ (1 : Fin 2) ∈ S (Nat.clog 2 2) ∧
        ¬ (ν 1 - ν 0 ≤ (1 : ℝ) / 2)) ∧
      (∀ B > 24, ∀ S, IsSuccessiveHalving loss B S → ∀ i ∈ S (Nat.clog 2 2),
        ν i - ν 0 ≤ (1 : ℝ) / 2) := by
  intro ν loss γ
  have hc : Nat.clog 2 2 = 1 := by decide
  have herase : (univ.erase (0 : Fin 2)) = {1} := by decide
  have hns : sInf {t | γ t ≤ max ((1 : ℝ) / 4) ((ν 1 - ν 0) / 2)} = 0 :=
    Nat.eq_zero_of_le_zero (Nat.sInf_le (by simp [γ, ν]))
  have hstrict : envelopeInv γ (max ((1 : ℝ) / 4) ((ν 1 - ν 0) / 2)) = 5 := by
    simpa [γ, ν] using envelopeInv_step_five
  refine ⟨by rw [hc, herase, Finset.sup_singleton, hns]; decide,
    by rw [hc, herase, Finset.sup_singleton, hstrict]; decide, ?_, ?_⟩
  · refine ⟨fun j ↦ if j = 0 then univ else {1}, ⟨rfl, ?_, ?_, ?_⟩,
      by simp [hc], by simp [ν]; norm_num⟩
    · intro j hj; have hj0 : j = 0 := by omega
      subst hj0; simp
    · intro j hj; have hj0 : j = 0 := by omega
      subst hj0; simp
    · intro j hj a ha b hb; have hj0 : j = 0 := by omega
      subst hj0; simp [hc, loss]
  · intro B hB S hS i hi
    have hγ : Antitone γ := fun s t hst ↦ by
      dsimp only [γ]; split_ifs <;> linarith
    have hγ0 : Tendsto γ atTop (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨5, fun t ht ↦ by simp [γ, not_lt.2 ht]⟩)
    have hdev : ∀ k t, |loss k t - ν k| ≤ γ t := fun k t ↦ by
      fin_cases k <;> dsimp only [loss, ν, γ] <;> split_ifs <;> norm_num
    refine limit_sub_le_of_isSuccessiveHalving hγ hγ0 hdev one_pos ?_ hS hi
    rwa [hc, herase, Finset.sup_singleton, hstrict]

/-- Sharpness check (necessity of `γ → 0` / strict crossing): with constant `γ ≡ 1`, `n = 2`,
`ν = (0, 1)`, `loss 0 ≡ 1`, `loss 1 ≡ 0`, and `ε = 1`, all other hypotheses hold with threshold
`4 < 5`, yet arm `1` survives at `B = 5` with `ν 1 - ν 0 = 1 > 1 / 2`. -/
example :
    let ν : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    let loss : Fin 2 → ℕ → ℝ := fun i _ ↦ if i = 0 then 1 else 0
    let γ : ℕ → ℝ := fun _ ↦ 1
    Antitone γ ∧ (∀ i t, |loss i t - ν i| ≤ γ t) ∧
      (2 * Nat.clog 2 2 * (univ.erase 0).sup (fun i : Fin 2 ↦
        ((i : ℕ) + 1) * (1 + envelopeInv γ (max ((1 : ℝ) / 4) ((ν i - ν 0) / 2)))) < 5) ∧
      ∃ S, IsSuccessiveHalving loss 5 S ∧ (1 : Fin 2) ∈ S (Nat.clog 2 2) ∧
        ¬ (ν 1 - ν 0 ≤ (1 : ℝ) / 2) := by
  intro ν loss γ
  have hc : Nat.clog 2 2 = 1 := by decide
  have herase : (univ.erase (0 : Fin 2)) = {1} := by decide
  have hinv : envelopeInv γ (max ((1 : ℝ) / 4) ((ν 1 - ν 0) / 2)) = 0 :=
    envelopeInv_eq_zero_of_forall_le fun _ ↦ by simp [γ, ν]; norm_num
  refine ⟨fun _ _ _ ↦ le_rfl, fun i _ ↦ by fin_cases i <;> norm_num [loss, ν, γ],
    by rw [hc, herase, Finset.sup_singleton, hinv]; decide,
    fun j ↦ if j = 0 then univ else {1}, ⟨rfl, ?_, ?_, ?_⟩, by simp [hc], by simp [ν]; norm_num⟩
  · intro j hj; have hj0 : j = 0 := by omega
    subst hj0; simp
  · intro j hj; have hj0 : j = 0 := by omega
    subst hj0; simp
  · intro j hj a ha b hb; have hj0 : j = 0 := by omega
    subst hj0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mem_singleton] at ha
    subst ha
    have hb0 : b = 0 := by fin_cases b <;> simp_all
    subst hb0
    norm_num [loss]

/-- Sharpness check (necessity of `Antitone γ`): when `γ` drops to `0` at `t = 0` and again for
`t ≥ 5`, `γ` tends to `0` and `envelopeInv γ y = 0` for all `y > 0`, yet `γ 2 = 1` allows arm `1`
to beat arm `0` at `B = 5 > 4`. -/
example :
    let ν : Fin 2 → ℝ := fun i ↦ (i : ℝ)
    let γ : ℕ → ℝ := fun t ↦ if t = 0 ∨ 5 ≤ t then 0 else 1
    let loss : Fin 2 → ℕ → ℝ := fun i t ↦ if t = 0 ∨ 5 ≤ t then ν i else if i = 0 then 1 else 0
    Tendsto γ atTop (𝓝 0) ∧ (∀ i t, |loss i t - ν i| ≤ γ t) ∧
      (2 * Nat.clog 2 2 * (univ.erase 0).sup (fun i : Fin 2 ↦
        ((i : ℕ) + 1) * (1 + envelopeInv γ (max ((1 : ℝ) / 4) ((ν i - ν 0) / 2)))) < 5) ∧
      ∃ S, IsSuccessiveHalving loss 5 S ∧ (1 : Fin 2) ∈ S (Nat.clog 2 2) ∧
        ¬ (ν 1 - ν 0 ≤ (1 : ℝ) / 2) := by
  intro ν γ loss
  have hc : Nat.clog 2 2 = 1 := by decide
  have herase : (univ.erase (0 : Fin 2)) = {1} := by decide
  have hinv : envelopeInv γ (max ((1 : ℝ) / 4) ((ν 1 - ν 0) / 2)) = 0 :=
    Nat.eq_zero_of_le_zero (envelopeInv_le_of_lt (by simp [γ, ν]))
  refine ⟨tendsto_const_nhds.congr' (eventually_atTop.2 ⟨5, fun t ht ↦ by simp [γ, ht]⟩),
    fun i t ↦ by fin_cases i <;> dsimp only [loss, ν, γ] <;> split_ifs <;> norm_num,
    by rw [hc, herase, Finset.sup_singleton, hinv]; decide,
    fun j ↦ if j = 0 then univ else {1}, ⟨rfl, ?_, ?_, ?_⟩, by simp [hc], by simp [ν]; norm_num⟩
  · intro j hj; have hj0 : j = 0 := by omega
    subst hj0; simp
  · intro j hj; have hj0 : j = 0 := by omega
    subst hj0; simp
  · intro j hj a ha b hb; have hj0 : j = 0 := by omega
    subst hj0
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mem_singleton] at ha
    subst ha
    have hb0 : b = 0 := by fin_cases b <;> simp_all
    subst hb0
    norm_num [hc, loss]

/-- Learning-curve example: for `loss i t = ν i + 1 / (t + 1)`, the envelope `γ t = 1 / (t + 1)`
yields the explicit floor threshold `⌊1 / max (ε / 4) ((ν i - ν 0) / 2)⌋₊`. -/
example {n : ℕ} [NeZero n] (ν : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) {B : ℕ}
    (hB : 2 * Nat.clog 2 n * (univ.erase 0).sup (fun i : Fin n ↦
      ((i : ℕ) + 1) * (1 + ⌊1 / max (ε / 4) ((ν i - ν 0) / 2)⌋₊)) < B)
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving (fun i t ↦ ν i + 1 / ((t : ℝ) + 1)) B S)
    {i : Fin n} (hi : i ∈ S (Nat.clog 2 n)) :
    ν i - ν 0 ≤ ε / 2 := by
  have hγ : Antitone (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) := fun s t hst ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hst 1)
  have hγ0 : Tendsto (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ Eventually.of_forall fun t ↦ ha.trans (by positivity), fun b hb ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
    refine eventually_atTop.2 ⟨N, fun t ht ↦ ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hlt : 1 / b < (t : ℝ) + 1 := by
      have : (N : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt hb
    rwa [mul_one_div_cancel hb.ne'] at hmul
  have hdev : ∀ (k : Fin n) (t : ℕ), |ν k + 1 / ((t : ℝ) + 1) - ν k| ≤ 1 / ((t : ℝ) + 1) :=
    fun k t ↦ by
      rw [add_sub_cancel_left, abs_of_pos (by positivity)]
  have heq : (univ.erase 0).sup (fun k : Fin n ↦
      ((k : ℕ) + 1) * (1 + envelopeInv (fun t : ℕ ↦ 1 / ((t : ℝ) + 1))
        (max (ε / 4) ((ν k - ν 0) / 2)))) =
      (univ.erase 0).sup (fun k : Fin n ↦
        ((k : ℕ) + 1) * (1 + ⌊1 / max (ε / 4) ((ν k - ν 0) / 2)⌋₊)) := by
    refine Finset.sup_congr rfl fun k _ ↦ ?_
    rw [envelopeInv_one_div_add_one]
  exact limit_sub_le_of_isSuccessiveHalving hγ hγ0 hdev hε (by rwa [heq]) hS hi

/-- Sharpness check (non-necessity of `γ → 0` when `∃ t, γ t < ε / 4`): with constant
`γ ≡ 1 / 8` and `ε = 1`, `γ` does not tend to `0`, yet `IsSuccessiveHalving.limit_sub_le`
guarantees `ν i - ν 0 ≤ 1 / 2` for every budget `B` (even `B = 0`). -/
example {n B : ℕ} [NeZero n] {loss : Fin n → ℕ → ℝ} {ν : Fin n → ℝ}
    (hdev : ∀ i t, |loss i t - ν i| ≤ (1 / 8 : ℝ))
    {S : ℕ → Finset (Fin n)} (hS : IsSuccessiveHalving loss B S)
    {i : Fin n} (hi : i ∈ S (Nat.clog 2 n)) :
    ν i - ν 0 ≤ (1 : ℝ) / 2 := by
  have hinv : ∀ k : Fin n,
      envelopeInv (fun _ ↦ (1 / 8 : ℝ)) (max ((1 : ℝ) / 4) ((ν k - ν 0) / 2)) = 0 := fun k ↦
    Nat.eq_zero_of_le_zero
      (envelopeInv_le_of_lt (lt_max_of_lt_left (by norm_num : (1 / 8 : ℝ) < 1 / 4)))
  refine hS.limit_sub_le (γ := fun _ ↦ (1 / 8 : ℝ)) (fun _ _ _ ↦ le_rfl) hdev zero_le_one
    (fun _ _ ↦ ⟨0, lt_max_of_lt_left (by norm_num)⟩) ?_ hi
  have hsup : (univ.erase 0).sup (fun k : Fin n ↦
      ((k : ℕ) + 1) * envelopeInv (fun _ ↦ (1 / 8 : ℝ))
        (max ((1 : ℝ) / 4) ((ν k - ν 0) / 2))) = 0 :=
    Nat.eq_zero_of_le_zero (Finset.sup_le fun k _ ↦ by rw [hinv k, mul_zero])
  rw [hsup, mul_zero]
  exact Nat.zero_le B

end Examples

end TauCeti.Bandit
