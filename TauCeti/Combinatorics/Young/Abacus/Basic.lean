/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RimHook
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.CardIntervalMod
import TauCeti.Data.Finset.Card
import TauCeti.Data.Finset.Range

/-!
# The abacus and cores of Young diagrams

With `r` at least the number of rows of `μ`, the occupied positions `μ.betaSet r` on the
abacus determine `μ`. For `0 < p`, removing a rim hook of size `p` is equivalent to sliding
one bead from `x + p` to a gap at `x`, the preceding level on the same runner. Thus removal
preserves the bead counts on the runners. When no further removal is possible each runner
is packed starting at level zero, so these counts determine the final diagram, the `p`-core.
For `p = 0` there are no moves and the core is the starting diagram. Each removal takes away
`p` cells, so the number of removals on the way to the core, the `p`-**weight**
`YoungDiagram.weight p μ`, is determined by the sizes of `μ` and of its core.

## Main results

* `YoungDiagram.terminal_iff_runnerLevels_eq_range`: terminal diagrams have exactly the
  packed displays.
* `YoungDiagram.IsCoreOf.runnerLevels_eq_range`: the packed abacus of a core.
* `YoungDiagram.existsUnique_core`: existence and uniqueness of the terminal diagram
  `YoungDiagram.core`.
* `YoungDiagram.core_eq_iff_card_runnerLevels_eq`: the runner-count criterion for equal cores.
* `YoungDiagram.core_eq_self_iff`: the diagrams that are their own cores are the terminal ones.
* `YoungDiagram.card_eq_card_core_add_mul_weight`: a diagram has `p` times its `p`-weight
  `YoungDiagram.weight p μ` more cells than its `p`-core.
* `YoungDiagram.RemovesHook.weight_eq_add_one`: each removal lowers the weight by one.
* `YoungDiagram.exists_core_eq_and_card_eq_iff`: the `p`-cores of the diagrams of size `n` are
  the `p`-cores `κ` with `|κ| ≤ n` and `p ∣ n - |κ|`.

The abacus description follows James and Kerber, *The Representation Theory of the Symmetric
Group*, §2.7. The positions are the unbounded analogue of `YoungDiagram.rectBetaSet` in
`TauCeti.Combinatorics.Young.Rect.Partitions`.
-/

public section

namespace YoungDiagram

open Finset Relation

variable {μ ν κ : YoungDiagram} {r p x n : ℕ}

/-- The levels occupied on runner `i` of the `p`-runner abacus with `r` beads. -/
def runnerLevels (μ : YoungDiagram) (r : ℕ) (i : Fin p) : Finset ℕ :=
  ((μ.betaSet r).filter fun x ↦ x % p = i).image (· / p)

/-- Level `x` of runner `i` is position `i + p * x` on the abacus. -/
@[simp] theorem mem_runnerLevels {i : Fin p} :
    x ∈ μ.runnerLevels r i ↔ i.val + p * x ∈ μ.betaSet r := by
  simp only [runnerLevels, mem_image, mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, hi⟩, rfl⟩
    rwa [← hi, Nat.mod_add_div]
  · intro hx
    obtain ⟨hdiv, hmod⟩ := (Nat.div_mod_unique (d := x) (Nat.zero_lt_of_lt i.isLt)).mpr
      ⟨rfl, i.isLt⟩
    exact ⟨_, ⟨hx, hmod⟩, hdiv⟩

/-- On adding one bead, each runner except the last shifts to the next runner at the same levels. -/
theorem runnerLevels_add_one_succ (hμ : μ.colLen 0 ≤ r) (i : Fin p) :
    μ.runnerLevels (r + 1) i.succ = μ.runnerLevels r i.castSucc := by
  ext x
  simp only [mem_runnerLevels, betaSet_add hμ, mem_union, mem_range, mem_image, Fin.val_succ,
    Fin.val_castSucc]
  have hpos : i.val + 1 + (p + 1) * x = (i.val + (p + 1) * x) + 1 := by omega
  rw [hpos]
  simp

/-- On adding one bead, the last runner moves to runner zero, with its levels shifted up by one
and a new bead at level zero. -/
theorem runnerLevels_add_one_zero (hμ : μ.colLen 0 ≤ r) :
    μ.runnerLevels (r + 1) (0 : Fin (p + 1)) =
      insert 0 ((μ.runnerLevels r (Fin.last p)).image (· + 1)) := by
  ext x
  cases x with
  | zero => simp [mem_runnerLevels, betaSet_add hμ]
  | succ x =>
    simp only [mem_runnerLevels, betaSet_add hμ, mem_union, mem_range, mem_insert, mem_image,
      Fin.val_zero, Fin.val_last, zero_add]
    have hpos : (p + 1) * (x + 1) = (p + (p + 1) * x) + 1 := by
      rw [Nat.mul_succ]
      omega
    rw [hpos]
    simp

/-- Adding `p * k` beads shifts levels on each runner by `k` and fills the first `k` levels. -/
theorem runnerLevels_add_mul (hμ : μ.colLen 0 ≤ r) (k : ℕ) (i : Fin p) :
    μ.runnerLevels (r + p * k) i = range k ∪ (μ.runnerLevels r i).image (· + k) := by
  ext x
  have hlt : i.val + p * x < p * k ↔ x < k := by
    constructor
    · intro h
      by_contra! h'
      have := Nat.mul_le_mul_left p h'
      omega
    · intro h
      have := Nat.mul_le_mul_left p h
      rw [Nat.mul_succ] at this
      have := i.isLt
      omega
  by_cases hx : x < k
  · have hb := hlt.mpr hx
    simp [mem_runnerLevels, betaSet_add hμ, hx, hb]
  · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hx)
    have hpos : i.val + p * (k + y) = (i.val + p * y) + p * k := by
      rw [Nat.mul_add]
      ac_rfl
    simp only [mem_runnerLevels, betaSet_add hμ, mem_union, mem_range, hx, false_or,
      mem_image, hpos, Nat.add_right_cancel_iff]
    simp [Nat.add_comm k y]

/-- Padding an abacus by `p * k` beads adds `k` beads to each runner. -/
theorem card_runnerLevels_add_mul (hμ : μ.colLen 0 ≤ r) (k : ℕ) (i : Fin p) :
    (μ.runnerLevels (r + p * k) i).card = (μ.runnerLevels r i).card + k := by
  rw [runnerLevels_add_mul hμ, card_union_of_disjoint, card_range,
    card_image_of_injective _ (fun _ _ h ↦ Nat.add_right_cancel h), Nat.add_comm]
  exact disjoint_left.mpr fun x hx hy ↦ by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    exact (Nat.not_lt_of_ge (Nat.le_add_left k y)) (mem_range.mp hx)

private def runnerPosition (i : Fin p) : ℕ ↪ ℕ where
  toFun x := i.val + p * x
  inj' _ _ h := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt i.isLt) (Nat.add_left_cancel h)

private theorem runnerPosition_apply (i : Fin p) (x : ℕ) :
    runnerPosition i x = i.val + p * x := rfl

private theorem runnerPosition_eq_iff {i j : Fin p} {x y : ℕ} :
    runnerPosition i x = runnerPosition j y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    have compute (i : Fin p) (x : ℕ) :
        (i.val + p * x) / p = x ∧ (i.val + p * x) % p = i.val :=
      (Nat.div_mod_unique (Nat.zero_lt_of_lt i.isLt)).mpr ⟨rfl, i.isLt⟩
    obtain ⟨hxi, hii⟩ := compute i x
    obtain ⟨hyj, hjj⟩ := compute j y
    have h' : i.val + p * x = j.val + p * y := h
    rw [h'] at hxi hii
    exact ⟨Fin.ext (hii.symm.trans hjj), hxi.symm.trans hyj⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private def betaSetOfRunnerLevels (levels : Fin p → Finset ℕ) : Finset ℕ :=
  univ.biUnion fun i ↦ (levels i).map (runnerPosition i)

private theorem mem_betaSetOfRunnerLevels_iff (levels : Fin p → Finset ℕ) (i : Fin p) (x : ℕ) :
    i.val + p * x ∈ betaSetOfRunnerLevels levels ↔ x ∈ levels i := by
  simp only [betaSetOfRunnerLevels, mem_biUnion, mem_univ, true_and, mem_map]
  rw [← runnerPosition_apply]
  simp [runnerPosition_eq_iff]

private theorem pairwiseDisjoint_runnerPositions (levels : Fin p → Finset ℕ) :
    (↑(univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint
      fun i ↦ (levels i).map (runnerPosition i) := by
  intro i _ j _ hij
  refine disjoint_left.mpr fun b hi hj ↦ ?_
  obtain ⟨x, _, rfl⟩ := mem_map.mp hi
  obtain ⟨y, _, h⟩ := mem_map.mp hj
  exact hij (runnerPosition_eq_iff.mp h).1.symm

private theorem card_betaSetOfRunnerLevels (levels : Fin p → Finset ℕ) :
    (betaSetOfRunnerLevels levels).card = ∑ i, (levels i).card := by
  rw [betaSetOfRunnerLevels, card_biUnion (pairwiseDisjoint_runnerPositions levels)]
  simp

private theorem betaSet_eq_betaSetOfRunnerLevels (hp : 0 < p) (μ : YoungDiagram) (r : ℕ) :
    μ.betaSet r = betaSetOfRunnerLevels (μ.runnerLevels r : Fin p → Finset ℕ) := by
  ext x
  let i : Fin p := ⟨x % p, Nat.mod_lt _ hp⟩
  have hx : i.val + p * (x / p) = x := Nat.mod_add_div _ _
  rw [← hx, mem_betaSetOfRunnerLevels_iff, mem_runnerLevels]

/-- A family of levels on the runners of an abacus with `r` beads encodes a diagram
with at most `r` rows. -/
theorem exists_runnerLevels_eq (levels : Fin p → Finset ℕ) (hr : ∑ i, (levels i).card = r) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ r ∧ ∀ i, μ.runnerLevels r i = levels i := by
  let s := betaSetOfRunnerLevels levels
  have hs : s.card = r := (card_betaSetOfRunnerLevels levels).trans hr
  refine ⟨ofBetaSet s, hs ▸ colLen_zero_ofBetaSet_le s, fun i ↦ ?_⟩
  ext x
  rw [← hs, mem_runnerLevels, betaSet_ofBetaSet, mem_betaSetOfRunnerLevels_iff]

/-- Summing the bead positions is equivalent to summing their residue and level contributions
runner by runner. -/
theorem sum_betaSet_eq_sum_runnerLevels (hp : 0 < p) (μ : YoungDiagram) (r : ℕ) :
    ∑ b ∈ μ.betaSet r, b =
      ∑ i : Fin p, ((μ.runnerLevels r i).card * i.val + p * ∑ x ∈ μ.runnerLevels r i, x) := by
  rw [betaSet_eq_betaSetOfRunnerLevels hp, betaSetOfRunnerLevels,
    sum_biUnion (pairwiseDisjoint_runnerPositions _)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_map]
  simp [runnerPosition_apply, sum_add_distrib, mul_sum]

/-- For a positive number of runners, their bead counts sum to the display's bead count. -/
theorem sum_card_runnerLevels (hp : 0 < p) (μ : YoungDiagram) (r : ℕ) :
    ∑ i : Fin p, (μ.runnerLevels r i).card = r := by
  rw [← card_betaSetOfRunnerLevels, ← betaSet_eq_betaSetOfRunnerLevels hp, card_betaSet]

/-- The number of levels on a runner counts the beta-numbers of that residue. -/
theorem card_runnerLevels (μ : YoungDiagram) (r : ℕ) (i : Fin p) :
    (μ.runnerLevels r i).card = ((μ.betaSet r).filter fun x ↦ x % p = i).card := by
  rw [runnerLevels]
  apply card_image_of_injOn
  intro x hx y hy he
  exact Nat.ext_div_mod he ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- On the abacus of the empty diagram with `p ∣ r`, each runner holds `r / p` beads. -/
theorem card_runnerLevels_bot (hpr : p ∣ r) (i : Fin p) :
    ((⊥ : YoungDiagram).runnerLevels r i).card = r / p := by
  have h := Nat.count_modEq_card (b := r) (Nat.zero_lt_of_lt i.isLt) i
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_zero_of_dvd hpr] at h
  simpa [card_runnerLevels, Nat.ModEq, Nat.mod_eq_of_lt i.isLt] using h

/-- For `0 < p`, the runners together recover a diagram if `r` covers all rows of both
compared diagrams. -/
theorem eq_of_runnerLevels_eq (hp : 0 < p) (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (h : ∀ i : Fin p, μ.runnerLevels r i = ν.runnerLevels r i) : μ = ν := by
  apply eq_of_betaSet_eq hμ hν
  ext x
  simpa only [mem_runnerLevels, Nat.mod_add_div] using
    Finset.ext_iff.mp (h ⟨x % p, Nat.mod_lt _ hp⟩) (x / p)

/-- Moving a bead one level preserves the count on each runner when `r` covers every row
of the starting diagram. -/
theorem RemovesHook.card_runnerLevels_eq (h : RemovesHook p μ ν) (hμ : μ.colLen 0 ≤ r)
    (i : Fin p) : (μ.runnerLevels r i).card = (ν.runnerLevels r i).card := by
  obtain ⟨_, x, hx, hfree, he⟩ := (removesHook_iff_betaSet hμ).mp h
  have hres : x % p = i ↔ (x + p) % p = i := by rw [Nat.add_mod_right]
  rw [card_runnerLevels, card_runnerLevels, he]
  exact card_filter_insert_erase _ _ hx hfree hres

/-- The bead count on each runner is invariant throughout a sequence of removals when
`r` covers every row of the starting diagram. -/
theorem _root_.Relation.ReflTransGen.card_runnerLevels_eq_of_removesHook
    (h : ReflTransGen (RemovesHook p) μ κ) (hμ : μ.colLen 0 ≤ r) (i : Fin p) :
    (κ.runnerLevels r i).card = (μ.runnerLevels r i).card := by
  induction h using ReflTransGen.head_induction_on with
  | refl => rfl
  | head step _ ih =>
    exact (ih ((colLen_le_of_le step.isRimHook.le 0).trans hμ)).trans
      (step.card_runnerLevels_eq hμ i).symm

/-- If `r` covers all rows of `κ`, no rim hook of size `p` can be removed exactly when
all runners are packed from level zero. For `p = 0` both conditions are vacuous. -/
theorem terminal_iff_runnerLevels_eq_range (hκ : κ.colLen 0 ≤ r) :
    (∀ ν, ¬ RemovesHook p κ ν) ↔
      ∀ i : Fin p, κ.runnerLevels r i = range (κ.runnerLevels r i).card := by
  simp only [eq_range_card_iff, mem_runnerLevels, Nat.mul_succ, ← add_assoc]
  constructor
  · intro ht i k hk
    by_contra hgap
    obtain ⟨ν, step, _⟩ := exists_removesHook_of_mem_betaSet hκ hk hgap
    exact ht ν step
  · intro hdown ν step
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact not_removesHook_zero step
    obtain ⟨_, x, _, _, he⟩ := (removesHook_iff_betaSet hκ).mp step
    have h := hdown ⟨x % p, Nat.mod_lt _ hp⟩ (x / p)
    rw [Nat.mod_add_div, he] at h
    simp [hp.ne'] at h

/-- A `p`-core of `μ` is a diagram reached by removing rim hooks of size `p` until none remain. -/
structure IsCoreOf (p : ℕ) (κ μ : YoungDiagram) : Prop where
  /-- A finite sequence of removals leads to `κ`. -/
  reachable : ReflTransGen (RemovesHook p) μ κ
  /-- No further rim hook of size `p` can be removed. -/
  terminal : ∀ ν, ¬ RemovesHook p κ ν

/-- The only core for hook size zero is the starting diagram. -/
@[simp] theorem isCoreOf_zero_iff : IsCoreOf 0 κ μ ↔ κ = μ := by
  constructor
  · exact fun h ↦ (reflTransGen_iff_eq fun _ ↦ not_removesHook_zero).mp h.reachable
  · rintro rfl
    exact ⟨.refl, fun _ ↦ not_removesHook_zero⟩

/-- If `r` covers all rows of the starting diagram, each runner of the core is packed,
starting at level zero, with the original bead count. -/
theorem IsCoreOf.runnerLevels_eq_range (h : IsCoreOf p κ μ) (hμ : μ.colLen 0 ≤ r)
    (i : Fin p) : κ.runnerLevels r i = range (μ.runnerLevels r i).card := by
  have hκ := (colLen_le_of_le h.reachable.le_of_removesHook 0).trans hμ
  rw [← h.reachable.card_runnerLevels_eq_of_removesHook hμ i]
  exact (terminal_iff_runnerLevels_eq_range hκ).mp h.terminal i

/-- For `0 < p` and `r` covering all rows of both starting diagrams, the cores agree exactly
when the starting diagrams have the same bead counts runner by runner. -/
theorem IsCoreOf.eq_iff_card_runnerLevels_eq {τ : YoungDiagram} (h : IsCoreOf p κ μ)
    (h' : IsCoreOf p τ ν) (hp : 0 < p) (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r) :
    κ = τ ↔ ∀ i : Fin p, (μ.runnerLevels r i).card = (ν.runnerLevels r i).card := by
  constructor
  · rintro rfl i
    rw [← h.reachable.card_runnerLevels_eq_of_removesHook hμ,
      ← h'.reachable.card_runnerLevels_eq_of_removesHook hν]
  · intro he
    apply eq_of_runnerLevels_eq hp
      ((colLen_le_of_le h.reachable.le_of_removesHook 0).trans hμ)
      ((colLen_le_of_le h'.reachable.le_of_removesHook 0).trans hν)
    intro i
    rw [h.runnerLevels_eq_range hμ, h'.runnerLevels_eq_range hν, he]

/-- Removing rim hooks of a fixed size in any order gives a unique terminal diagram.
For size zero there are no moves. -/
theorem existsUnique_core (μ : YoungDiagram) (p : ℕ) : ∃! κ, IsCoreOf p κ μ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  obtain ⟨κ, hmin⟩ := exists_minimalFor_of_wellFoundedLT (ReflTransGen (RemovesHook p) μ)
    YoungDiagram.card ⟨μ, .refl⟩
  have h : IsCoreOf p κ μ :=
    ⟨hmin.1, fun _ step ↦ hmin.not_lt (hmin.1.tail step) step.isRimHook.card_lt⟩
  refine ⟨κ, h, fun τ h' ↦ ?_⟩
  exact (h'.eq_iff_card_runnerLevels_eq h hp le_rfl le_rfl).mpr fun _ ↦ rfl

/-- The `p`-core of `μ`, obtained by removing rim hooks of size `p` until none remain. -/
noncomputable def core (p : ℕ) (μ : YoungDiagram) : YoungDiagram :=
  (existsUnique_core μ p).exists.choose

/-- The canonical core is reachable from `μ` and admits no further removal of size `p`. -/
@[simp] theorem isCoreOf_core (p : ℕ) (μ : YoungDiagram) : IsCoreOf p (core p μ) μ := by
  rw [core]
  exact (existsUnique_core μ p).exists.choose_spec

/-- Every terminal diagram reached by removals of size `p` is the canonical `p`-core. -/
theorem IsCoreOf.eq_core (h : IsCoreOf p κ μ) : κ = core p μ :=
  (existsUnique_core μ p).unique h (isCoreOf_core p μ)

/-- A diagram is its own `p`-core exactly when no rim hook of size `p` can be removed. -/
theorem core_eq_self_iff : core p κ = κ ↔ ∀ ν, ¬ RemovesHook p κ ν :=
  ⟨fun h ↦ h ▸ (isCoreOf_core p κ).terminal, fun h ↦ (IsCoreOf.eq_core ⟨.refl, h⟩).symm⟩

/-- The `p`-core of a `p`-core is itself. -/
@[simp] theorem core_core (p : ℕ) (μ : YoungDiagram) : core p (core p μ) = core p μ :=
  core_eq_self_iff.mpr (isCoreOf_core p μ).terminal

/-- Removing hooks of size zero leaves the diagram unchanged. -/
@[simp] theorem core_zero (μ : YoungDiagram) : core 0 μ = μ :=
  isCoreOf_zero_iff.mp (isCoreOf_core 0 μ)

/-- Removing rim hooks of size `p` does not change the `p`-core. -/
theorem _root_.Relation.ReflTransGen.core_eq_of_removesHook
    (h : ReflTransGen (RemovesHook p) μ ν) : core p μ = core p ν :=
  (IsCoreOf.eq_core ⟨h.trans (isCoreOf_core p ν).reachable, (isCoreOf_core p ν).terminal⟩).symm

/-- For `0 < p` and a common bead count `r` covering all rows of both diagrams,
their `p`-cores agree exactly when each runner has the same number of beads in both displays. -/
theorem core_eq_iff_card_runnerLevels_eq (hp : 0 < p) (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r) :
    core p μ = core p ν ↔ ∀ i : Fin p, (μ.runnerLevels r i).card = (ν.runnerLevels r i).card :=
  (isCoreOf_core p μ).eq_iff_card_runnerLevels_eq (isCoreOf_core p ν) hp hμ hν

/-! ### The weight -/

/-- The `p`-**weight** of `μ`: the number of rim hooks of size `p` removed on the way from `μ`
to its `p`-core (see `YoungDiagram.card_eq_card_core_add_mul_weight`). It is zero for
`p = 0`. -/
noncomputable def weight (p : ℕ) (μ : YoungDiagram) : ℕ :=
  (μ.card - (core p μ).card) / p

theorem weight_def (p : ℕ) (μ : YoungDiagram) :
    weight p μ = (μ.card - (core p μ).card) / p := (rfl)

/-- For `p = 0` there are no removals, so the weight is zero. -/
@[simp] theorem weight_zero (μ : YoungDiagram) : weight 0 μ = 0 := by
  simp [weight_def]

/-- A `p`-core has weight zero. -/
@[simp] theorem weight_core (p : ℕ) (μ : YoungDiagram) : weight p (core p μ) = 0 := by
  simp [weight_def]

/-- A diagram has `p` times its weight more cells than its `p`-core. -/
theorem card_eq_card_core_add_mul_weight (p : ℕ) (μ : YoungDiagram) :
    μ.card = (core p μ).card + p * weight p μ := by
  -- every removal of a rim hook of size `p` removes `p` cells
  have h : ∀ ν, ReflTransGen (RemovesHook p) μ ν → ∃ w, μ.card = ν.card + p * w := by
    intro ν hν
    induction hν with
    | refl => exact ⟨0, by simp⟩
    | tail _ step ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w + 1, by rw [hw, step.card_eq, mul_add_one]; omega⟩
  obtain ⟨w, hw⟩ := h _ (isCoreOf_core p μ).reachable
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  rw [weight_def, hw, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hp]

/-- A diagram has weight zero exactly when it is its own `p`-core. -/
theorem weight_eq_zero_iff : weight p μ = 0 ↔ core p μ = μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa [h] using weight_core p μ⟩
  have hcard := card_eq_card_core_add_mul_weight p μ
  rw [h, mul_zero, add_zero] at hcard
  exact YoungDiagram.ext (eq_of_subset_of_card_le
    (cells_subset_iff.mpr (isCoreOf_core p μ).reachable.le_of_removesHook) hcard.le)

/-- Removing a rim hook of size `p` lowers the `p`-weight by one. -/
theorem RemovesHook.weight_eq_add_one (h : RemovesHook p μ ν) : weight p μ = weight p ν + 1 := by
  have hp : 0 < p := Nat.pos_of_ne_zero fun hp ↦ not_removesHook_zero (hp ▸ h)
  have hμ := card_eq_card_core_add_mul_weight p μ
  have hν := card_eq_card_core_add_mul_weight p ν
  rw [(ReflTransGen.single h).core_eq_of_removesHook, h.card_eq, hν] at hμ
  exact Nat.eq_of_mul_eq_mul_left hp (by rw [mul_add_one]; omega)

/-- **The cores at a given size.** A diagram `κ` is the `p`-core of a diagram with `n` cells
exactly when `κ` is its own `p`-core, `|κ| ≤ n` and `p ∣ n - |κ|`. -/
theorem exists_core_eq_and_card_eq_iff :
    (∃ μ : YoungDiagram, core p μ = κ ∧ μ.card = n) ↔
      core p κ = κ ∧ κ.card ≤ n ∧ p ∣ n - κ.card := by
  constructor
  · rintro ⟨μ, rfl, rfl⟩
    have h := card_eq_card_core_add_mul_weight p μ
    exact ⟨core_core p μ, by omega, weight p μ, by omega⟩
  · rintro ⟨hκ, hle, w, hw⟩
    -- add `w` rim hooks of size `p`, each ending in the first row
    suffices ∀ w : ℕ, ∃ μ, ReflTransGen (RemovesHook p) μ κ ∧ μ.card = κ.card + p * w by
      obtain ⟨μ, hμ, hcard⟩ := this w
      exact ⟨μ, (IsCoreOf.eq_core ⟨hμ, core_eq_self_iff.mp hκ⟩).symm, by omega⟩
    intro w
    induction w with
    | zero => exact ⟨κ, .refl, by simp⟩
    | succ w ih =>
      obtain ⟨μ, hμ, hcard⟩ := ih
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · exact ⟨μ, hμ, by simpa using hcard⟩
      obtain ⟨τ, hτ, -, hτcard, -⟩ := exists_isRimHook_rimHookRows_eq_Icc (ν := μ) (s := p)
        (r := μ.colLen 0 + 1) (j := 0) (by omega) (by omega) fun i _ he ↦ by
          have := μ.rowLen_anti 0 i (Nat.zero_le i)
          simp only [betaNumber_def] at he
          omega
      exact ⟨τ, .head ⟨hτ, hτcard⟩ hμ, by rw [hτcard, hcard, mul_add_one, add_assoc]⟩

end YoungDiagram
