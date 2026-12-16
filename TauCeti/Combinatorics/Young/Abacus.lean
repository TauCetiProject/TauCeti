/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.RimHook
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Minimal

/-!
# The abacus and cores of Young diagrams

With `r` at least the number of rows of `μ`, the occupied positions `μ.betaSet r` on the
abacus determine `μ`. On `p` runners, removing a rim hook of size `p` moves one bead to
the preceding level on its runner. Thus removal preserves the bead counts on the runners.
When no further removal is possible each runner is packed starting at level zero, so these
counts determine the final diagram, the `p`-core. This gives a criterion for comparing cores
without choosing a removal order.

## Main results

* `YoungDiagram.removesHook_iff_betaSet`: the single-step correspondence.
* `YoungDiagram.IsCoreOf.runnerLevels_eq_range`: the packed abacus of a core.
* `YoungDiagram.existsUnique_core`: existence and uniqueness of the terminal diagram.

The abacus description follows James and Kerber, *The Representation Theory of the Symmetric
Group*, §2.7. The positions are the unbounded analogue of `YoungDiagram.rectBetaSet` in
`TauCeti.Combinatorics.Young.Rect.Partitions`. We use `IsRimHook.update_betaNumber_eq_comp_cycleIcc`
to forget the reordering of the rows in a move, and `exists_isRimHook_rimHookRows_eq_Icc` to
realize the reverse move.
-/

public section

namespace YoungDiagram

open Finset Relation

variable {μ ν κ : YoungDiagram} {r p x a b : ℕ}

/-! ## Bead positions -/

/-- The `r` positions occupied by beads, using the first `r` rows and padding with zeros. -/
def betaSet (μ : YoungDiagram) (r : ℕ) : Finset ℕ :=
  univ.image fun i : Fin r ↦ μ.betaNumber r i

/-- A bead position is the beta-number of one of the first `r` rows. -/
@[simp] theorem mem_betaSet : x ∈ μ.betaSet r ↔ ∃ i : Fin r, μ.betaNumber r i = x := by
  simp [betaSet]

/-- Even the padding rows contribute distinct beads. -/
@[simp] theorem card_betaSet (μ : YoungDiagram) (r : ℕ) : (μ.betaSet r).card = r := by
  simp [betaSet, card_image_of_injective _ (μ.strictAnti_betaNumber r).injective]

/-- The occupied positions determine a diagram with at most `r` rows. -/
theorem eq_of_betaSet_eq (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (h : μ.betaSet r = ν.betaSet r) : μ = ν := by
  have heq := congrArg (fun s : Finset ℕ ↦ (s : Set ℕ)) h
  simp only [betaSet, coe_image, coe_univ, Set.image_univ,
    (μ.strictAnti_betaNumber r).range_inj_of_wellFoundedGT (ν.strictAnti_betaNumber r)] at heq
  exact eq_of_betaNumber_eq hμ hν fun i hi ↦ congrFun heq ⟨i, hi⟩

/-- Every configuration of beads gives a diagram by reading the positions in decreasing order. -/
theorem exists_betaSet (s : Finset ℕ) : ∃ μ : YoungDiagram, μ.colLen 0 ≤ s.card ∧
    μ.betaSet s.card = s := by
  obtain ⟨μ, hμ, h⟩ := exists_eq_betaNumber_of_strictAnti
    ((s.orderEmbOfFin rfl).strictMono.comp_strictAnti Fin.rev_strictAnti)
  refine ⟨μ, hμ, ?_⟩
  rw [betaSet, funext h, ← image_image, image_univ_of_surjective Fin.rev_involutive.surjective,
    image_orderEmbOfFin_univ]

/-! ## Moving one bead -/

/-- A single removal of a rim hook of size `p`, from `μ` to `ν`. -/
structure RemovesHook (p : ℕ) (μ ν : YoungDiagram) : Prop where
  /-- The removed cells form a rim hook. -/
  isRimHook : μ.IsRimHook ν
  /-- The hook has size `p`. -/
  card_eq : μ.card = ν.card + p

/-- Adding the rim hook with bottom row `b` raises the bead of that row by the hook size. -/
theorem IsRimHook.betaSet_eq_insert_erase (h : μ.IsRimHook ν)
    (hab : μ.rimHookRows ν = Icc a b) (hb : b < r) :
    μ.betaSet r = insert (ν.betaNumber r b + (μ.card - ν.card))
      ((ν.betaSet r).erase (ν.betaNumber r b)) := by
  let j : Fin r := ⟨b, hb⟩
  let f := fun i : Fin r ↦ ν.betaNumber r i
  let y := ν.betaNumber r b + (μ.card - ν.card)
  have heq := congrArg (fun g : Fin r → ℕ ↦ univ.image g)
    (h.update_betaNumber_eq_comp_cycleIcc hab hb)
  simp only [← image_image, image_univ_equiv] at heq
  have hrest : (univ.erase j).image (Function.update f j y) = (univ.erase j).image f :=
    image_congr fun _ hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 ..
  calc
    μ.betaSet r = univ.image (Function.update f j y) := heq.symm
    _ = insert y ((univ.image f).erase (f j)) := by
      conv_lhs => rw [← insert_erase (mem_univ j)]
      rw [image_insert, Function.update_self, hrest,
        image_erase (ν.strictAnti_betaNumber r).injective]

/-- On the `r`-bead abacus a removal moves a bead from `x + p` to an unoccupied `x`,
or equivalently, addition moves the bead at `x` to an unoccupied `x + p`. -/
theorem removesHook_iff_betaSet (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r) :
    RemovesHook p μ ν ↔ ∃ x ∈ ν.betaSet r, x + p ∉ ν.betaSet r ∧
      μ.betaSet r = insert (x + p) ((ν.betaSet r).erase x) := by
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
    have hb := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hμ
    refine ⟨ν.betaNumber r b, mem_betaSet.mpr ⟨⟨b, hb⟩, rfl⟩, ?_, ?_⟩
    · intro hx
      obtain ⟨i, hi⟩ := mem_betaSet.mp hx
      exact h.betaNumber_ne_betaNumber_add hab i.isLt hb (by
        simpa only [hc, Nat.add_sub_cancel_left] using hi)
    · simpa only [hc, Nat.add_sub_cancel_left] using h.betaSet_eq_insert_erase hab hb
  · rintro ⟨x, hx, hfree, heq⟩
    obtain ⟨j, rfl⟩ := mem_betaSet.mp hx
    obtain ⟨τ, h, hτ, hc, a, hab⟩ := exists_isRimHook_rimHookRows_eq_Icc (s := p) hν j.isLt
      fun i hi he ↦ hfree (mem_betaSet.mpr ⟨⟨i, hi⟩, he⟩)
    have he : μ = τ := eq_of_betaSet_eq hμ hτ (by
      rw [heq, h.betaSet_eq_insert_erase hab j.isLt, hc, Nat.add_sub_cancel_left])
    exact he.symm ▸ (⟨h, hc⟩ : RemovesHook p τ ν)

/-- Every bead with a gap one level below it can be lowered by removing a rim hook. -/
theorem exists_removesHook_of_mem_betaSet (hμ : μ.colLen 0 ≤ r) (hx : x + p ∈ μ.betaSet r)
    (hgap : x ∉ μ.betaSet r) : ∃ ν, RemovesHook p μ ν ∧
      ν.betaSet r = insert x ((μ.betaSet r).erase (x + p)) := by
  let s := insert x ((μ.betaSet r).erase (x + p))
  have hs : s.card = r := by
    rw [card_insert_of_notMem (by grind), card_erase_add_one hx, card_betaSet]
  have hex : ∃ ν : YoungDiagram, ν.colLen 0 ≤ r ∧ ν.betaSet r = s := hs ▸ exists_betaSet s
  obtain ⟨ν, hν, he⟩ := hex
  refine ⟨ν, (removesHook_iff_betaSet hμ hν).mpr ?_, he⟩
  rw [he]
  refine ⟨x, mem_insert_self .., ?_, ?_⟩
  · grind
  · rw [erase_insert (by grind), insert_erase hx]

/-! ## Runners and cores -/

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
    refine ⟨_, ⟨hx, by simp [Nat.mod_eq_of_lt i.isLt]⟩, ?_⟩
    rw [Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt, zero_add]

/-- The number of levels on a runner counts the beta-numbers of that residue. -/
theorem card_runnerLevels (μ : YoungDiagram) (r : ℕ) (i : Fin p) :
    (μ.runnerLevels r i).card = ((μ.betaSet r).filter fun x ↦ x % p = i).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have hmod := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  dsimp only at he
  exact (Nat.mod_add_div x p).symm.trans (by rw [hmod, he, Nat.mod_add_div])

/-- The runners together recover the diagram. -/
theorem eq_of_runnerLevels_eq (hp : 0 < p) (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r)
    (h : ∀ i : Fin p, μ.runnerLevels r i = ν.runnerLevels r i) : μ = ν := by
  apply eq_of_betaSet_eq hμ hν
  ext x
  have he := Finset.ext_iff.mp (h ⟨x % p, Nat.mod_lt _ hp⟩) (x / p)
  simpa only [mem_runnerLevels, Nat.mod_add_div] using he

/-- Moving a bead one level preserves the bead count on each runner. -/
theorem RemovesHook.card_runnerLevels_eq (h : RemovesHook p μ ν) (hμ : μ.colLen 0 ≤ r)
    (i : Fin p) : (μ.runnerLevels r i).card = (ν.runnerLevels r i).card := by
  obtain ⟨x, hx, hfree, he⟩ :=
    (removesHook_iff_betaSet hμ ((colLen_le_of_le h.isRimHook.le 0).trans hμ)).mp h
  rw [card_runnerLevels, card_runnerLevels, he, filter_insert, Nat.add_mod_right, filter_erase]
  split
  · rw [card_insert_of_notMem (by grind), card_erase_add_one (by grind)]
  · rw [erase_eq_of_notMem (by grind)]

/-- A `p`-core of `μ` is a diagram reached by removing rim hooks of size `p` until none remain. -/
structure IsCoreOf (p : ℕ) (κ μ : YoungDiagram) : Prop where
  /-- A finite sequence of removals leads to `κ`. -/
  reachable : ReflTransGen (RemovesHook p) μ κ
  /-- No further rim hook of size `p` can be removed. -/
  terminal : ∀ ν, ¬ RemovesHook p κ ν

/-- Any sequence of hook removals leaves a subdiagram. -/
theorem le_of_reflTransGen_removesHook (h : ReflTransGen (RemovesHook p) μ ν) : ν ≤ μ :=
  reflTransGen_le_of_le (r := (· ≥ ·)) (r' := RemovesHook p)
    (fun _ _ step ↦ step.isRimHook.le) _ _ h

/-- The bead count on each runner is invariant throughout a sequence of removals. -/
theorem card_runnerLevels_eq_of_reflTransGen_removesHook (h : ReflTransGen (RemovesHook p) μ κ)
    (hμ : μ.colLen 0 ≤ r) (i : Fin p) :
    (κ.runnerLevels r i).card = (μ.runnerLevels r i).card := by
  induction h using ReflTransGen.head_induction_on with
  | refl => rfl
  | head step _ ih =>
    exact (ih ((colLen_le_of_le step.isRimHook.le 0).trans hμ)).trans
      (step.card_runnerLevels_eq hμ i).symm

/-- Each runner of the core is packed, starting at level zero, with the original bead count. -/
theorem IsCoreOf.runnerLevels_eq_range (h : IsCoreOf p κ μ) (hμ : μ.colLen 0 ≤ r)
    (i : Fin p) : κ.runnerLevels r i = range (μ.runnerLevels r i).card := by
  have hκ := (colLen_le_of_le (le_of_reflTransGen_removesHook h.reachable) 0).trans hμ
  have hdown : ∀ k, k + 1 ∈ κ.runnerLevels r i → k ∈ κ.runnerLevels r i := by
    intro k
    rw [mem_runnerLevels, mem_runnerLevels, Nat.mul_succ, ← add_assoc]
    intro hk
    by_contra hgap
    obtain ⟨ν, step, _⟩ := exists_removesHook_of_mem_betaSet hκ hk hgap
    exact h.terminal ν step
  rw [← card_runnerLevels_eq_of_reflTransGen_removesHook h.reachable hμ i]
  apply eq_of_subset_of_card_le _ (by simp)
  refine subset_range.mpr fun k hk ↦ ?_
  have hsub : range (k + 1) ⊆ κ.runnerLevels r i := by
    intro j hj
    exact Nat.decreasingInduction (motive := fun t _ ↦ t ∈ κ.runnerLevels r i)
      (fun t _ ↦ hdown t) hk (mem_range_succ_iff.mp hj)
  simpa only [card_range, Nat.succ_le_iff] using card_le_card hsub

/-- Two cores agree exactly when the starting diagrams, displayed with the same number of
beads, have the same bead counts runner by runner. -/
theorem IsCoreOf.eq_iff_card_runnerLevels_eq {τ : YoungDiagram} (h : IsCoreOf p κ μ)
    (h' : IsCoreOf p τ ν) (hp : 0 < p) (hμ : μ.colLen 0 ≤ r) (hν : ν.colLen 0 ≤ r) :
    κ = τ ↔ ∀ i : Fin p, (μ.runnerLevels r i).card = (ν.runnerLevels r i).card := by
  constructor
  · rintro rfl i
    rw [← card_runnerLevels_eq_of_reflTransGen_removesHook h.reachable hμ,
      ← card_runnerLevels_eq_of_reflTransGen_removesHook h'.reachable hν]
  · intro he
    apply eq_of_runnerLevels_eq hp
      ((colLen_le_of_le (le_of_reflTransGen_removesHook h.reachable) 0).trans hμ)
      ((colLen_le_of_le (le_of_reflTransGen_removesHook h'.reachable) 0).trans hν)
    intro i
    rw [h.runnerLevels_eq_range hμ, h'.runnerLevels_eq_range hν, he]

/-- Removing rim hooks of a fixed size in any order gives a unique terminal diagram.
For size zero there are no moves. -/
theorem existsUnique_core (μ : YoungDiagram) (p : ℕ) : ∃! κ, IsCoreOf p κ μ := by
  obtain ⟨κ, hmin⟩ := exists_minimalFor_of_wellFoundedLT (ReflTransGen (RemovesHook p) μ)
    YoungDiagram.card ⟨μ, .refl⟩
  have h : IsCoreOf p κ μ :=
    ⟨hmin.1, fun _ step ↦ hmin.not_lt (hmin.1.tail step) step.isRimHook.card_lt⟩
  refine ⟨κ, h, fun τ h' ↦ ?_⟩
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hnone : ∀ ν, ¬ RemovesHook 0 μ ν := fun _ step ↦
      step.isRimHook.card_lt.ne' (step.card_eq.trans (Nat.add_zero _))
    exact ((reflTransGen_iff_eq hnone).mp h'.reachable).trans
      ((reflTransGen_iff_eq hnone).mp h.reachable).symm
  · exact (h'.eq_iff_card_runnerLevels_eq h hp le_rfl le_rfl).mpr fun _ ↦ rfl

end YoungDiagram
