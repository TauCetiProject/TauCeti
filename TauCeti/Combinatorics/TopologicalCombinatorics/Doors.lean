/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Cells
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SetFamily.Shadow
import Mathlib.Algebra.BigOperators.Fin

/-!
# Doors in Sperner's lemma

A door is a facet of a Kuhn cell carrying all labels except the last. We count each door
once, even when shared between cells. A fully labelled cell has one door and every other
cell has zero or two. Thus the number of fully labelled cells has the same parity as the
number of doors contained in an odd number of cells. This double count works for any labels.

For a Sperner labelling the boundary doors can only lie on the last coordinate hyperplane.
They correspond to the fully labelled cells one dimension down, the inductive term in the
door argument of Francis Edward Su, *Rental harmony: Sperner's lemma in fair division*, §2.
-/

public section

open Finset

namespace TauCeti.TopologicalCombinatorics

variable {n N : ℕ} {lab : (Fin (n + 1) → ℤ) → Fin (n + 1)}
  {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} {d : Finset (Fin (n + 1) → ℤ)}

/-- A Sperner labelling chooses a nonzero coordinate at each grid point. -/
def IsSpernerLabelling (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) : Prop :=
  ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0

/-- Only the values of the labelling on the grid are constrained. -/
theorem isSpernerLabelling_iff :
    IsSpernerLabelling n N lab ↔ ∀ x ∈ simplexGrid n N, x (lab x) ≠ 0 := Iff.rfl

/-- The Kuhn cells whose vertices carry all labels. -/
def fullyLabelledCells (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) :
    Finset ((Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :=
  (kuhnCells n N).filter fun c ↦ (kuhnCellVertices c).image lab = univ

/-- A fully labelled cell is a cell with the whole label set as its image. -/
@[simp] theorem mem_fullyLabelledCells : c ∈ fullyLabelledCells n N lab ↔
    c ∈ kuhnCells n N ∧ (kuhnCellVertices c).image lab = univ :=
  mem_filter

/-- Equivalently, the labels in staircase order form a permutation. -/
theorem mem_fullyLabelledCells_iff_bijective : c ∈ fullyLabelledCells n N lab ↔
    c ∈ kuhnCells n N ∧ Function.Bijective fun t ↦ lab (kuhnVertex c.1 c.2 t) := by
  rw [mem_fullyLabelledCells, Fintype.bijective_iff_surjective_and_card]
  simp [Finset.ext_iff, Function.Surjective]

/-- The facets of Kuhn cells whose label set is the complement of the last label. -/
def spernerDoors (n N : ℕ) (lab : (Fin (n + 1) → ℤ) → Fin (n + 1)) :
    Finset (Finset (Fin (n + 1) → ℤ)) :=
  ((kuhnCells n N).image kuhnCellVertices).shadow.filter fun d ↦
    d.image lab = univ.erase (Fin.last n)

/-- A door has `n` vertices in a common cell, with every label except the last. -/
@[simp] theorem mem_spernerDoors : d ∈ spernerDoors n N lab ↔
    (∃ c ∈ kuhnCells n N, d ⊆ kuhnCellVertices c) ∧ #d = n ∧
      d.image lab = univ.erase (Fin.last n) := by
  simp only [spernerDoors, mem_filter, mem_shadow_iff_exists_mem_card_add_one, mem_image,
    exists_exists_and_eq_and, card_kuhnCellVertices, Nat.add_right_cancel_iff]
  grind

/-- A door can be obtained by deleting a single vertex of a Kuhn cell. -/
theorem mem_spernerDoors_iff_erase : d ∈ spernerDoors n N lab ↔
    (∃ c ∈ kuhnCells n N, ∃ t, (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t) = d) ∧
      d.image lab = univ.erase (Fin.last n) := by
  simp [spernerDoors, mem_shadow_iff]

private theorem erase_mem_spernerDoors (hc : c ∈ kuhnCells n N)
    {x : Fin (n + 1) → ℤ} (hx : x ∈ kuhnCellVertices c)
    (h : ((kuhnCellVertices c).erase x).image lab = univ.erase (Fin.last n)) :
    (kuhnCellVertices c).erase x ∈ spernerDoors n N lab :=
  mem_spernerDoors.2 ⟨⟨c, hc, erase_subset ..⟩, by simp [card_erase_of_mem hx], h⟩

private theorem eq_erase_kuhnCellVertices (hd : #d = n)
    (hs : d ⊆ kuhnCellVertices c) {x : Fin (n + 1) → ℤ} (hx : x ∈ kuhnCellVertices c)
    (hxd : x ∉ d) : d = (kuhnCellVertices c).erase x :=
  eq_of_subset_of_card_le (subset_erase.2 ⟨hs, hxd⟩)
    (by simp [card_erase_of_mem hx, hd])

/-- A fully labelled cell has exactly one door, opposite the vertex with the last label. -/
theorem card_filter_spernerDoors_of_mem_fullyLabelledCells (hc : c ∈ fullyLabelledCells n N lab) :
    #{d ∈ spernerDoors n N lab | d ⊆ kuhnCellVertices c} = 1 := by
  obtain ⟨hc, him⟩ := mem_fullyLabelledCells.1 hc
  obtain ⟨x, hx, hlast⟩ := mem_image.1 (him.symm ▸ mem_univ (Fin.last n) :
    Fin.last n ∈ (kuhnCellVertices c).image lab)
  have he : ((kuhnCellVertices c).erase x).image lab = univ.erase (Fin.last n) := by
    symm
    apply eq_of_subset_of_card_le
    · simpa only [him, hlast] using erase_image_subset_image_erase lab (kuhnCellVertices c) x
    · exact card_image_le.trans (by simp [card_erase_of_mem hx])
  refine card_eq_one.2 ⟨(kuhnCellVertices c).erase x, ?_⟩
  ext d
  rw [mem_singleton, mem_filter]
  constructor
  · rintro ⟨hd, hs⟩
    obtain ⟨-, hcard, hlabels⟩ := mem_spernerDoors.1 hd
    refine eq_erase_kuhnCellVertices hcard hs hx fun hxd ↦ ?_
    have h := mem_image_of_mem lab hxd
    simp [hlabels, hlast] at h
  · rintro rfl
    exact ⟨erase_mem_spernerDoors hc hx he, erase_subset ..⟩

/-- A cell missing a label has either zero or two doors. -/
theorem card_filter_spernerDoors_of_notMem_fullyLabelledCells (hc : c ∈ kuhnCells n N)
    (hn : c ∉ fullyLabelledCells n N lab) :
    #{d ∈ spernerDoors n N lab | d ⊆ kuhnCellVertices c} = 0 ∨
    #{d ∈ spernerDoors n N lab | d ⊆ kuhnCellVertices c} = 2 := by
  set D := {d ∈ spernerDoors n N lab | d ⊆ kuhnCellVertices c}
  obtain h | ⟨d, hd⟩ := D.eq_empty_or_nonempty
  · exact Or.inl (by simp [h])
  right
  obtain ⟨hd, hs⟩ := mem_filter.1 hd
  obtain ⟨-, hcard, him⟩ := mem_spernerDoors.1 hd
  obtain ⟨x, hx, hxd⟩ := exists_mem_notMem_of_card_lt_card (s := d) (t := kuhnCellVertices c)
    (by simp [hcard])
  -- The omitted vertex `x` must repeat the label of some `y` on the door.
  have he := eq_erase_kuhnCellVertices hcard hs hx hxd
  have hlabels : (kuhnCellVertices c).image lab = insert (lab x) (univ.erase (Fin.last n)) := by
    rw [← him, he, ← image_insert, insert_erase hx]
  have hne : lab x ≠ Fin.last n := by
    intro h
    exact hn (mem_fullyLabelledCells.2 ⟨hc, by simp [hlabels, h]⟩)
  have hxlab : lab x ∈ d.image lab := by simp [him, hne]
  obtain ⟨y, hy, hyx⟩ := mem_image.1 hxlab
  have hyc := hs hy
  have hxy := ne_of_mem_of_not_mem hy hxd
  have hey : ((kuhnCellVertices c).erase y).image lab = univ.erase (Fin.last n) := by
    have hym : lab y ∈ ((kuhnCellVertices c).erase y).image lab :=
      mem_image.2 ⟨x, mem_erase.2 ⟨hxy.symm, hx⟩, hyx.symm⟩
    rw [← insert_eq_of_mem hym, ← image_insert, insert_erase hyc, hlabels]
    exact insert_eq_of_mem (by simp [hne])
  -- Every door omits at least one of the two, since its labels are distinct.
  have hD : D = {d, (kuhnCellVertices c).erase y} := by
    refine Subset.antisymm (fun e h ↦ ?_) (insert_subset (mem_filter.2 ⟨hd, hs⟩)
      (singleton_subset_iff.2 (mem_filter.2 ⟨erase_mem_spernerDoors hc hyc hey, erase_subset ..⟩)))
    obtain ⟨hdoor, hsub⟩ := mem_filter.1 h
    rw [mem_insert, mem_singleton, he]
    obtain ⟨-, hecard, heim⟩ := mem_spernerDoors.1 hdoor
    by_cases hxe : x ∈ e
    · have hinj : Set.InjOn lab e := card_image_iff.1 (by simp [hecard, heim])
      exact Or.inr (eq_erase_kuhnCellVertices hecard hsub hyc fun hye ↦ hxy (hinj hye hxe hyx))
    · exact Or.inl (eq_erase_kuhnCellVertices hecard hsub hx hxe)
  rw [hD, he, card_pair ((erase_inj _ hx).not.2 hxy.symm)]

/-- The number of fully labelled cells has the parity of the number of doors with odd
incidence. No restriction on the labels at the boundary is needed for this count. -/
theorem odd_card_fullyLabelledCells_iff_odd_card_filter_spernerDoors :
    Odd #(fullyLabelledCells n N lab) ↔
      Odd #{d ∈ spernerDoors n N lab | Odd #{c ∈ kuhnCells n N | d ⊆ kuhnCellVertices c}} := by
  let r := fun (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) d ↦ d ⊆ kuhnCellVertices c
  have h : fullyLabelledCells n N lab =
      {c ∈ kuhnCells n N | Odd #((spernerDoors n N lab).bipartiteAbove r c)} := by
    ext c
    rw [mem_fullyLabelledCells, mem_filter, bipartiteAbove, and_congr_right_iff]
    intro hc
    simp only [r]
    by_cases hfull : c ∈ fullyLabelledCells n N lab
    · simp [card_filter_spernerDoors_of_mem_fullyLabelledCells hfull,
        (mem_fullyLabelledCells.1 hfull).2]
    · have hne := mt (fun h ↦ mem_fullyLabelledCells.2 ⟨hc, h⟩) hfull
      rcases card_filter_spernerDoors_of_notMem_fullyLabelledCells hc hfull with h | h <;>
        simp [h, hne, Nat.odd_iff]
  rw [h, ← odd_sum_iff_odd_card_odd, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
    odd_sum_iff_odd_card_odd]
  simp only [bipartiteBelow, r]

/-- A boundary door of a Sperner labelling lies on the last coordinate hyperplane. -/
theorem IsSpernerLabelling.boundary_iff_forall_last_eq_zero (h : IsSpernerLabelling n N lab)
    (hd : d ∈ spernerDoors n N lab) :
    (∃ i, ∀ x ∈ d, x i = 0) ↔ ∀ x ∈ d, x (Fin.last n) = 0 := by
  refine ⟨?_, fun hz ↦ ⟨_, hz⟩⟩
  rintro ⟨i, hi⟩
  obtain ⟨⟨c, hc, hs⟩, -, him⟩ := mem_spernerDoors.1 hd
  have hil : i = Fin.last n := by
    by_contra hne
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (him.symm ▸ mem_erase.2 ⟨hne, mem_univ _⟩ : i ∈ d.image lab)
    exact isSpernerLabelling_iff.1 h x
      (mem_kuhnCells_iff_kuhnCellVertices_subset.1 hc (hs hx)) (hi x hx)
  exact hil ▸ hi

section Boundary

variable {L : (Fin (n + 2) → ℤ) → Fin (n + 2)}

/-- On the last coordinate hyperplane, dropping the last coordinate gives a Sperner labelling
in one lower dimension. -/
theorem IsSpernerLabelling.exists_restriction (h : IsSpernerLabelling (n + 1) N L) :
    ∃ lab, IsSpernerLabelling n N lab ∧
      ∀ x ∈ simplexGrid n N, L (Fin.snoc x 0) = (lab x).castSucc := by
  have hne (x) (hx : x ∈ simplexGrid n N) :
      (Fin.snoc x 0 : Fin (n + 2) → ℤ) (L (Fin.snoc x 0)) ≠ 0 := by
    apply isSpernerLabelling_iff.1 h
    obtain ⟨hx, hsum⟩ := mem_simplexGrid.1 hx
    refine mem_simplexGrid.2 ⟨fun i ↦ ?_, ?_⟩
    · exact Fin.lastCases (by simp) (fun j ↦ by simpa using hx j) i
    · simpa [Fin.sum_univ_castSucc] using hsum
  have hcast (x) (hx : x ∈ simplexGrid n N) : ∃ i : Fin (n + 1), i.castSucc = L (Fin.snoc x 0) := by
    apply Fin.eq_castSucc_of_ne_last
    intro he
    exact hne x hx (by simp [he])
  choose! lab hlab using hcast
  refine ⟨lab, isSpernerLabelling_iff.2 fun x hx ↦ ?_, fun x hx ↦ (hlab x hx).symm⟩
  simpa only [← hlab x hx, Fin.snoc_castSucc] using hne x hx

/-- The boundary doors of a Sperner labelling are as numerous as the fully labelled cells
of its restriction to the last coordinate hyperplane. -/
theorem IsSpernerLabelling.card_boundary_spernerDoors (h : IsSpernerLabelling (n + 1) N L)
    (hl : ∀ x ∈ simplexGrid n N, L (Fin.snoc x 0) = (lab x).castSucc) :
    #{d ∈ spernerDoors (n + 1) N L | ∃ i, ∀ x ∈ d, x i = 0} = #(fullyLabelledCells n N lab) := by
  have hN : 0 < N := by
    by_contra! hzero
    have := isSpernerLabelling_iff.1 h 0 (by simp [Nat.eq_zero_of_le_zero hzero])
    simp at this
  let f := fun c ↦ ((kuhnCellVertices (n := n) c).image (Fin.snoc · (0 : ℤ)) :
    Finset (Fin (n + 2) → ℤ))
  have him (c) (hc : c ∈ kuhnCells n N) :
      (f c).image L = univ.erase (Fin.last (n + 1)) ↔ (kuhnCellVertices c).image lab = univ := by
    have he : (f c).image L = ((kuhnCellVertices c).image lab).image Fin.castSucc := by
      simp only [f, image_image]
      exact image_congr fun x hx ↦ hl x (mem_kuhnCells_iff_kuhnCellVertices_subset.1 hc hx)
    rw [he, ← compl_singleton, ← Fin.image_castSucc, image_inj (Fin.castSucc_injective _)]
  have hinj : Function.Injective f :=
    (image_injective (Fin.snoc_left_injective (α := fun _ : Fin (n + 2) ↦ ℤ) 0)).comp
      (kuhnCellVertices_injective n)
  symm
  refine card_bij (fun c _ ↦ f c) ?_ (fun _ _ _ _ he ↦ hinj he) ?_
  · intro c hc
    obtain ⟨hc, hfull⟩ := mem_fullyLabelledCells.1 hc
    obtain ⟨hface, hz⟩ := (exists_kuhnCellVertices_image_snoc_iff (s := f c) hN).1 ⟨c, hc, rfl⟩
    exact mem_filter.2 ⟨mem_spernerDoors_iff_erase.2 ⟨hface, (him c hc).2 hfull⟩, _, hz⟩
  · intro d hd
    obtain ⟨hd, hb⟩ := mem_filter.1 hd
    obtain ⟨hface, hlabels⟩ := mem_spernerDoors_iff_erase.1 hd
    obtain ⟨c, hc, rfl⟩ := (exists_kuhnCellVertices_image_snoc_iff hN).2
      ⟨hface, (h.boundary_iff_forall_last_eq_zero hd).1 hb⟩
    exact ⟨c, mem_fullyLabelledCells.2 ⟨hc, (him c hc).1 hlabels⟩, rfl⟩

end Boundary

end TauCeti.TopologicalCombinatorics
