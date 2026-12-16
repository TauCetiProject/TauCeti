/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Maximal disjoint elements

In a compactly generated complete lattice every element disjoint from a fixed element
extends to a maximal such element.

In a modular lattice, suppose that for each member of an independent family every element
disjoint from it extends to a complement. Finite joins of the family inherit the property.
For the full join `E` and an element `K` maximal among those disjoint from `E`, the join
`E ⊔ K` contains every element whose meet with it is compact.
-/

public section

variable {α ι : Type*}

/-- Extend an element disjoint from `E` to one maximal among those disjoint from `E`. -/
theorem Disjoint.exists_le_maximal_disjoint [CompleteLattice α] [IsCompactlyGenerated α]
    {E K : α} (h : Disjoint E K) :
    ∃ C, K ≤ C ∧ Maximal (Disjoint E) C := by
  refine zorn_le_nonempty₀ {C | Disjoint E C} ?_ K h
  intro c hc hchain _ _
  exact ⟨sSup c, hchain.directedOn.disjoint_sSup_right.mpr fun _ hx ↦ hc hx,
    fun _ hx ↦ le_sSup hx⟩

section

variable [Lattice α] [BoundedOrder α] [IsModularLattice α]

/-- If disjoint elements extend to complements for each member of a finite independent family,
they extend to complements for its join. -/
theorem Finset.SupIndep.exists_le_isCompl_sup {s : Finset ι} {U : ι → α} (hind : s.SupIndep U)
    (hs : ∀ i ∈ s, ∀ K, Disjoint (U i) K → ∃ C, K ≤ C ∧ IsCompl (U i) C)
    {K : α} (hK : Disjoint (s.sup U) K) :
    ∃ C, K ≤ C ∧ IsCompl (s.sup U) C := by
  classical
  induction s using Finset.induction_on generalizing K with
  | empty => exact ⟨⊤, le_top, by rw [Finset.sup_empty]; exact isCompl_bot_top⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert] at hK ⊢
    have h : Disjoint (U i) (s.sup U) :=
      hind (Finset.subset_insert i s) (Finset.mem_insert_self i s) hi
    obtain ⟨C, hC, hc⟩ := hs i (Finset.mem_insert_self i s) _
      (h.disjoint_sup_right_of_disjoint_sup_left hK)
    rw [sup_comm] at hK
    obtain ⟨D, hD, hd⟩ := ih (hind.subset (Finset.subset_insert i s))
      (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      (h.symm.disjoint_sup_right_of_disjoint_sup_left hK)
    -- Intersect the two complements. Modularity gives the decomposition of C along the tail.
    have he : s.sup U ⊔ D ⊓ C = C := by
      rw [← sup_inf_assoc_of_le _ (le_sup_left.trans hC), hd.sup_eq_top, top_inf_eq]
    refine ⟨D ⊓ C, le_inf (le_sup_right.trans hD) (le_sup_right.trans hC), ?_⟩
    exact (hd.disjoint.mono_right inf_le_left).isCompl_sup_left_of_isCompl_sup_right
      (by rw [he]; exact hc)

-- A partial join F accounts for the whole meet of X with E ⊔ K. Splitting off F
-- leaves only K in the other summand by maximality.
private theorem le_sup_of_inf_le {X E F K C : α} (hK : Maximal (Disjoint E) K)
    (hF : F ≤ E) (hKC : K ≤ C) (hC : IsCompl F C) (hX : X ⊓ (E ⊔ K) ≤ F ⊔ K) :
    X ≤ E ⊔ K := by
  let Y := F ⊔ K ⊔ X
  have hYE : Y ⊓ E ≤ F := by
    have h : Y ⊓ (E ⊔ K) ≤ F ⊔ K := by
      rw [sup_inf_assoc_of_le _ (sup_le_sup hF le_rfl)]
      exact sup_le le_rfl hX
    have h' : Y ⊓ E ≤ (F ⊔ K) ⊓ E :=
      le_inf ((inf_le_inf_left Y le_sup_left).trans h) inf_le_right
    rwa [sup_inf_assoc_of_le _ hF, hK.prop.symm.eq_bot, sup_bot_eq] at h'
  have hd : Disjoint E (Y ⊓ C) := by
    rw [disjoint_iff_inf_le, ← inf_assoc, inf_comm E]
    exact (inf_le_inf_right C hYE).trans hC.disjoint.le_bot
  have hEq := hK.eq_of_le hd (le_inf (le_sup_right.trans le_sup_left) hKC)
  have hY : F ⊔ K = Y :=
    eq_of_le_of_inf_le_of_le_sup le_sup_left (hEq.ge.trans le_sup_right)
      (le_top.trans (hC.sup_eq_top.ge.trans (sup_le_sup_right le_sup_left C)))
  exact le_sup_right.trans (hY.ge.trans (sup_le_sup hF le_rfl))

end

/-- Suppose that for each member of an independent family disjoint elements extend to
complements. If `K` is maximal disjoint from the join `E` of the family, every element
`X` whose meet with `E ⊔ K` is compact lies below `E ⊔ K`. -/
theorem iSupIndep.le_sup_of_maximal_disjoint [CompleteLattice α] [IsModularLattice α]
    {U : ι → α} (hind : iSupIndep U)
    (hs : ∀ i K, Disjoint (U i) K → ∃ C, K ≤ C ∧ IsCompl (U i) C)
    {K X : α} (hK : Maximal (Disjoint (⨆ i, U i)) K)
    (hX : IsCompactElement (X ⊓ ((⨆ i, U i) ⊔ K))) :
    X ≤ (⨆ i, U i) ⊔ K := by
  classical
  let f := fun s : Finset ι ↦ s.sup U ⊔ K
  have hmono : Monotone f := fun _ _ h ↦ sup_le_sup (Finset.sup_mono h) le_rfl
  have he : (⨆ i, U i) ⊔ K = ⨆ s, f s := by
    simp only [f, Finset.sup_eq_iSup, ← iSup_sup, ← iSup_eq_iSup_finset]
  obtain ⟨_, ⟨s, rfl⟩, hsx⟩ := hX (Set.range f) _ (Set.range_nonempty f)
    hmono.directed_le.directedOn_range isLUB_iSup (inf_le_right.trans he.le)
  have hle : s.sup U ≤ ⨆ i, U i := Finset.sup_le fun i _ ↦ le_iSup U i
  obtain ⟨C, hKC, hC⟩ := (hind.supIndep' s).exists_le_isCompl_sup
    (fun i _ ↦ hs i) (hK.prop.mono_left hle)
  exact le_sup_of_inf_le hK hle hKC hC hsx
