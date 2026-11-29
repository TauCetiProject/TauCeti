/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.GroupTheory.IsPerfect
public import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Normal subgroups of perfect groups and their finite products

A perfect group with simple central quotient has only central proper normal subgroups.
Commuting an element of a normal subgroup with a tuple supported in one coordinate produces
an element of the same subgroup supported in that coordinate. Consequently a normal subgroup
of a finite product of perfect groups that surjects onto each factor is the full product.
-/

public section

namespace Subgroup.Normal

/-- A normal subgroup of a perfect group with simple central quotient is either central or full. -/
theorem eq_top_of_not_le_center {G : Type*} [Group G] [Group.IsPerfect G]
    [IsSimpleGroup (G ⧸ center G)] (H : Subgroup G) [H.Normal] (h : ¬ H ≤ center G) :
    H = ⊤ := by
  let q := QuotientGroup.mk' (center G)
  have : (H.map q).Normal := Normal.map inferInstance q (QuotientGroup.mk'_surjective _)
  have hq : H.map q = ⊤ := (eq_bot_or_eq_top _).resolve_left fun hz ↦
    h (by simpa [q] using ((Subgroup.map_eq_bot_iff H).mp hz))
  have hs : H ⊔ center G = ⊤ := by
    have he := congrArg (Subgroup.comap q) hq
    simpa [comap_map_eq, q] using he
  apply top_unique
  simpa only [Group.IsPerfect.commutator_eq_top] using
    (commutator_le_of_self_sup_commutative_eq_top (N := H) hs)

open scoped commutatorElement

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]

/-- In a normal subgroup of a product, commutators of a coordinate projection with the entire
factor lift to elements supported just on that coordinate. -/
theorem commutator_map_eval_le_comap_mulSingle [DecidableEq ι]
    (H : Subgroup (∀ i, G i)) [H.Normal] (i : ι) :
    ⁅H.map (Pi.evalMonoidHom G i), (⊤ : Subgroup (G i))⁆ ≤ H.comap (MonoidHom.mulSingle G i) := by
  apply commutator_le.mpr
  rintro _ ⟨g, hg, rfl⟩ x _
  have hmem := commutator_le_left H ⊤ (commutator_mem_commutator hg
    (show Pi.mulSingle i x ∈ (⊤ : Subgroup (∀ j, G j)) from trivial))
  change Pi.mulSingle i ⁅g i, x⁆ ∈ H
  convert hmem using 1
  ext j
  by_cases hj : j = i
  · subst j
    simp [commutatorElement_def]
  · simp [commutatorElement_def, Pi.mulSingle_eq_of_ne hj]

/-- A normal subdirect subgroup of a finite product of perfect groups contains every factor. -/
theorem eq_top_of_map_eval_eq_top [Finite ι] [∀ i, Group.IsPerfect (G i)]
    (H : Subgroup (∀ i, G i)) [H.Normal] (h : ∀ i, H.map (Pi.evalMonoidHom G i) = ⊤) :
    H = ⊤ := by
  classical
  apply top_unique
  rw [← pi_top (f := G), pi_le_iff]
  intro i _
  apply (map_le_iff_le_comap).mpr
  have hi := commutator_map_eval_le_comap_mulSingle H i
  rwa [h i, ← _root_.commutator_def, Group.IsPerfect.commutator_eq_top] at hi

end Subgroup.Normal
