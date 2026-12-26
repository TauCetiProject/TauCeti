/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.TypeStar

/-!
# Compatibility of equivalences on intersections

`Set.coe_eq_iff_equiv_apply_coe_eq_of_inter_eq_range` characterizes cross-piece equality
when the equivalences on the two pieces match the source and target intersection parametrizations.
-/

public section

namespace Set

/-- Two equivalences carrying every point of the parametrized source intersection to the
corresponding point of the target intersection preserve and reflect equality across the pieces. -/
theorem coe_eq_iff_equiv_apply_coe_eq_of_inter_eq_range {X Y T : Type*}
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y} {α : T → X} {β : T → Y}
    (hA : A₁ ∩ A₂ = range α) (hB : B₁ ∩ B₂ = range β)
    (e₁ : A₁ ≃ B₁) (e₂ : A₂ ≃ B₂)
    (he₁ : ∀ t, (e₁ ⟨α t, (hA.symm.subset (mem_range_self t)).1⟩ : Y) = β t)
    (he₂ : ∀ t, (e₂ ⟨α t, (hA.symm.subset (mem_range_self t)).2⟩ : Y) = β t)
    (u : A₁) (v : A₂) : (u : X) = (v : X) ↔ (e₁ u : Y) = (e₂ v : Y) := by
  constructor
  · intro h
    have hu : (u : X) ∈ range α := hA.subset ⟨u.property, h.symm ▸ v.property⟩
    obtain ⟨t, ht⟩ := hu
    have hu' : u = ⟨α t, (hA.symm.subset (mem_range_self t)).1⟩ := Subtype.ext ht.symm
    have hv' : v = ⟨α t, (hA.symm.subset (mem_range_self t)).2⟩ :=
      Subtype.ext (ht.trans h).symm
    rw [hu', hv', he₁, he₂]
  · intro h
    have hu : (e₁ u : Y) ∈ range β := hB.subset ⟨(e₁ u).property, h.symm ▸ (e₂ v).property⟩
    obtain ⟨t, ht⟩ := hu
    have hu' : u = ⟨α t, (hA.symm.subset (mem_range_self t)).1⟩ :=
      e₁.injective (Subtype.ext (ht.symm.trans (he₁ t).symm))
    have hv' : v = ⟨α t, (hA.symm.subset (mem_range_self t)).2⟩ :=
      e₂.injective (Subtype.ext ((ht.trans h).symm.trans (he₂ t).symm))
    rw [hu', hv']

end Set
