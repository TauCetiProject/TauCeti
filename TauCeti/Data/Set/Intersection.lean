/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.TypeStar

/-!
# Compatibility of injective maps on intersections

`Set.coe_eq_iff_apply_coe_eq_of_inter_subset_range` relates equality of points in two sets to
equality of their images under compatible injective maps.
-/

public section

namespace Set

/-- Suppose two injective maps match the parametrizations on the source intersection and the
target parametrization covers the target intersection. Then the maps preserve and reflect
equality across the two pieces. -/
theorem coe_eq_iff_apply_coe_eq_of_inter_subset_range {X Y T : Type*}
    {A₁ A₂ : Set X} {B₁ B₂ : Set Y} {α : T → X} {β : T → Y}
    (hA : A₁ ∩ A₂ = range α) (hB : B₁ ∩ B₂ ⊆ range β)
    (f₁ : A₁ → B₁) (f₂ : A₂ → B₂) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (h₁ : ∀ t, (f₁ ⟨α t, (hA.symm.subset (mem_range_self t)).1⟩ : Y) = β t)
    (h₂ : ∀ t, (f₂ ⟨α t, (hA.symm.subset (mem_range_self t)).2⟩ : Y) = β t)
    (u : A₁) (v : A₂) : (u : X) = (v : X) ↔ (f₁ u : Y) = (f₂ v : Y) := by
  constructor
  · intro h
    have hu : (u : X) ∈ range α := hA.subset ⟨u.property, h.symm ▸ v.property⟩
    obtain ⟨t, ht⟩ := hu
    have hu' : u = ⟨α t, (hA.symm.subset (mem_range_self t)).1⟩ := Subtype.ext ht.symm
    have hv' : v = ⟨α t, (hA.symm.subset (mem_range_self t)).2⟩ :=
      Subtype.ext (ht.trans h).symm
    rw [hu', hv', h₁, h₂]
  · intro h
    have hu : (f₁ u : Y) ∈ range β := hB ⟨(f₁ u).property, h.symm ▸ (f₂ v).property⟩
    obtain ⟨t, ht⟩ := hu
    have hu' : u = ⟨α t, (hA.symm.subset (mem_range_self t)).1⟩ :=
      hf₁ (Subtype.ext (ht.symm.trans (h₁ t).symm))
    have hv' : v = ⟨α t, (hA.symm.subset (mem_range_self t)).2⟩ :=
      hf₂ (Subtype.ext ((ht.trans h).symm.trans (h₂ t).symm))
    rw [hu', hv']

end Set
