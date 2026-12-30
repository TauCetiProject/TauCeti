/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Saturation
public import Mathlib.GroupTheory.Finiteness

/-!
# Generators of faces of additive monoids

Intersecting a generating set with a face generates the intersection of the generated
submonoid with that face. Thus a finitely generated monoid has only finitely many faces,
each finitely generated.
-/

public section

namespace SaturatedAddSubmonoid

/-- Taking additive closure commutes with intersection with a face. -/
theorem closure_inter_eq {M : Type*} [AddZeroClass M] (F : SaturatedAddSubmonoid M)
    (s : Set M) :
    AddSubmonoid.closure (s ∩ (F : Set M)) = AddSubmonoid.closure s ⊓ F.toAddSubmonoid := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun _ h ↦
    ⟨AddSubmonoid.subset_closure h.1, h.2⟩) ?_
  rintro x ⟨h, hx⟩
  induction h using AddSubmonoid.closure_induction with
  | mem x h => exact AddSubmonoid.subset_closure ⟨h, hx⟩
  | zero => exact zero_mem _
  | add x y _ _ ih jh =>
    obtain ⟨hx, hy⟩ := F.addSaturated hx
    exact add_mem (ih hx) (jh hy)

variable {M : Type*} [AddMonoid M]

/-- Faces of finitely generated monoids are finitely generated. -/
theorem fg [AddMonoid.FG M] (F : SaturatedAddSubmonoid M) : F.toAddSubmonoid.FG := by
  obtain ⟨s, hs, hfin⟩ := AddMonoid.fg_iff.mp ‹_›
  refine (AddSubmonoid.fg_iff _).mpr ⟨_, ?_, hfin.inter_of_left (F : Set M)⟩
  rw [F.closure_inter_eq, hs, top_inf_eq]

/-- A finitely generated monoid has only finitely many faces. -/
instance [AddMonoid.FG M] : Finite (SaturatedAddSubmonoid M) := by
  obtain ⟨s, hs, hfin⟩ := AddMonoid.fg_iff.mp ‹_›
  let : Fintype ↥(𝒫 s) := hfin.powerset.fintype
  let f : SaturatedAddSubmonoid M → ↥(𝒫 s) := fun F ↦ ⟨s ∩ ↑F, Set.inter_subset_left⟩
  refine Finite.of_injective f fun F G h ↦ SaturatedAddSubmonoid.ext ?_
  have he : s ∩ ↑F = s ∩ ↑G := congrArg Subtype.val h
  simpa only [closure_inter_eq, hs, top_inf_eq] using congrArg AddSubmonoid.closure he

end SaturatedAddSubmonoid
