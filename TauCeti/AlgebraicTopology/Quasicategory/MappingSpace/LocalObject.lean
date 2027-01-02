/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.PostcompositionClass
public import Mathlib.CategoryTheory.Retract

/-!
# Retracts of local objects

A retract in the homotopy category induces a retract on mapping spaces in the
homotopy category of spaces, naturally with respect to precomposition.
-/

public section

open CategoryTheory Simplicial TauCeti

universe u

namespace SSet.IsLocalObject

open HomotopyCategory rightMappingSpace

variable {X : SSet.{u}} [X.Quasicategory] {W : Set (X _⦋1⦌)} {y z : X _⦋0⦌}

/-- A retract in the homotopy category of a local object is local. -/
theorem of_retract (hz : IsLocalObject W z) (r : Retract (mk y) (mk z)) :
    IsLocalObject W y := by
  intro a b e he
  have h := hz e he
  rw [← SpacesΔ.isIso_homotopyClass_iff (A := space b z) (B := space a z)] at h
  rw [← SpacesΔ.isIso_homotopyClass_iff (A := space b y) (B := space a y)]
  let u := SpacesΔ.homotopyClass (A := space b z) (B := space a z) (precomp z e)
  refine ⟨postcompClass a r.i ≫ inv u ≫ postcompClass b r.r, ?_, ?_⟩
  · rw [← Category.assoc, ← postcompClass_precomp, Category.assoc,
      IsIso.hom_inv_id_assoc, ← postcompClass_comp, r.retract, postcompClass_id]
  · rw [Category.assoc, Category.assoc, postcompClass_precomp,
      IsIso.inv_hom_id_assoc, ← postcompClass_comp, r.retract, postcompClass_id]

/-- Locality is invariant under isomorphisms of the homotopy category. -/
theorem iff_of_iso (e : mk y ≅ mk z) : IsLocalObject W y ↔ IsLocalObject W z :=
  ⟨fun h ↦ h.of_retract (.ofIso e.symm), fun h ↦ h.of_retract (.ofIso e)⟩

end SSet.IsLocalObject
