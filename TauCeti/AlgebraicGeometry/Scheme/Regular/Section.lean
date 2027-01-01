/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Section
import TauCeti.RingTheory.RegularLocalRing.Retraction

/-!
# Regularity along a section

Regularity at the image of a section implies regularity at the corresponding base point.
-/

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- If a section passes through a regular point, the base is regular at its preimage. -/
public theorem isRegularLocalRing_stalk_of_section {X S : Scheme.{u}} (f : X ⟶ S)
    {σ : S ⟶ X} (hσ : σ ≫ f = 𝟙 S) (s : S)
    [IsRegularLocalRing (X.presheaf.stalk (σ s))] : IsRegularLocalRing (S.presheaf.stalk s) := by
  obtain ⟨i, hi⟩ : ∃ i, i ≫ σ.stalkMap s = 𝟙 _ := by
    have h := f.stalkMap_comp_stalkMap_of_section hσ s
    rw [← Iso.inv_comp_eq_id, ← Category.assoc] at h
    exact ⟨_, h⟩
  exact (σ.stalkMap s).hom.isRegularLocalRing_of_leftInverse i.hom fun x ↦ congr(($hi).hom x)

end AlgebraicGeometry.Scheme.Hom
