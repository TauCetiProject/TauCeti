/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.OrderOfElement.PPart.Section
public import TauCeti.RepresentationTheory.CharacterTable.ClassFunction.Basic

/-!
# Restriction of class functions to the `p`-regular classes

A class function on a group `G` can be read on the `p`-regular conjugacy classes, those of the
elements of order prime to `p` (`TauCeti.pRegularConjClasses`). This is how ordinary characters are
compared with Brauer characters, which carry information only at the `p`-regular elements.

## Main definitions

* `TauCeti.ClassFunction.restrictPRegular`: the restriction of a class function to the `p`-regular
  conjugacy classes, as a linear map.

## Main results

* `TauCeti.ClassFunction.restrictPRegular_eq_iff`: two class functions have the same restriction
  exactly when they agree at the `p`-regular elements.
-/

public section

namespace TauCeti

namespace ClassFunction

variable {L G : Type*} [Semiring L] [Group G]

/-- **Restriction to the `p`-regular classes**: a class function on `G`, read on the conjugacy
classes of the elements of order prime to `p`. -/
noncomputable def restrictPRegular (p : ℕ) :
    ClassFunction L G →ₗ[L] (pRegularConjClasses p G → L) :=
  LinearMap.funLeft L L Subtype.val ∘ₗ (equivConjClasses).toLinearMap

/-- The restriction of `f` to the `p`-regular classes takes at the class of `g` the value `f g`. -/
@[simp]
theorem restrictPRegular_mk (p : ℕ) (f : ClassFunction L G) {g : G}
    (hg : ConjClasses.mk g ∈ pRegularConjClasses p G) :
    restrictPRegular p f ⟨ConjClasses.mk g, hg⟩ = f.val g := by
  simp [restrictPRegular, LinearMap.funLeft_apply]

/-- Two class functions have the same restriction to the `p`-regular classes exactly when they
agree at the elements of order prime to `p`. -/
theorem restrictPRegular_eq_iff {p : ℕ} {f f' : ClassFunction L G} :
    restrictPRegular p f = restrictPRegular p f' ↔
      ∀ g : G, p.Coprime (orderOf g) → f.val g = f'.val g := by
  refine ⟨fun h g hg ↦ ?_, fun h ↦ ?_⟩
  · simpa using congrFun h ⟨ConjClasses.mk g, (mk_mem_pRegularConjClasses_iff p).2 hg.symm⟩
  · ext ⟨c, hc⟩
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    simpa using h g ((mk_mem_pRegularConjClasses_iff p).1 hc).symm

end ClassFunction

end TauCeti
