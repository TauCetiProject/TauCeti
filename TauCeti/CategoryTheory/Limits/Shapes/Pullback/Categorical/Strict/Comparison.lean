/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.FiberedCategory.Isofibration
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Strict

/-!
# Strict and categorical pullbacks

The functor from the strict pullback of `F : A ⥤ B` and `G : C ⥤ B` to their categorical pullback
sends a pair `(a, c)` with `F.obj a = G.obj c` to the triple of `a`, `c` and the isomorphism given
by this equality. It is fully faithful and commutes with the projections. If `F` or `G` is an
isofibration, it is an equivalence: an isomorphism `F.obj a ≅ G.obj c` is lifted to an isomorphism
in the source of the isofibration, which replaces `a` or `c` by an object with the right image.

## Main results

* `TauCeti.StrictCategoricalPullback.toCategoricalPullback`: the comparison functor.
* `TauCeti.StrictCategoricalPullback.isEquivalence_toCategoricalPullback_of_right` and
  `TauCeti.StrictCategoricalPullback.isEquivalence_toCategoricalPullback_of_left`: it is an
  equivalence if `G`, respectively `F`, is an isofibration.

## References

* A. Joyal and R. Street, *Pullbacks equivalent to pseudopullbacks*, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques **34** (1993), no. 2, 153–156, Theorem 1.
-/

public section

namespace TauCeti.StrictCategoricalPullback

open CategoryTheory Limits

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] (F : A ⥤ B) (G : C ⥤ B)

/-- The comparison from the strict pullback of two functors to their categorical pullback. The
equality of the two images of an object becomes an isomorphism. -/
-- The body is exposed: the lemmas on components of morphisms need the values on objects.
@[expose, simps]
def toCategoricalPullback : StrictCategoricalPullback F G ⥤ CategoricalPullback F G where
  obj X := { fst := X.fst, snd := X.snd, iso := eqToIso X.eq }
  map φ := { fst := φ.fst, snd := φ.snd, w := φ.eq }

/-- The comparison with the categorical pullback commutes with the first projections. -/
@[simp]
theorem toCategoricalPullback_comp_π₁ :
    toCategoricalPullback F G ⋙ CategoricalPullback.π₁ F G = π₁ F G := (rfl)

/-- The comparison with the categorical pullback commutes with the second projections. -/
@[simp]
theorem toCategoricalPullback_comp_π₂ :
    toCategoricalPullback F G ⋙ CategoricalPullback.π₂ F G = π₂ F G := (rfl)

/-- The comparison with the categorical pullback is fully faithful. -/
def fullyFaithfulToCategoricalPullback : (toCategoricalPullback F G).FullyFaithful where
  preimage f := { fst := f.fst, snd := f.snd, eq := f.w }

/-- The comparison with the categorical pullback is full. -/
instance full_toCategoricalPullback : (toCategoricalPullback F G).Full :=
  (fullyFaithfulToCategoricalPullback F G).full

/-- The comparison with the categorical pullback is faithful. -/
instance faithful_toCategoricalPullback : (toCategoricalPullback F G).Faithful :=
  (fullyFaithfulToCategoricalPullback F G).faithful

/-- **Strict pullbacks along an isofibration.** If `G` is an isofibration, then the strict pullback
of `F` and `G` is equivalent to the categorical pullback. -/
instance isEquivalence_toCategoricalPullback_of_right [G.IsIsofibration] :
    (toCategoricalPullback F G).IsEquivalence where
  essSurj.mem_essImage Y := by
    obtain ⟨c, ψ, _⟩ := Functor.IsIsofibration.exists_iso_lift G rfl Y.iso
    exact ⟨⟨Y.fst, c, (IsHomLift.domain_eq G Y.iso.hom ψ.hom).symm⟩,
      ⟨CategoricalPullback.mkIso (Iso.refl Y.fst) ψ (by
        have h := IsHomLift.fac' G Y.iso.hom ψ.hom
        simp [toCategoricalPullback, h])⟩⟩

/-- **Strict pullbacks along an isofibration.** If `F` is an isofibration, then the strict pullback
of `F` and `G` is equivalent to the categorical pullback. -/
instance isEquivalence_toCategoricalPullback_of_left [F.IsIsofibration] :
    (toCategoricalPullback F G).IsEquivalence where
  essSurj.mem_essImage Y := by
    obtain ⟨a, ψ, _⟩ := Functor.IsIsofibration.exists_iso_lift F rfl Y.iso.symm
    exact ⟨⟨a, Y.snd, IsHomLift.domain_eq F Y.iso.symm.hom ψ.hom⟩,
      ⟨CategoricalPullback.mkIso ψ (Iso.refl Y.snd) (by
        have h := IsHomLift.fac' F Y.iso.symm.hom ψ.hom
        simp [toCategoricalPullback, h])⟩⟩

end TauCeti.StrictCategoricalPullback
