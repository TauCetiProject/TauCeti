/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.CategoryTheory.Localization.Monoidal.Twist
public import TauCeti.CategoryTheory.Monoidal.Scalar.Center

/-!
# Localization at the twists of scalars

Let `S` be a submonoid of the central ring `End (𝟙_ C)` of a monoidal category `C`. If the
localization of `C` at the twists `X ◁ r`, for `r ∈ S`, is monoidal, for example because `C` is
braided, then its central ring is the localization of `End (𝟙_ C)` at `S`. For example, inverting
the integers prime to `p` in the perfect complexes of abelian groups gives a category with central
ring `ℤ_(p)`.

## Main definitions

* `Set.scalarMorphisms S`: the scalars in `S`, as a class of morphisms of `C`.

## Main results

* `Set.scalarMorphisms S` is twist multiplicative for a submonoid `S` (an instance).
* `CategoryTheory.Functor.isLocalization_end_tensorUnit`: the central ring of the localization.

## References

* P. Balmer, *Spectra, spectra, spectra – tensor triangular spectra versus Zariski spectra of
  endomorphism rings*, Algebr. Geom. Topol. 10 (2010), Construction 3.5 and Theorem 3.6.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Set

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The class of the morphisms `𝟙_ C ⟶ 𝟙_ C` given by the scalars in `S`. -/
def scalarMorphisms (S : Set (End (𝟙_ C))) : MorphismProperty C :=
  .ofHoms fun r : S ↦ r.val.asHom

/-- The definition of `Set.scalarMorphisms` as the class of members of a family. -/
lemma scalarMorphisms_def (S : Set (End (𝟙_ C))) :
    S.scalarMorphisms = .ofHoms fun r : S ↦ r.val.asHom := (rfl)

/-- The morphism given by a scalar in `S` lies in `Set.scalarMorphisms S`. -/
lemma scalarMorphisms_of_mem {S : Set (End (𝟙_ C))} {r : End (𝟙_ C)} (hr : r ∈ S) :
    scalarMorphisms S r.asHom :=
  .mk (f := fun r : S ↦ r.val.asHom) ⟨r, hr⟩

/-- A class of morphisms contains `Set.scalarMorphisms S` exactly when it contains the scalars in
`S`. -/
lemma scalarMorphisms_le_iff {S : Set (End (𝟙_ C))} {W : MorphismProperty C} :
    scalarMorphisms S ≤ W ↔ ∀ r ∈ S, W r.asHom := by
  rw [scalarMorphisms_def, MorphismProperty.ofHoms_le_iff, Subtype.forall]

/-- A larger set of scalars gives more morphisms. -/
lemma scalarMorphisms_mono {S T : Set (End (𝟙_ C))} (h : S ⊆ T) :
    scalarMorphisms S ≤ scalarMorphisms T :=
  scalarMorphisms_le_iff.2 fun _ hr ↦ scalarMorphisms_of_mem (h hr)

/-- A morphism from the unit in `Set.scalarMorphisms S` is a scalar in `S`. -/
lemma exists_of_scalarMorphisms {S : Set (End (𝟙_ C))} {U : C} {s : 𝟙_ C ⟶ U}
    (hs : scalarMorphisms S s) : ∃ (e : 𝟙_ C = U), ∃ r ∈ S, r.asHom ≫ eqToHom e = s := by
  obtain ⟨⟨r, hr⟩, h⟩ := (MorphismProperty.ofHoms_iff _ _).1 hs
  obtain rfl : U = 𝟙_ C := congr($(h).right)
  exact ⟨rfl, r, hr, by simpa using ((Arrow.mk_inj _ _).1 h).symm⟩

/-- A scalar lies in `Set.scalarMorphisms S` exactly when it lies in `S`. -/
@[simp]
lemma scalarMorphisms_asHom_iff {S : Set (End (𝟙_ C))} {r : End (𝟙_ C)} :
    scalarMorphisms S r.asHom ↔ r ∈ S := by
  refine ⟨fun h ↦ ?_, scalarMorphisms_of_mem⟩
  obtain ⟨_, t, ht, h⟩ := exists_of_scalarMorphisms h
  obtain rfl : t = r := End.ext (by simpa using h)
  exact ht

instance (S : Submonoid (End (𝟙_ C))) :
    (scalarMorphisms (S : Set (End (𝟙_ C)))).IsTwistMultiplicative where
  isInvertible s hs := by
    obtain ⟨rfl, -⟩ := exists_of_scalarMorphisms hs
    infer_instance
  exists_iso := ⟨_, Iso.refl _, by simpa using scalarMorphisms_of_mem S.one_mem⟩
  exists_tensorHom s t hs ht := by
    obtain ⟨rfl, r, hr, rfl⟩ := exists_of_scalarMorphisms hs
    obtain ⟨rfl, r', hr', rfl⟩ := exists_of_scalarMorphisms ht
    refine ⟨𝟙_ C, λ_ _, ?_⟩
    simpa [tensorHom_def, unitors_equal, unitors_inv_equal] using
      scalarMorphisms_of_mem (S.mul_mem hr' hr)
  le_twists := scalarMorphisms_le_iff.2 fun _ hr ↦
    MorphismProperty.twists_of_unit (scalarMorphisms_of_mem hr)

end Set

namespace CategoryTheory.Functor

open TauCeti Set

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
  {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] (L : C ⥤ D)
  [L.Monoidal] [L.Additive] (S : Submonoid (End (𝟙_ C)))
  [L.IsLocalization (scalarMorphisms (S : Set (End (𝟙_ C)))).twists]

/-- **The central ring of a central localization.** If `L : C ⥤ D` is a monoidal localization
functor for the twists of the scalars in a submonoid `S`, then `End (𝟙_ D)` is the localization of
`End (𝟙_ C)` at `S`. -/
theorem isLocalization_end_tensorUnit :
    letI := L.mapEndTensorUnitRingHom.toAlgebra
    _root_.IsLocalization S (End (𝟙_ D)) := by
  let := L.mapEndTensorUnitRingHom.toAlgebra
  have hL (r : End (𝟙_ C)) : (algebraMap (End (𝟙_ C)) (End (𝟙_ D)) r).asHom =
      ε L ≫ L.map r.asHom ≫ η L :=
    L.mapEndTensorUnitRingHom_apply_asHom r
  have hρ (f : 𝟙_ C ⟶ 𝟙_ C) : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ f ≫ (ρ_ (𝟙_ C)).hom = f := by
    simp [← unitors_equal, ← unitors_inv_equal]
  refine (isLocalization_iff_isLocalizationMap ..).2 ⟨fun r ↦ ?_, fun z ↦ ?_, fun {x y} h ↦ ?_⟩
  · have : IsIso (L.map r.val.asHom) := Localization.inverts L (scalarMorphisms S).twists _
      (MorphismProperty.twists_of_unit (scalarMorphisms_of_mem r.property))
    rw [isUnit_iff_isIso, hL]
    infer_instance
  · obtain ⟨_, _, f, hs, h⟩ := MorphismProperty.exists_comp_map_eq_map
      (S := scalarMorphisms (S : Set (End (𝟙_ C)))) L (η L ≫ z.asHom ≫ ε L)
    obtain ⟨rfl, r, hr, rfl⟩ := exists_of_scalarMorphisms hs
    refine ⟨(.of (f ≫ (ρ_ _).hom), ⟨r, hr⟩), ?_⟩
    replace h := h =≫ L.map (ρ_ _).hom
    simp only [Category.assoc, ← L.map_comp, eqToHom_refl, Category.comp_id, hρ] at h
    rw [mul_comm]
    ext
    simp [hL, ← h]
  · replace h : L.map x.asHom = L.map y.asHom := by
      have := congr(η L ≫ $(h).asHom ≫ ε L)
      simpa [hL] using this
    obtain ⟨_, _, hs, h⟩ := (MorphismProperty.map_eq_map_iff_exists_twist
      (S := scalarMorphisms (S : Set (End (𝟙_ C)))) L _ _).1 h
    obtain ⟨rfl, r, hr, rfl⟩ := exists_of_scalarMorphisms hs
    replace h := h =≫ (ρ_ _).hom
    simp only [Category.assoc, eqToHom_refl, Category.comp_id, hρ] at h
    exact ⟨⟨r, hr⟩, End.ext (by simpa using h)⟩

end CategoryTheory.Functor
