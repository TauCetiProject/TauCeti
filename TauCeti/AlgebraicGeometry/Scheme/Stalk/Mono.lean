/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Local rings along monomorphisms

The canonical morphism `Spec 𝒪_{X,x} ⟶ X` determines the local ring at `x`. If it factors through
a monomorphism of schemes `i : Z ⟶ X`, then `i` induces an isomorphism of local rings at the point
of `Z` over `x` (`AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_of_mono`): the factorization gives a
map `𝒪_{Z,z} ⟶ 𝒪_{X,x}`, and both composites with `i^♯ : 𝒪_{X,x} ⟶ 𝒪_{Z,z}` are identities
because `i` and the canonical morphisms from spectra of local rings are monomorphisms.

At a point `y` whose local ring is a field, for instance a generic point of an integral scheme,
the residue map `𝒪_{Y,y} ⟶ κ(y)` is an isomorphism
(`AlgebraicGeometry.Scheme.isIso_residue_of_isField`), so that `Spec κ(y) ⟶ Y` is the canonical
morphism `Spec 𝒪_{Y,y} ⟶ Y`. Together, these compute the local rings of the fibre of a morphism
over such a point (`AlgebraicGeometry.Scheme.Hom.isIso_stalkMap_fiberι`).
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

/-- At a point whose local ring is a field, the residue map `𝒪_{Y,y} ⟶ κ(y)` is an isomorphism. -/
lemma isIso_residue_of_isField {y : Y} (hy : IsField (Y.presheaf.stalk y)) :
    IsIso (Y.residue y) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, Y.residue_surjective y⟩
  exact ker_residue.trans ((isField_iff_maximalIdeal_eq).mp hy)

/-- If the canonical morphism `Spec 𝒪_{X,x} ⟶ X` factors through a monomorphism `i : Z ⟶ X` as
`g ≫ i`, then `i` induces an isomorphism of local rings at the image under `g` of the closed
point. -/
theorem Hom.isIso_stalkMap_of_mono (i : Z ⟶ X) [Mono i] {x : X}
    (g : Spec (X.presheaf.stalk x) ⟶ Z) (hg : g ≫ i = X.fromSpecStalk x) :
    IsIso (i.stalkMap (g (closedPoint _))) := by
  have hz : i (g (closedPoint _)) = x := by
    -- `closedPoint _` is a point of `Spec`, so `Scheme.Hom.comp_apply` is applied as a term.
    refine (Scheme.Hom.comp_apply g i _).symm.trans ?_
    rw [hg]
    exact Scheme.fromSpecStalk_closedPoint
  -- `s : 𝒪_{Z,z} ⟶ 𝒪_{X,x}` is the map of local rings of `g`, where `z` is the image of the closed
  -- point, and `c : 𝒪_{X,x} ⟶ 𝒪_{X,i z}` identifies the local rings at the equal points `i z`
  -- and `x`.
  let s := Scheme.stalkClosedPointTo g
  let c := X.presheaf.stalkSpecializes (specializes_of_eq hz)
  have hs : Spec.map s ≫ Z.fromSpecStalk _ = g := Scheme.Spec_stalkClosedPointTo_fromSpecStalk g
  have hc : Spec.map c ≫ X.fromSpecStalk x = X.fromSpecStalk _ :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk _
  have hi := Scheme.SpecMap_stalkMap_fromSpecStalk i (x := g (closedPoint _))
  refine ⟨s ≫ c, Spec.map_injective ?_, Spec.map_injective ?_⟩
  · -- Cancel the monomorphism `Spec 𝒪_{X,i z} ⟶ X`.
    rw [← cancel_mono (X.fromSpecStalk _)]
    simp only [Spec.map_comp, Spec.map_id, Category.id_comp, Category.assoc]
    rw [hi, reassoc_of% hs, hg, hc]
  · -- Cancel the monomorphisms `Spec 𝒪_{Z,z} ⟶ Z` and `i`.
    rw [← cancel_mono (Z.fromSpecStalk _), ← cancel_mono i]
    simp only [Spec.map_comp, Spec.map_id, Category.id_comp, Category.assoc]
    rw [reassoc_of% hs, hg, hc, hi]

end AlgebraicGeometry.Scheme
