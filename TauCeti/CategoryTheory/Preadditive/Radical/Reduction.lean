/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.Radical.Basic
public import TauCeti.CategoryTheory.Preadditive.Endomorphism
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Quotienting a preadditive category by its radical

Quotienting by an ideal contained in the Jacobson radical reflects isomorphisms.
The quotient by the radical itself has zero radical, and its endomorphism rings
are the corresponding ring quotients. See D. Simson, *On pure global dimension of
locally finitely presented Grothendieck categories*, §1, p. 93.
-/

public section

universe v u

open CategoryTheory

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- An endomorphism congruent to the identity modulo the radical is invertible. -/
theorem isIso_of_sub_id_mem_jacobsonRadical {X : C} {f : X ⟶ X}
    (hf : f - 𝟙 X ∈ jacobsonRadical X X) : IsIso f := by
  simpa only [neg_sub, Category.comp_id, sub_sub_cancel] using
    (mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp (neg_mem hf)) (𝟙 X)

/-- Invertibility modulo an ideal contained in the radical implies invertibility in the source. -/
theorem MorphismIdeal.quotientFunctor_reflectsIsomorphisms {I : MorphismIdeal C}
    (hI : I ≤ jacobsonRadicalIdeal C) : I.quotientFunctor.ReflectsIsomorphisms where
  reflects f hf := by
    obtain ⟨g, hfg, hgf⟩ := (I.isIso_quotientFunctor_map_iff f).mp hf
    have : IsIso (f ≫ g) := isIso_of_sub_id_mem_jacobsonRadical (by
      simpa only [jacobsonRadicalIdeal_hom] using hI _ _ hfg)
    have : IsIso (g ≫ f) := isIso_of_sub_id_mem_jacobsonRadical (by
      simpa only [jacobsonRadicalIdeal_hom] using hI _ _ hgf)
    have : IsSplitMono f := .mk' ⟨g ≫ inv (f ≫ g), by simp [← Category.assoc]⟩
    have : IsSplitEpi f := .mk' ⟨inv (g ≫ f) ≫ g, by simp⟩
    exact isIso_of_mono_of_isSplitEpi f

/-- An isomorphism modulo the radical lifts to an isomorphism. -/
instance : (jacobsonRadicalIdeal C).quotientFunctor.ReflectsIsomorphisms :=
  MorphismIdeal.quotientFunctor_reflectsIsomorphisms le_rfl

/-- The image of a morphism in the radical quotient is radical precisely when it vanishes. -/
@[simp]
theorem quotientFunctor_map_mem_jacobsonRadical_iff {X Y : C} (f : X ⟶ Y) :
    let Q := (jacobsonRadicalIdeal C).quotientFunctor
    Q.map f ∈ jacobsonRadical (Q.obj X) (Q.obj Y) ↔ Q.map f = 0 := by
  intro Q
  refine ⟨fun hf ↦ (MorphismIdeal.quotientFunctor_map_eq_zero_iff _).mpr ?_,
    fun hf ↦ hf ▸ zero_mem _⟩
  rw [jacobsonRadicalIdeal_hom]
  apply mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mpr
  intro g
  have h := mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp hf (Q.map g)
  apply (isIso_iff_of_reflects_iso (𝟙 X - f ≫ g) Q).mp
  rwa [Q.map_sub, Q.map_id, Q.map_comp]

/-- The quotient of a preadditive category by its Jacobson radical has zero radical. -/
@[simp]
theorem jacobsonRadicalIdeal_quotient_eq_bot :
    jacobsonRadicalIdeal (jacobsonRadicalIdeal C).Quotient = ⊥ := by
  let I := jacobsonRadicalIdeal C
  refine eq_bot_iff.mpr fun X Y f hf ↦ ?_
  obtain ⟨X, rfl⟩ : ∃ X' : C, I.quotientFunctor.obj X' = X :=
    ⟨X.as, I.quotientFunctor_obj_as X⟩
  obtain ⟨Y, rfl⟩ : ∃ Y' : C, I.quotientFunctor.obj Y' = Y :=
    ⟨Y.as, I.quotientFunctor_obj_as Y⟩
  obtain ⟨g, rfl⟩ := I.quotientFunctor.map_surjective f
  rw [jacobsonRadicalIdeal_hom] at hf
  exact MorphismIdeal.mem_bot.mpr ((quotientFunctor_map_mem_jacobsonRadical_iff g).mp hf)

private theorem ker_mapEndRingHom_radicalQuotient (X : C) :
    RingHom.ker ((jacobsonRadicalIdeal C).quotientFunctor.mapEndRingHom X) =
      Ring.jacobson (End X) := by
  ext f
  rw [RingHom.mem_ker, End.ext_iff, Functor.mapEndRingHom_apply_asHom, End.zero_asHom,
    MorphismIdeal.quotientFunctor_map_eq_zero_iff, jacobsonRadicalIdeal_hom,
    mem_jacobsonRadical_self_iff_mem_jacobson]

/-- Endomorphisms of the image of `X` in the radical quotient form the quotient of
`End X` by its Jacobson radical. -/
noncomputable def endRingEquivRadicalQuotient (X : C) :
    End X ⧸ Ring.jacobson (End X) ≃+*
      End ((jacobsonRadicalIdeal C).quotientFunctor.obj X) :=
  (Ideal.quotEquivOfEq (ker_mapEndRingHom_radicalQuotient X).symm).trans
    (RingHom.quotientKerEquivOfSurjective
      ((jacobsonRadicalIdeal C).quotientFunctor.mapEndRingHom_surjective X))

/-- The comparison on endomorphism rings sends a class to its quotient morphism. -/
@[simp]
theorem endRingEquivRadicalQuotient_mk {X : C} (f : End X) :
    endRingEquivRadicalQuotient X (Ideal.Quotient.mk _ f) =
      (jacobsonRadicalIdeal C).quotientFunctor.mapEndRingHom X f := by
  simp [endRingEquivRadicalQuotient, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

end TauCeti
