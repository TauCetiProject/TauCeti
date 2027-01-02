/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
public import TauCeti.CategoryTheory.Abelian.SerreClass.BoundedTorsion
public import TauCeti.CategoryTheory.Preadditive.Isogeny

/-!
# Isogenies in an abelian category

In an abelian category, a morphism is an isogeny, that is, invertible up to a nonzero integer,
exactly when its kernel and its cokernel are killed by nonzero integers. In other words, the
isogenies are the isomorphisms modulo the Serre class of objects of bounded torsion, and inverting
them gives the Serre quotient by that class.

A faithful additive functor out of an abelian category detects isogenies: if `F f` has an inverse
up to a nonzero integer, then so does `f`, even if the inverse of `F f` does not come from a
morphism in the source category. Indeed the integer then kills the kernel and the cokernel of `f`.

## Main results

* `CategoryTheory.Preadditive.isogenies_iff_isBoundedTorsion`: a morphism is an isogeny exactly when
  its kernel and its cokernel have bounded torsion.
* `CategoryTheory.Preadditive.isogenies_eq_isoModSerre`: isogenies are the isomorphisms modulo
  the Serre class of objects of bounded torsion.
* `CategoryTheory.Preadditive.inverseImage_isogenies`: a faithful additive functor preserves and
  detects isogenies.
* `AddCommGrpCat.isogenies_iff`: a homomorphism of abelian groups is an isogeny exactly when a
  nonzero integer `N` kills its kernel and multiplies every element of its target into its image.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Preadditive

open ObjectProperty

variable {C : Type*} [Category* C] [Abelian C]

/-- If nonzero integers annihilate the inclusion of the kernel of `f` and the projection to its
cokernel, then `f` is an isogeny. -/
private lemma isogenies_of_nsmul_eq_zero {X Y : C} (f : X ⟶ Y) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hι : a • kernel.ι f = 0) (hπ : b • cokernel.π f = 0) : isogenies C f := by
  -- Factor `f` as an epimorphism followed by a monomorphism; both factors are isogenies.
  have hfac := Abelian.image.fac f
  have hepi : kernel.ι (Abelian.factorThruImage f) ≫ (a • 𝟙 X) = 0 := by
    have h : kernel.ι (Abelian.factorThruImage f) ≫ f = 0 :=
      (_ ≫= hfac.symm).trans (kernel.condition_assoc _ _ |>.trans zero_comp)
    rw [comp_nsmul, Category.comp_id, ← kernel.lift_ι f _ h, ← comp_nsmul, hι, comp_zero]
  have hmono : (b • 𝟙 Y) ≫ cokernel.π (Abelian.image.ι f) = 0 := by
    have h : f ≫ cokernel.π (Abelian.image.ι f) = 0 := (hfac.symm =≫ _).trans (by simp)
    rw [nsmul_comp, Category.id_comp, ← cokernel.π_desc f _ h, ← nsmul_comp, hπ, zero_comp]
  rw [← hfac]
  refine (isogenies C).comp_mem _ _ ((isogenies_iff _).2 ⟨a, ha, Abelian.epiDesc _ _ hepi, ?_, ?_⟩)
    ((isogenies_iff _).2 ⟨b, hb, Abelian.monoLift _ _ hmono, ?_, ?_⟩)
  · simp
  · simp [← cancel_epi (Abelian.factorThruImage f)]
  · simp [← cancel_mono (Abelian.image.ι f)]
  · simp

/-- In an abelian category, a morphism is an isogeny exactly when its kernel and its cokernel have
bounded torsion. -/
theorem isogenies_iff_isBoundedTorsion {X Y : C} (f : X ⟶ Y) :
    isogenies C f ↔ isBoundedTorsion C (kernel f) ∧ isBoundedTorsion C (cokernel f) := by
  simp only [prop_isBoundedTorsion_iff_exists_isKilledBy]
  constructor
  · intro hf
    obtain ⟨N, hN, g, hfg, hgf⟩ := (isogenies_iff f).1 hf
    refine ⟨⟨N, hN, ?_⟩, ⟨N, hN, ?_⟩⟩ <;> rw [prop_isKilledBy_iff]
    · rw [← cancel_mono (kernel.ι f), nsmul_comp, Category.id_comp, zero_comp,
        ← Category.comp_id (kernel.ι f), ← comp_nsmul, ← hfg, kernel.condition_assoc, zero_comp]
    · rw [← cancel_epi (cokernel.π f), comp_nsmul, Category.comp_id, comp_zero,
        ← Category.id_comp (cokernel.π f), ← nsmul_comp, ← hgf, Category.assoc,
        cokernel.condition, comp_zero]
  · rintro ⟨⟨a, ha, hker⟩, ⟨b, hb, hcoker⟩⟩
    refine isogenies_of_nsmul_eq_zero f ha hb (nsmul_eq_zero_of_isKilledBy hker _) ?_
    rw [← Category.comp_id (cokernel.π f), ← comp_nsmul, (prop_isKilledBy_iff _ _).1 hcoker,
      comp_zero]

variable (C) in
/-- In an abelian category, the isogenies are the isomorphisms modulo the Serre class of objects of
bounded torsion. -/
theorem isogenies_eq_isoModSerre : isogenies C = (isBoundedTorsion C).isoModSerre := by
  ext X Y f
  rw [isogenies_iff_isBoundedTorsion, isoModSerre_iff, monoModSerre_iff, epiModSerre_iff]

/-- A faithful additive functor out of an abelian category preserves and detects isogenies. -/
theorem inverseImage_isogenies {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    [F.Faithful] : (isogenies D).inverseImage F = isogenies C := by
  refine le_antisymm (fun X Y f hf ↦ ?_) (isogenies_le_inverseImage F)
  obtain ⟨N, hN, g, hfg, hgf⟩ := (isogenies_iff _).1 hf
  -- `N` annihilates the images under `F` of the kernel inclusion and of the cokernel projection.
  refine isogenies_of_nsmul_eq_zero f hN hN (F.map_injective ?_) (F.map_injective ?_)
  · rw [F.map_nsmul, F.map_zero, ← Category.comp_id (F.map _), ← comp_nsmul, ← hfg,
      ← F.map_comp_assoc, kernel.condition, F.map_zero, zero_comp]
  · rw [F.map_nsmul, F.map_zero, ← Category.id_comp (F.map _), ← nsmul_comp, ← hgf,
      Category.assoc, ← F.map_comp, cokernel.condition, F.map_zero, comp_zero]

end CategoryTheory.Preadditive

namespace AddCommGrpCat

/-- A homomorphism `f : A ⟶ B` of abelian groups is an isogeny exactly when there is a nonzero
integer `N` which kills the kernel of `f` and such that `N • y` is in the image of `f` for every
`y` in `B`. -/
theorem isogenies_iff {A B : AddCommGrpCat} (f : A ⟶ B) :
    Preadditive.isogenies AddCommGrpCat f ↔
      ∃ N : ℕ, N ≠ 0 ∧ (∀ x, f x = 0 → N • x = 0) ∧ ∀ y, ∃ x, f x = N • y := by
  constructor
  · intro hf
    obtain ⟨N, hN, g, hfg, hgf⟩ := (Preadditive.isogenies_iff f).1 hf
    refine ⟨N, hN, fun x hx ↦ ?_, fun y ↦ ⟨g y, by simpa using ConcreteCategory.congr_hom hgf y⟩⟩
    simpa [hx] using (ConcreteCategory.congr_hom hfg x).symm
  · rintro ⟨N, hN, hker, himage⟩
    refine (Preadditive.isogenies_iff_isBoundedTorsion f).2 ?_
    rw [(ObjectProperty.isBoundedTorsion _).prop_iff_of_iso (kernelIsoKer f),
      (ObjectProperty.isBoundedTorsion _).prop_iff_of_iso (cokernelIsoQuotient f)]
    simp only [ObjectProperty.prop_isBoundedTorsion_iff, nsmul_id_eq_zero_iff]
    refine ⟨⟨N, hN, fun x ↦ Subtype.ext (hker x x.property)⟩, ⟨N, hN, fun y ↦ ?_⟩⟩
    induction y using QuotientAddGroup.induction_on with | _ y
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact himage y

end AddCommGrpCat
