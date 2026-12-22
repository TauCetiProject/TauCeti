/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Spaces.Basic
public import TauCeti.AlgebraicTopology.SimplicialCategory.HomotopyCategory
public import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Morphisms in the homotopy category of spaces

Every morphism in the homotopy category of the simplicial category of Kan complexes
is represented by a simplicial map. Two maps represent the same morphism precisely
when there is a simplicial homotopy between them. A map represents an isomorphism
precisely when it is a weak homotopy equivalence.
-/

public section

open CategoryTheory MonoidalCategory TauCeti SimplicialHomotopyCategory

universe u

namespace SSet

namespace SpacesΔ

variable {A B C : SpacesΔ.{u}}

/-- A simplicial map of Kan complexes gives a morphism in their homotopy category. -/
noncomputable def homotopyClass (g : A.obj ⟶ B.obj) : of A ⟶ of B :=
  homMk ((ihomObj₀Equiv _ _).symm g)

/-- Every morphism in the homotopy category is represented by a simplicial map. -/
lemma homotopyClass_surjective :
    Function.Surjective (homotopyClass (A := A) (B := B)) :=
  (homMk_surjective (X := A) (Y := B)).comp (ihomObj₀Equiv A.obj B.obj).symm.surjective

/-- Two maps of Kan complexes give the same morphism exactly when they are homotopic. -/
lemma homotopyClass_eq_iff {g h : A.obj ⟶ B.obj} :
    homotopyClass g = homotopyClass h ↔ Nonempty (Homotopy g h) := by
  have : KanComplex B.obj := B.property
  rw [← homEquiv.apply_eq_iff_eq, homotopyClass, homotopyClass]
  -- `erw` identifies the enriched hom of Kan complexes with the underlying internal hom.
  erw [homEquiv_homMk, homEquiv_homMk]
  exact π₀_mk_ihomObj₀Equiv_symm_eq_iff g h

@[simp]
lemma homotopyClass_id (A : SpacesΔ.{u}) : homotopyClass (𝟙 A.obj) = 𝟙 (of A) := by
  rw [homotopyClass, ihomObj₀Equiv_symm_eq_unitHomEquiv]
  exact homMk_eId A

@[simp]
lemma homotopyClass_comp (g : A.obj ⟶ B.obj) (h : B.obj ⟶ C.obj) :
    homotopyClass (g ≫ h) = homotopyClass g ≫ homotopyClass h := by
  rw [homotopyClass, homotopyClass, homotopyClass]
  -- As above, the vertices have internal-hom types while `homMk` expects enriched homs.
  erw [homMk_comp_homMk]
  apply congrArg (homMk (X := A) (Y := C))
  rw [ihomObj₀Equiv_symm_eq_unitHomEquiv, ihomObj₀Equiv_symm_eq_unitHomEquiv,
    ihomObj₀Equiv_symm_eq_unitHomEquiv]
  exact congrArg (unitHomEquiv _) (eHomEquiv_comp SSet g h)

/-- A map of Kan complexes is a weak homotopy equivalence precisely when its
class in the homotopy category of spaces is invertible. -/
lemma isIso_homotopyClass_iff (f : A.obj ⟶ B.obj) :
    IsIso (homotopyClass f) ↔ IsWeakHomotopyEquivalence f := by
  have : KanComplex A.obj := A.property
  have : KanComplex B.obj := B.property
  rw [isWeakHomotopyEquivalence_iff_exists_homotopy_inverse]
  constructor
  · rintro ⟨⟨g, hfg, hgf⟩⟩
    obtain ⟨g, rfl⟩ := homotopyClass_surjective (A := B) (B := A) g
    refine ⟨g, ?_, ?_⟩
    · rw [← homotopyClass_eq_iff, homotopyClass_comp, homotopyClass_id, hfg]
    · rw [← homotopyClass_eq_iff, homotopyClass_comp, homotopyClass_id, hgf]
  · rintro ⟨g, hfg, hgf⟩
    refine ⟨⟨homotopyClass g, ?_, ?_⟩⟩
    · rw [← homotopyClass_comp, homotopyClass_eq_iff.mpr hfg, homotopyClass_id]
    · rw [← homotopyClass_comp, homotopyClass_eq_iff.mpr hgf, homotopyClass_id]

end SpacesΔ

end SSet
