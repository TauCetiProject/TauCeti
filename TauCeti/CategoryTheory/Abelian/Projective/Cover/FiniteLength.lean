/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.CategoryTheory.Abelian.Projective.Cover
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.CategoryTheory.Subobject.Length
import TauCeti.CategoryTheory.Abelian.Fitting
import TauCeti.CategoryTheory.Abelian.Length
import TauCeti.CategoryTheory.Preadditive.Projective.Cover

/-!
# Projective covers in finite-length abelian categories

With projective covers for a complete family of simple objects, every finite-length
projective decomposes into a finite biproduct of the covers.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} (S : ι → C) [∀ i, Simple (S i)]
  (P : ι → (isProjective C).FullSubcategory) (π : ∀ i, (P i).obj ⟶ S i)
  (hπ : ∀ i, IsEssentialEpi (π i))

include hπ

local instance : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts

/-- In a finite-length projective family with covers of all simple heads, every projective
is a finite biproduct of the chosen covers. -/
theorem exists_biproduct_iso_of_projective_covers
    (hfin : ∀ X : (isProjective C).FullSubcategory, CategoryTheory.length X.obj ≠ ⊤)
    (hs : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i))
    (X : (isProjective C).FullSubcategory) :
    ∃ (n : ℕ) (f : Fin n → ι), Nonempty (X.obj ≅ ⨁ fun j => (P (f j)).obj) := by
  obtain ⟨n, Q, hQ, _, ⟨e⟩⟩ := exists_iso_biproduct_of_length_ne_top (hfin X)
  have h (j : Fin n) : ∃ i, Nonempty (Q j ≅ (P i).obj) := by
    let R : Retract (Q j) X.obj := ((biproduct.bicone Q).retract j).trans e.symm.retract
    let : Projective (Q j) := (isProjective C).prop_of_retract R X.property
    let : IsLocalRing (End (Q j)) := hQ j
    have hQ' : Indecomposable (Q j) := indecomposable_of_isLocalRing_end
    obtain ⟨T, q, hT, hq⟩ := CategoryTheory.exists_simple_quotient_of_length_ne_top hQ'.1
        (hfin ⟨Q j, inferInstance⟩)
    obtain ⟨i, ⟨eT⟩⟩ := hs T hT
    let : Epi q := hq
    let : Projective (P i).obj := (P i).property
    have hne : q ≫ eT.hom ≠ 0 :=
      fun hz ↦ Simple.not_isZero (S i) (IsZero.of_epi_eq_zero _ hz)
    obtain ⟨eQ, _⟩ := (isEssentialEpi_of_isLocalRing_end hne).exists_iso (hπ i)
    exact ⟨i, ⟨eQ⟩⟩
  choose f hf using h
  exact ⟨n, f, ⟨e ≪≫ biproduct.mapIso (fun j => (hf j).some)⟩⟩

end TauCeti
