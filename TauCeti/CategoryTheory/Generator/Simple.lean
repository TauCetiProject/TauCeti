/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Generator.Preadditive
public import TauCeti.CategoryTheory.Abelian.Subobject.Coatom
public import TauCeti.CategoryTheory.Generator.Biproduct
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic
public import TauCeti.CategoryTheory.Simple.Artinian

/-!
# Simple quotients and projective generators

In a Noetherian abelian category a projective object generates precisely when every
simple is its quotient. Given enough projectives and finitely many simple classes, we
may therefore take the sum of projectives mapping onto the simple representatives.
These epimorphisms need not be essential.

Every simple object is a quotient of any separator. Since an Artinian object has only
finitely many simple quotients up to isomorphism, an Artinian separator gives
finiteness of all simple classes.

See Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories*, §1.8, and Douglas,
Schommer-Pries and Snyder, *The balanced tensor product of module categories*, Prop. 1.4.
-/

public section

open CategoryTheory Limits

universe v u

/-- Every simple object is a quotient of a separator. -/
theorem CategoryTheory.IsSeparator.exists_epi_of_simple {C : Type*} [Category* C]
    [HasZeroMorphisms C] [HasEqualizers C] [HasImages C] {G : C} (hG : IsSeparator G)
    (S : C) [Simple S] : ∃ p : G ⟶ S, Epi p := by
  obtain ⟨_, ⟨⟨⟩⟩, p, hp⟩ := ObjectProperty.IsSeparating.exists_hom_ne_zero hG
    (Simple.not_isZero S)
  exact ⟨p, epi_of_ne_zero_to_simple hp⟩

namespace TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An abelian category with an Artinian separator has finitely many simple classes. -/
theorem _root_.CategoryTheory.IsSeparator.finite_simpleClasses {G : C}
    (hG : IsSeparator G) [IsArtinianObject G] : Finite (SimpleClasses C) := by
  apply Set.finite_univ_iff.mp
  refine (finite_simpleQuotients G).subset fun S _ ↦ ?_
  exact hG.exists_epi_of_simple S.repr

variable [∀ X : C, IsCoatomic (Subobject X)]

/-- In an abelian category with coatomic subobject lattices, a projective object is a
separator if and only if it maps onto every simple object. -/
theorem isSeparator_iff_forall_exists_epi_simple (G : C) [Projective G] :
    IsSeparator G ↔ ∀ (S : C) [Simple S], ∃ p : G ⟶ S, Epi p := by
  constructor
  · exact fun hG S _ ↦ hG.exists_epi_of_simple S
  · intro hG
    refine (Preadditive.isSeparator_iff G).2 fun X Y f hf ↦ ?_
    by_contra h
    have hI : ¬ IsZero (image f) := fun hz ↦
      image_ne_zero_of_ne_zero h (hz.eq_of_src _ _)
    have := Subobject.nontrivial_of_not_isZero hI
    obtain ⟨K, hK⟩ := IsCoatomic.exists_coatom (Subobject (image f))
    have := simple_cokernel_of_isCoatom K.arrow (by rwa [Subobject.mk_arrow])
    obtain ⟨p, hp⟩ := hG (cokernel K.arrow)
    -- Lift through the simple quotient of the image, then cancel the image inclusion.
    let q := factorThruImage f ≫ cokernel.π K.arrow
    let t := Projective.factorThru p q
    have ht : t ≫ factorThruImage f = 0 := by
      rw [← cancel_mono (image.ι f), Category.assoc, image.fac, hf, zero_comp]
    apply Simple.not_isZero (cokernel K.arrow)
    exact IsZero.of_epi_eq_zero p (by
      rw [← Projective.factorThru_comp p q, ← Category.assoc, ht, zero_comp])

/-- In an abelian category with coatomic subobject lattices, a biproduct of projective
objects is a separator if every simple object is a quotient of some summand. -/
theorem isSeparator_biproduct_of_forall_exists_epi_simple {ι : Type*} (E : ι → C)
    [HasBiproduct E] [∀ i, Projective (E i)]
    (h : ∀ (S : C) [Simple S], ∃ (i : ι) (p : E i ⟶ S), Epi p) :
    IsSeparator (⨁ E) := by
  have : Projective (⨁ E) := Projective.of_isColimit_cofan (biproduct.isColimit E)
  refine (isSeparator_iff_forall_exists_epi_simple _).2 fun S _ ↦ ?_
  obtain ⟨i, p, hp⟩ := h S
  exact ⟨biproduct.π E i ≫ p, inferInstance⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- In an abelian category with coatomic subobject lattices, enough projectives and
finitely many simple classes, one obtains a projective generator by summing projective
objects mapping onto the simple representatives. -/
theorem exists_projective_separator_of_finite_simpleClasses [EnoughProjectives C]
    [Finite (SimpleClasses C)] : ∃ G : C, Projective G ∧ IsSeparator G := by
  let E := fun S : SimpleClasses C ↦ Projective.over S.repr
  refine ⟨⨁ E, Projective.of_isColimit_cofan (biproduct.isColimit E),
    isSeparator_biproduct_of_forall_exists_epi_simple E ?_⟩
  intro S hS
  exact ⟨SimpleClasses.classOf S,
    Projective.π _ ≫ (SimpleClasses.classOfReprIso S).hom, inferInstance⟩

end TauCeti
