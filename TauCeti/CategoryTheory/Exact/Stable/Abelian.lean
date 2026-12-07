/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Exact.Projective
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence

/-!
# Projective stable categories of equivalent abelian categories

For an abelian category `C` with its maximal exact structure, the projective stable category is
the quotient of `C` by the morphisms factoring through a projective object. An additive
equivalence `e : C ≌ D` of abelian categories preserves and reflects projective objects, so it
identifies the two ideals of maps through projectives
(`TauCeti.ExactStructure.abelian_projectiveStableIdeal_eq_comap`) and descends to an equivalence of
projective stable categories (`TauCeti.ExactStructure.abelianProjectiveStableEquivalence`).
Consequently stable morphisms between `X` and `Y` correspond to stable morphisms between
`e.functor.obj X` and `e.functor.obj Y` (`TauCeti.ExactStructure.abelianStableHomAddEquiv`),
compatibly with postcomposition by morphisms of `C`, that is, naturally in the target
(`TauCeti.ExactStructure.abelianStableHomAddEquiv_naturality`).

This is used to move stable `Hom` groups between modules over a ring and modules over the
corresponding one-object preadditive category.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v₁ v₂ u₁ u₂

namespace TauCeti.ExactStructure

variable {C : Type u₁} [Category.{v₁} C] [Abelian C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]
variable (e : C ≌ D) [e.functor.Additive]

/-- An additive equivalence of abelian categories identifies the morphisms factoring through a
projective object with the morphisms whose image factors through a projective object. -/
theorem abelian_projectiveStableIdeal_eq_comap :
    (abelian C).projectiveStableIdeal = (abelian D).projectiveStableIdeal.comap e.functor := by
  ext X Y f
  rw [MorphismIdeal.mem_comap_hom, mem_projectiveStableIdeal_iff, mem_projectiveStableIdeal_iff,
    ObjectProperty.factorsThrough_iff, ObjectProperty.factorsThrough_iff]
  constructor
  · rintro ⟨P, hP, i, p, rfl⟩
    have := (abelian_isProjective_iff P).1 hP
    exact ⟨e.functor.obj P, (abelian_isProjective_iff _).2 ((e.map_projective_iff P).2 this),
      e.functor.map i, e.functor.map p, e.functor.map_comp i p⟩
  · rintro ⟨P, hP, i, p, hf⟩
    have := (abelian_isProjective_iff P).1 hP
    -- Pull the factorization back through `e.inverse.obj P ≅` a preimage of `P`.
    have : Projective (e.inverse.obj P) := e.symm.map_projective_iff P |>.2 inferInstance
    refine ⟨e.inverse.obj P, (abelian_isProjective_iff _).2 this,
      e.functor.preimage (i ≫ e.counitInv.app P), e.functor.preimage (e.counit.app P ≫ p),
      e.functor.map_injective ?_⟩
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, Category.assoc,
      Iso.inv_hom_id_app_assoc, hf]

/-- An additive equivalence of abelian categories induces an equivalence of their projective
stable categories. -/
def abelianProjectiveStableEquivalence :
    (abelian C).ProjectiveStableCategory ≌ (abelian D).ProjectiveStableCategory :=
  MorphismIdeal.mapEquivalence e _ _ (abelian_projectiveStableIdeal_eq_comap e)

instance : (abelianProjectiveStableEquivalence e).functor.Additive := by
  unfold abelianProjectiveStableEquivalence
  infer_instance

/-- The induced stable equivalence is compatible with the quotient functors. -/
def projectiveStableFunctorCompAbelianProjectiveStableEquivalenceIso :
    (abelian C).projectiveStableFunctor ⋙ (abelianProjectiveStableEquivalence e).functor ≅
      e.functor ⋙ (abelian D).projectiveStableFunctor :=
  eqToIso (by
    rw [abelianProjectiveStableEquivalence, MorphismIdeal.mapEquivalence_functor]
    exact MorphismIdeal.quotientFunctor_comp_map _ _ _ _)

/-- An additive equivalence of abelian categories identifies the stable morphisms from `X` to `Y`
with the stable morphisms from `e.functor.obj X` to `e.functor.obj Y`. -/
def abelianStableHomAddEquiv (X Y : C) :
    ((abelian C).projectiveStableFunctor.obj X ⟶ (abelian C).projectiveStableFunctor.obj Y) ≃+
      ((abelian D).projectiveStableFunctor.obj (e.functor.obj X) ⟶
        (abelian D).projectiveStableFunctor.obj (e.functor.obj Y)) :=
  let α := projectiveStableFunctorCompAbelianProjectiveStableEquivalenceIso e
  (AddEquiv.mk' (abelianProjectiveStableEquivalence e).fullyFaithfulFunctor.homEquiv
      fun _ _ ↦ (abelianProjectiveStableEquivalence e).functor.map_add).trans
    (Linear.homCongr ℤ (α.app X) (α.app Y)).toAddEquiv

/-- The identification of stable morphisms conjugates by the compatibility isomorphism. -/
theorem abelianStableHomAddEquiv_apply {X Y : C}
    (φ : (abelian C).projectiveStableFunctor.obj X ⟶ (abelian C).projectiveStableFunctor.obj Y) :
    abelianStableHomAddEquiv e X Y φ =
      (projectiveStableFunctorCompAbelianProjectiveStableEquivalenceIso e).inv.app X ≫
        (abelianProjectiveStableEquivalence e).functor.map φ ≫
          (projectiveStableFunctorCompAbelianProjectiveStableEquivalenceIso e).hom.app Y := by
  rw [abelianStableHomAddEquiv, AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv]
  -- The first step sends `φ` to its image under the stable equivalence, by
  -- `Functor.FullyFaithful.homEquiv_apply`.
  exact (Linear.homCongr_apply ℤ
    ((projectiveStableFunctorCompAbelianProjectiveStableEquivalenceIso e).app X)
    ((projectiveStableFunctorCompAbelianProjectiveStableEquivalenceIso e).app Y) _).trans
      (Category.assoc _ _ _)

/-- The identification of stable morphisms is natural in the target. -/
theorem abelianStableHomAddEquiv_naturality {X Y Y' : C}
    (φ : (abelian C).projectiveStableFunctor.obj X ⟶ (abelian C).projectiveStableFunctor.obj Y)
    (g : Y ⟶ Y') :
    abelianStableHomAddEquiv e X Y' (φ ≫ (abelian C).projectiveStableFunctor.map g) =
      abelianStableHomAddEquiv e X Y φ ≫
        (abelian D).projectiveStableFunctor.map (e.functor.map g) := by
  have h := (projectiveStableFunctorCompAbelianProjectiveStableEquivalenceIso e).hom.naturality g
  simp only [Functor.comp_map] at h
  simp only [abelianStableHomAddEquiv_apply, Functor.map_comp, Category.assoc, h]

end TauCeti.ExactStructure
