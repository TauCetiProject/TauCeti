/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Implicit.RepresentedFunctor.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Implicit.GeneratorFunctor

/-!
# Naturality of recursive representation

For a representation-preserving implicit double functor, reducing a path and then
mapping its generator agrees naturally with mapping the path and then reducing it.
The comparison components are equality isomorphisms supplied by preservation of
representing generators. The comparison respects identity and composition of double
functors, without assuming strictness of the generator bicategories.

Transposition supplies the same construction for vertical paths.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definitions 3.1–3.3 and Remark 3.5.
-/

public section

universe s₁ s₂ s₃ u₁ u₂ u₃ h₁ h₂ h₃ v₁ v₂ v₃

namespace TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {O₃ : Type u₃} {H₃ : Quiver.{h₃} O₃} {V₃ : Quiver.{v₃} O₃}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {D₃ : ImplicitDoubleCategory.{s₃} O₃ H₃ V₃}
  {F : ImplicitDoubleFunctor D₁ D₂}
  {R₁ : D₁.HorizontalRepresentation} {R₂ : D₂.HorizontalRepresentation}
  (hF : F.PreservesHorizontalRepresentation R₁ R₂)

include hF in
private theorem repFunctorComparison_naturality {a b : O₁}
    {p q : D₁.HorizontalGlobular a b} (α : p ⟶ q) :
    (F.horizontalGeneratorFunctor a b).map ((R₁.repFunctor a b).map α) ≫
        eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b)) (hF.map_rep q.edge) =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b)) (hF.map_rep p.edge) ≫
        (R₂.repFunctor (F.obj a) (F.obj b)).map
          ((F.toStrictDoubleFunctor.horizontalGlobularFunctor a b).map α) := by
  have h := (F.horizontalGeneratorComparison a b).hom.naturality
    ((R₁.repFunctor a b).map α)
  simp only [Functor.comp_map, horizontalGeneratorComparison_hom_app,
    inducedFunctor_map, HorizontalRepresentation.repFunctor_map_hom] at h
  erw [Functor.map_comp, Functor.map_comp, hF.map_repIso_inv,
    ← Functor.mapIso_hom, hF.map_repIso, Iso.trans_hom, eqToIso.hom] at h
  apply (D₂.singletonFunctor (F.obj a) (F.obj b)).map_injective
  erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  dsimp only [singletonFunctor, inducedFunctor, Functor.toPrefunctor]
  erw [HorizontalRepresentation.repFunctor_map_hom]
  -- Singleton inclusion is faithful. Its boundary transports differ from the
  -- representing-generator transports, so compare the underlying morphisms heterogeneously.
  apply eq_of_heq
  have hh := heq_of_eq h
  erw [Category.assoc, comp_eqToHom_heq_iff,
    heq_eqToHom_comp_iff, heq_eqToHom_comp_iff,
    ← Category.assoc, ← Category.assoc, heq_comp_eqToHom_iff] at hh
  erw [comp_eqToHom_heq_iff, heq_eqToHom_comp_iff]
  erw [Category.assoc] at hh
  exact hh

/-- Mapping representing generators commutes naturally with recursive path reduction.
The components identify the two representing generators by preservation of representation. -/
def repFunctorComparison (a b : O₁) :
    R₁.repFunctor a b ⋙ F.horizontalGeneratorFunctor a b ≅
      F.toStrictDoubleFunctor.horizontalGlobularFunctor a b ⋙
        R₂.repFunctor (F.obj a) (F.obj b) :=
  NatIso.ofComponents (fun p ↦ eqToIso (hF.map_rep p.edge)) (by
    intro p q α
    exact hF.repFunctorComparison_naturality α)

@[simp]
theorem repFunctorComparison_hom_app {a b : O₁} (p : D₁.HorizontalGlobular a b) :
    (hF.repFunctorComparison a b).hom.app p =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b)) (hF.map_rep p.edge) := (rfl)

@[simp]
theorem repFunctorComparison_inv_app {a b : O₁} (p : D₁.HorizontalGlobular a b) :
    (hF.repFunctorComparison a b).inv.app p =
      eqToHom (C := D₂.HorizontalGenerator (F.obj a) (F.obj b))
        (hF.map_rep p.edge).symm := (rfl)

/-- For an identity double functor the reduction comparison is the equality
isomorphism between the two identity composites. -/
@[simp]
theorem repFunctorComparison_id (R : D₁.HorizontalRepresentation) (a b : O₁) :
    (PreservesHorizontalRepresentation.id R).repFunctorComparison a b =
      eqToIso (by
        rw [id_horizontalGeneratorFunctor]
        rfl) := by
  apply Iso.ext
  apply NatTrans.ext
  funext p
  simp only [repFunctorComparison_hom_app, eqToIso.hom, eqToHom_app]
  rfl

/-- The reduction comparison for a composite double functor is the pasted pair
of comparisons. The outer equality isomorphisms identify the composed hom-functors. -/
theorem repFunctorComparison_comp {G : ImplicitDoubleFunctor D₂ D₃}
    {R₃ : D₃.HorizontalRepresentation} (hG : G.PreservesHorizontalRepresentation R₂ R₃)
    (a b : O₁) :
    (hF.comp hG).repFunctorComparison a b =
      eqToIso (by rw [comp_horizontalGeneratorFunctor]; rfl) ≪≫
        Functor.isoWhiskerRight (hF.repFunctorComparison a b)
          (G.horizontalGeneratorFunctor (F.obj a) (F.obj b)) ≪≫
        Functor.isoWhiskerLeft (F.toStrictDoubleFunctor.horizontalGlobularFunctor a b)
          (hG.repFunctorComparison (F.obj a) (F.obj b)) ≪≫
        eqToIso (by
          exact congrArg (fun K ↦ K ⋙ R₃.repFunctor (G.obj (F.obj a)) (G.obj (F.obj b)))
            (StrictDoubleFunctor.comp_horizontalGlobularFunctor F.toStrictDoubleFunctor
              G.toStrictDoubleFunctor a b).symm) := by
  apply Iso.ext
  apply NatTrans.ext
  funext p
  rw [repFunctorComparison_hom_app]
  erw [Iso.trans_hom, NatTrans.comp_app, Iso.trans_hom, NatTrans.comp_app,
    Iso.trans_hom, NatTrans.comp_app]
  simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, repFunctorComparison_hom_app]
  erw [eqToIso.hom, eqToHom_app, eqToIso.hom, eqToHom_app, eqToHom_map,
    eqToHom_trans, eqToHom_trans, eqToHom_trans]
  rfl

end TauCeti.ImplicitDoubleFunctor.PreservesHorizontalRepresentation

namespace TauCeti.RepresentedImplicitDoubleFunctor

open CategoryTheory StrictDoubleCategory

variable {O₁ : Type u₁} {H₁ : Quiver.{h₁} O₁} {V₁ : Quiver.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Quiver.{h₂} O₂} {V₂ : Quiver.{v₂} O₂}
  {D₁ : ImplicitDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : ImplicitDoubleCategory.{s₂} O₂ H₂ V₂}
  {R₁ : D₁.Representation} {R₂ : D₂.Representation}

/-- Reduction of horizontal paths commutes naturally with a represented double functor.
The component, identity and composition formulas are those of
`ImplicitDoubleFunctor.PreservesHorizontalRepresentation.repFunctorComparison`. -/
abbrev horizontalRepFunctorComparison (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    (a b : O₁) :
    R₁.horizontal.repFunctor a b ⋙ F.toImplicitDoubleFunctor.horizontalGeneratorFunctor a b ≅
      F.toStrictDoubleFunctor.horizontalGlobularFunctor a b ⋙
        R₂.horizontal.repFunctor (F.obj a) (F.obj b) :=
  F.horizontal.repFunctorComparison a b

/-- Reduction of vertical paths commutes naturally with a represented double functor.
This is the horizontal comparison on the transpose, so its component, identity and
composition formulas use the same lemmas, with vertical globular cells read left to right. -/
abbrev verticalRepFunctorComparison (F : RepresentedImplicitDoubleFunctor R₁ R₂)
    (a b : O₁) :
    R₁.vertical.repFunctor a b ⋙ F.toImplicitDoubleFunctor.verticalGeneratorFunctor a b ≅
      F.toStrictDoubleFunctor.verticalGlobularFunctor a b ⋙
        R₂.vertical.repFunctor (F.obj a) (F.obj b) :=
  F.vertical.repFunctorComparison a b

end TauCeti.RepresentedImplicitDoubleFunctor
