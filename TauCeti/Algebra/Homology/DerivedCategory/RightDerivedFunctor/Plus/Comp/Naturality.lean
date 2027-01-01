/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Comp.Basic

/-!
# Naturality of composition for bounded below derived functors

For an additive functor `F`, the comparison `R(G ∘ F) ⟶ RG ∘ RF` is natural in `G`.
If `F` takes injectives to `G`-acyclic objects and `G` is left exact, this gives a natural
comparison isomorphism even when the composite is specified only up to isomorphism.
For example, when `G` takes supported sections on an open, naturality gives compatibility
with restriction.
-/

public section

open CategoryTheory DerivedCategory Limits

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C] [EnoughInjectives D]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) [F.Additive] {G G' : D ⥤ E} [G.Additive] [G'.Additive]

/-- The canonical comparison from the derived composite to the composite of the derived
functors is natural in the outer functor, without an acyclicity condition. -/
@[reassoc]
lemma rightDerivedFunctorPlusCompTrans_naturality (α : G ⟶ G') :
    (whiskerLeft F α).rightDerivedFunctorPlus ≫ F.rightDerivedFunctorPlusCompTrans G' =
      F.rightDerivedFunctorPlusCompTrans G ≫
        whiskerLeft F.rightDerivedFunctorPlus α.rightDerivedFunctorPlus := by
  apply rightDerived_ext _ (F ⋙ G).rightDerivedFunctorPlusUnit (CochainComplex.Plus.quasiIso C)
  ext K
  have comm : (whiskerLeft F α).mapCochainComplexPlus.app K ≫
        (mapCochainComplexPlusCompIso (Iso.refl (F ⋙ G'))).inv.app K =
      (mapCochainComplexPlusCompIso (Iso.refl (F ⋙ G))).inv.app K ≫
        α.mapCochainComplexPlus.app (F.mapCochainComplexPlus.obj K) := by
    ext i
    simp
  simp only [NatTrans.comp_app, whiskerLeft_app, NatTrans.rightDerivedFunctorPlus_fac_app_assoc,
    comp_rightDerivedFunctorPlusCompTrans_app, comp_rightDerivedFunctorPlusCompTrans_app_assoc,
    α.rightDerivedFunctorPlus.naturality]
  rw [← Functor.map_comp_assoc, comm, Functor.map_comp_assoc]

variable {P P' : C ⥤ E} [P.Additive] [P'.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteLimits G']

noncomputable section

/-- Grothendieck's composition comparison for a functor `P` identified with `F ⋙ G`. -/
def rightDerivedFunctorPlusCompIsoOfIso (e : F ⋙ G ≅ P)
    (h : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) :
    P.rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
  let i : P.rightDerivedFunctorPlus ≅ (F ⋙ G).rightDerivedFunctorPlus :=
    { hom := e.inv.rightDerivedFunctorPlus
      inv := e.hom.rightDerivedFunctorPlus
      hom_inv_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.inv_hom_id,
        NatTrans.rightDerivedFunctorPlus_id]
      inv_hom_id := by rw [← NatTrans.rightDerivedFunctorPlus_comp, e.hom_inv_id,
        NatTrans.rightDerivedFunctorPlus_id] }
  i ≪≫ F.rightDerivedFunctorPlusCompIso G h

/-- The isomorphism is induced by the given identification and the canonical comparison. -/
lemma rightDerivedFunctorPlusCompIsoOfIso_hom (e : F ⋙ G ≅ P)
    (h : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) :
    (F.rightDerivedFunctorPlusCompIsoOfIso e h).hom =
      e.inv.rightDerivedFunctorPlus ≫ F.rightDerivedFunctorPlusCompTrans G := by
  simp only [rightDerivedFunctorPlusCompIsoOfIso, Iso.trans_hom, rightDerivedFunctorPlusCompIso_hom]

instance (e : F ⋙ G ≅ P) (h : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) :
    NatTrans.CommShift (F.rightDerivedFunctorPlusCompIsoOfIso e h).hom ℤ := by
  rw [rightDerivedFunctorPlusCompIsoOfIso_hom]
  infer_instance

/-- Compatible maps of outer functors and of the specified composites induce a
commutative square of derived composition isomorphisms. -/
@[reassoc]
lemma rightDerivedFunctorPlusCompIsoOfIso_hom_naturality (e : F ⋙ G ≅ P) (e' : F ⋙ G' ≅ P')
    (h : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I))
    (h' : ∀ I : C, Injective I → G'.IsRightAcyclic (F.obj I))
    (α : G ⟶ G') (β : P ⟶ P') (comm : whiskerLeft F α ≫ e'.hom = e.hom ≫ β) :
    β.rightDerivedFunctorPlus ≫ (F.rightDerivedFunctorPlusCompIsoOfIso e' h').hom =
      (F.rightDerivedFunctorPlusCompIsoOfIso e h).hom ≫
        whiskerLeft F.rightDerivedFunctorPlus α.rightDerivedFunctorPlus := by
  have hβ : β ≫ e'.inv = e.inv ≫ whiskerLeft F α := by
    rw [Iso.comp_inv_eq, Category.assoc, comm, e.inv_hom_id_assoc]
  simp only [rightDerivedFunctorPlusCompIsoOfIso_hom, Category.assoc,
    ← NatTrans.rightDerivedFunctorPlus_comp_assoc, hβ, NatTrans.rightDerivedFunctorPlus_comp,
    rightDerivedFunctorPlusCompTrans_naturality]

end

end CategoryTheory.Functor
