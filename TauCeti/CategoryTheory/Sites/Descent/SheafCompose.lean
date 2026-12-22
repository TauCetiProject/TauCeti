/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Whiskering
public import TauCeti.CategoryTheory.Sites.PseudofunctorSheafOver

/-!
# Composing descent data of sheaves on slices with a functor

Let `(C, J)` be a site and `F : A ⥤ B` a functor sending `A`-valued sheaves on every slice site
`J.over X` to sheaves (`GrothendieckTopology.HasSheafCompose`). Composing with `F` commutes on the
nose with the pullback functors of Mathlib's pseudofunctor `J.pseudofunctorOver`, which precompose
with `Over.map`. So composing the sheaves and gluing morphisms of a descent datum of `A`-valued
sheaves with `F` gives a descent datum of `B`-valued sheaves
(`GrothendieckTopology.pseudofunctorOver.sheafComposeDescentData`), and this is compatible with
the descent data of sheaves on `J.over S` up to identity isomorphisms
(`GrothendieckTopology.pseudofunctorOver.toDescentDataCompSheafComposeDescentDataIso`). The
general functor on descent data along a strong transformation,
`Pseudofunctor.StrongTrans.mapDescentData`, conjugates by the naturality isomorphisms of the
transformation; here these are identities, and the direct definition keeps the sheaves and gluing
morphisms of the image definitionally the composites with `F`.

For the forgetful functor of abelian groups, this is how descent data of sheaves of abelian groups
are compared with descent data of sheaves of types, in
`TauCeti.CategoryTheory.Sites.Descent.AbelianSheaf`.

Adapted from the formalizations by roed-math and loefflerd in TauCetiProject/TauCeti
#48796 and #63209.
-/

public section

namespace CategoryTheory.GrothendieckTopology.pseudofunctorOver

open Opposite Pseudofunctor LocallyDiscreteOpToCat

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {A : Type*} [Category* A] {B : Type*} [Category* B] (F : A ⥤ B)
  [∀ X : C, (J.over X).HasSheafCompose F] {ι : Type*} {S : C} {X : ι → C} (f : ∀ i, X i ⟶ S)

/-- The functor on descent data of sheaves on slices induced by a functor `F : A ⥤ B`: it
composes the sheaves and the gluing morphisms of a descent datum with `F`. -/
-- Exposed so that the sheaves of the image are the composite sheaves by definition, which the
-- identity components of `toDescentDataCompSheafComposeDescentDataIso` need.
@[expose, simps]
def sheafComposeDescentData :
    (J.pseudofunctorOver A).DescentData f ⥤ (J.pseudofunctorOver B).DescentData f where
  obj D :=
    { obj i := (sheafCompose (J.over (X i)) F).obj (D.obj i)
      hom Y q _ _ f₁ f₂ hf₁ hf₂ := (sheafCompose (J.over Y) F).map (D.hom q f₁ f₂ hf₁ hf₂)
      pullHom_hom Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ := by
        apply ObjectProperty.hom_ext
        ext W : 2
        refine (pseudofunctorOver_pullHom_hom_app (A := B) _ g gf₁ gf₂ hgf₁ hgf₂ W.unop).trans ?_
        have h := congrArg (fun φ ↦ F.map (φ.hom.app W))
          (D.pullHom_hom g q q' hq f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂)
        dsimp only at h
        rw [pseudofunctorOver_pullHom_hom_app] at h
        refine Eq.trans ?_ h
        -- The goal is `h` up to `F.map_comp`; it is not type correct at implicit transparency,
        -- as its objects are those of the composite sheaves, so `rw` cannot apply `F.map_comp`.
        exact ((F.map_comp _ _).trans (congrArg (_ ≫ ·) (F.map_comp _ _))).symm
      hom_self Y q i g hg := by
        rw [D.hom_self q g hg]
        exact (sheafCompose (J.over Y) F).map_id _
      hom_comp Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ :=
        ((sheafCompose (J.over Y) F).map_comp _ _).symm.trans
          (congrArg _ (D.hom_comp q f₁ f₂ f₃ hf₁ hf₂ hf₃)) }
  map φ :=
    { hom i := (sheafCompose (J.over (X i)) F).map (φ.hom i)
      comm Y q i₁ i₂ f₁ f₂ hf₁ hf₂ :=
        ((sheafCompose (J.over Y) F).map_comp _ _).symm.trans
          ((congrArg _ (φ.comm q f₁ f₂ hf₁ hf₂)).trans
            ((sheafCompose (J.over Y) F).map_comp _ _)) }
  map_id D := DescentData.hom_ext fun i ↦ (sheafCompose (J.over (X i)) F).map_id _
  map_comp φ ψ := DescentData.hom_ext fun i ↦ (sheafCompose (J.over (X i)) F).map_comp _ _

/-- Composing with `F` commutes with the functors from sheaves on `J.over S` to descent data
along `f`. The components are identities, as composing with `F` commutes on the nose with the
pullbacks of sheaves along `Over.map`. -/
def toDescentDataCompSheafComposeDescentDataIso :
    (J.pseudofunctorOver A).toDescentData f ⋙ sheafComposeDescentData F f ≅
      sheafCompose (J.over S) F ⋙ (J.pseudofunctorOver B).toDescentData f :=
  NatIso.ofComponents (fun M ↦ DescentData.isoMk (fun i ↦ Iso.refl _)
    (fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ ↦ by
      -- At implicit transparency the source of `sheafCompose (J.over S) F` does not match
      -- the fibre of `J.pseudofunctorOver A` at `op S`, so even after reducing `Iso.refl_hom`
      -- neither `rw` nor `simp only` matches `Functor.map_id`. Cancel the identities by
      -- transitivity, then compare the two component formulas under `F.map`.
      refine ((congrArg (· ≫ _) (Functor.map_id _ _)).trans (Category.id_comp _)).trans ?_
      refine Eq.trans ?_ ((congrArg (_ ≫ ·) (Functor.map_id _ _)).trans (Category.comp_id _)).symm
      apply ObjectProperty.hom_ext
      ext W : 2
      exact (pseudofunctorOver_toDescentData_obj_hom_hom_app (A := B) f _ q f₁ f₂ hf₁ hf₂
        W.unop).trans (congrArg F.map
          (pseudofunctorOver_toDescentData_obj_hom_hom_app f M q f₁ f₂ hf₁ hf₂ W.unop)).symm))
    (fun φ ↦ DescentData.hom_ext fun i ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

@[simp]
lemma toDescentDataCompSheafComposeDescentDataIso_hom_app_hom
    (M : (J.pseudofunctorOver A).obj (.mk (op S))) (i : ι) :
    ((toDescentDataCompSheafComposeDescentDataIso F f).hom.app M).hom i = 𝟙 _ := (rfl)

@[simp]
lemma toDescentDataCompSheafComposeDescentDataIso_inv_app_hom
    (M : (J.pseudofunctorOver A).obj (.mk (op S))) (i : ι) :
    ((toDescentDataCompSheafComposeDescentDataIso F f).inv.app M).hom i = 𝟙 _ := (rfl)

end CategoryTheory.GrothendieckTopology.pseudofunctorOver
