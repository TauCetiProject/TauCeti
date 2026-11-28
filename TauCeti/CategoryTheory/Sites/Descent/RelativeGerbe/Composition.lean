/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Composition of relative gerbes

Strong transformations that are relative gerbes for a Grothendieck topology are closed under
composition. The two local lifting conditions are each proved by binding two covering sieves.
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.Pseudofunctor.StrongTrans

universe u v u' v'

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (α : F ⟶ G) (β : G ⟶ H) {J : GrothendieckTopology C}

/-- Express the pullback morphism equation in terms of the component functor. -/
private theorem mapPullHom_eq_map_iff {U V : C} (f : V ⟶ U)
    {x x' : F.obj (.mk (op U))}
    (a : (F.map f.op.toLoc).toFunctor.obj x ⟶ (F.map f.op.toLoc).toFunctor.obj x')
    (b : (α.app (.mk (op U))).toFunctor.obj x ⟶ (α.app (.mk (op U))).toFunctor.obj x') :
    α.mapPullHom a = (G.map f.op.toLoc).toFunctor.map b ↔
      (α.app (.mk (op V))).toFunctor.map a =
        (α.naturality f.op.toLoc).hom.toNatTrans.app x ≫
          (G.map f.op.toLoc).toFunctor.map b ≫
            (α.naturality f.op.toLoc).inv.toNatTrans.app x' := by
  constructor
  · intro h
    rw [← h, mapPullHom_def]
    simp
  · intro h
    rw [mapPullHom_def, h]
    simp

/-- Local lifting of isomorphisms expressed using `mapPullHom`. -/
private theorem exists_covering_liftIso_mapPullHom [α.IsRelativeGerbe J] {U : C}
    {x x' : F.obj (.mk (op U))}
    (b : (α.app (.mk (op U))).toFunctor.obj x ≅ (α.app (.mk (op U))).toFunctor.obj x') :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f →
      ∃ a : (F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj x',
        α.mapPullHom a.hom = (G.map f.op.toLoc).toFunctor.map b.hom := by
  obtain ⟨R, hR, h⟩ := IsRelativeGerbe.exists_covering_liftIso (η := α) (J := J) b
  refine ⟨R, hR, fun V f hf ↦ ?_⟩
  obtain ⟨a, ha⟩ := h f hf
  exact ⟨a, (mapPullHom_eq_map_iff α f a.hom b.hom).2 ha⟩

/-- A composite of relative gerbes is a relative gerbe. Each local lift comes from first lifting
along `β` and then lifting along `α` over the resulting cover. -/
theorem isRelativeGerbe_comp [α.IsRelativeGerbe J] [β.IsRelativeGerbe J] :
    (α ≫ β).IsRelativeGerbe J where
  toIsLocallyEssSurj := isLocallyEssSurj_comp α β
  exists_covering_liftIso {U} x x' b := by
    -- The composite component is the composite of the two component functors.
    change (β.app (.mk (op U))).toFunctor.obj ((α.app (.mk (op U))).toFunctor.obj x) ≅
      (β.app (.mk (op U))).toFunctor.obj ((α.app (.mk (op U))).toFunctor.obj x') at b
    obtain ⟨R, hR, h⟩ := exists_covering_liftIso_mapPullHom β (J := J) b
    choose y hy using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦ h f hf
    let y' ⦃V : C⦄ ⦃f : V ⟶ U⦄ (hf : R f) :=
      α.naturalityObjIso f.op.toLoc x ≪≫ y hf ≪≫ (α.naturalityObjIso f.op.toLoc x').symm
    choose S hS hLift using fun ⦃V⦄ ⦃f : V ⟶ U⦄ (hf : R f) ↦
      exists_covering_liftIso_mapPullHom α (J := J) (y' hf)
    refine ⟨Sieve.bind R S, J.bind_covering hR hS, ?_⟩
    rintro W _ ⟨V, g, f, hf, hg, rfl⟩
    obtain ⟨a, ha⟩ := hLift hf g hg
    let a' := F.compIso f.op g.op (g ≫ f).op op_comp.symm x ≪≫
      a ≪≫ (F.compIso f.op g.op (g ≫ f).op op_comp.symm x').symm
    refine ⟨a', (mapPullHom_eq_map_iff (α ≫ β) (g ≫ f) a'.hom b.hom).1 ?_⟩
    rw [comp_mapPullHom]
    have hα : α.mapPullHom a'.hom = pullHom (y hf).hom g (g ≫ f) (g ≫ f) rfl rfl := by
      -- Expand the hom of the transported isomorphism to apply the composition rule.
      change α.mapPullHom ((F.compIso f.op g.op (g ≫ f).op op_comp.symm x).hom ≫
        a.hom ≫ (F.compIso f.op g.op (g ≫ f).op op_comp.symm x').inv) = _
      rw [mapPullHom_comp, mapPullHom_comp, ha, pullHom_eq_compIso]
      simp only [compIso_hom, compIso_inv, mapPullHom_mapComp'_hom, mapPullHom_mapComp'_inv,
        y', Iso.trans_hom, Iso.symm_hom, naturalityObjIso_hom, naturalityObjIso_inv,
        Functor.map_comp, Category.assoc]
      -- Cancel the naturality isomorphisms used to transport the first lift.
      rw [← Functor.map_comp_assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [Functor.map_id, Category.id_comp]
      rw [← Functor.map_comp_assoc _ ((α.naturality f.op.toLoc).inv.toNatTrans.app x'),
        Cat.Hom.inv_hom_id_toNatTrans_app]
      erw [Functor.map_id, Category.id_comp]
    rw [hα, mapPullHom_pullHom, hy, pullHom_map]
    rfl

end CategoryTheory.Pseudofunctor.StrongTrans
