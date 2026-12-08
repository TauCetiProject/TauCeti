/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe

/-!
# Composition of relative gerbes

For a fixed Grothendieck topology, it suffices to check the relative-gerbe property on the two
factors to conclude that their composite is a relative gerbe.

## References

* [Stacks Project, Lemma 8.11.6](https://stacks.math.columbia.edu/tag/06NY)
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace CategoryTheory.Pseudofunctor.StrongTrans

universe u v u' v'

variable {C : Type u} [Category.{v} C]
  {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
  (α : F ⟶ G) (β : G ⟶ H) {J : GrothendieckTopology C}

/-- The composite of relative gerbes for the same topology is a relative gerbe. -/
theorem isRelativeGerbe_comp [α.IsRelativeGerbe J] [β.IsRelativeGerbe J] :
    (α ≫ β).IsRelativeGerbe J where
  toIsLocallyEssSurj := isLocallyEssSurj_comp α β
  exists_covering_liftIso {U} x x' b := by
    -- The composite component is the composite of the two component functors.
    change (β.app (.mk (op U))).toFunctor.obj ((α.app (.mk (op U))).toFunctor.obj x) ≅
      (β.app (.mk (op U))).toFunctor.obj ((α.app (.mk (op U))).toFunctor.obj x') at b
    -- Lift along β, then lift along α over the resulting cover.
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
    refine ⟨a', ((α ≫ β).mapPullHom_eq_map_iff a'.hom
      ((H.map (g ≫ f).op.toLoc).toFunctor.map b.hom)).1 ?_⟩
    rw [comp_mapPullHom]
    have hα : α.mapPullHom a'.hom = pullHom (y hf).hom g (g ≫ f) (g ≫ f) rfl rfl := by
      -- Expand the hom of the transported isomorphism to apply the composition rule.
      change α.mapPullHom ((F.compIso f.op g.op (g ≫ f).op op_comp.symm x).hom ≫
        a.hom ≫ (F.compIso f.op g.op (g ≫ f).op op_comp.symm x').inv) = _
      rw [mapPullHom_comp, mapPullHom_comp, ha, pullHom_eq_compIso]
      simp only [compIso_hom, compIso_inv, mapPullHom_mapComp'_hom, mapPullHom_mapComp'_inv,
        Category.assoc]
      -- Undo the transport of the first lift before applying the pullback functor.
      have hcancel : (α.naturalityObjIso f.op.toLoc x).inv ≫ (y' hf).hom ≫
          (α.naturalityObjIso f.op.toLoc x').hom = (y hf).hom := by
        simp [y']
      have hmap := congrArg (G.map g.op.toLoc).toFunctor.map hcancel
      simp only [Functor.map_comp, naturalityObjIso_hom, naturalityObjIso_inv] at hmap
      rw [reassoc_of% hmap]
    rw [hα, mapPullHom_pullHom, hy, pullHom_map]
    rfl

end CategoryTheory.Pseudofunctor.StrongTrans
