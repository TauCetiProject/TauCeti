/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

/-!
# Unit laws for inverse image on the small étale site

The inverse-image functors `f.smallEtalePullback A` of small étale sheaves come with the
comparisons `smallEtalePullbackId`, `smallEtalePullbackComp` and `smallEtalePullbackCongr`. This
file proves the unit laws relating them: along `𝟙 Y ≫ p = p` and `p ≫ 𝟙 X = p`, the composition
comparison is the unitor whiskered by `smallEtalePullbackId`, as for a pseudofunctor. They follow
from the unit laws `smallEtaleBaseChangeComp_id_comp` and `smallEtaleBaseChangeComp_comp_id` of
small étale base change through `Functor.sheafPullbackComp'`.

As a consequence, the comparison `smallEtalePullbackSquareIso` of the identity square
`𝟙 Y ≫ p = p ≫ 𝟙 X` is the composite of the two unit isomorphisms
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_id`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.sheafPullbackComp'_smallEtaleBaseChangeComp`: along an arbitrary
  factorization `fg = f ≫ g`, the sheaf pullback comparison of `smallEtaleBaseChangeComp` is
  `smallEtalePullbackComp` followed by `smallEtalePullbackCongr`.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackComp_id_left`,
  `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackComp_id_right`: the unit laws, with
  `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackComp_id_left_inv_app` and
  `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackComp_id_right_inv_app` their components at a
  sheaf.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackSquareIso_id`: the square comparison of the
  identity square.
-/

public section

universe u

open CategoryTheory Functor

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} (A : Type*) [Category* A]

/-- Along an arbitrary factorization `fg = f ≫ g`, the sheaf pullback comparison induced by
`smallEtaleBaseChangeComp f g fg hfg` is `smallEtalePullbackComp f g` followed by
`smallEtalePullbackCongr`. -/
theorem sheafPullbackComp'_smallEtaleBaseChangeComp (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (hfg : fg = f ≫ g) [(f.smallEtalePushforward A).IsRightAdjoint]
    [(g.smallEtalePushforward A).IsRightAdjoint] [(fg.smallEtalePushforward A).IsRightAdjoint]
    [((f ≫ g).smallEtalePushforward A).IsRightAdjoint] :
    sheafPullbackComp' (f.smallEtaleBaseChangeComp g fg hfg).symm A
        (smallEtaleTopology Z) (smallEtaleTopology Y) (smallEtaleTopology X) =
      (f.smallEtalePullbackComp g A).symm ≪≫ smallEtalePullbackCongr hfg.symm A := by
  subst hfg
  simp

/-- **Left unit law** for inverse image along `𝟙 Y ≫ p = p`: the composite of `p^*` and
`(𝟙 Y)^*` is identified with `p^*` through `smallEtalePullbackId Y`. -/
theorem smallEtalePullbackComp_id_left (p : Y ⟶ X) [(p.smallEtalePushforward A).IsRightAdjoint]
    [((𝟙 Y ≫ p).smallEtalePushforward A).IsRightAdjoint] :
    (smallEtalePullbackComp (𝟙 Y) p A).symm =
      isoWhiskerLeft (p.smallEtalePullback A) (smallEtalePullbackId Y A) ≪≫ rightUnitor _ ≪≫
        smallEtalePullbackCongr (Category.id_comp p).symm A := by
  have h := sheafPullbackComp'_smallEtaleBaseChangeComp A (𝟙 Y) p p (Category.id_comp p).symm
  have hV (V : X.Etale) :
      (smallEtaleBaseChangeComp (𝟙 Y) p p (Category.id_comp p).symm).symm.inv.app V ≫
        (smallEtaleBaseChangeId Y).hom.app (p.smallEtaleBaseChange.obj V) = 𝟙 _ :=
    smallEtaleBaseChangeComp_id_comp p (Category.id_comp p).symm V
  rw [sheafPullbackComp'_eq_isoWhiskerLeft_sheafPullbackId' _ (smallEtaleBaseChangeId Y) A _ _
    hV] at h
  rw [← Iso.trans_assoc, h, Iso.trans_assoc, smallEtalePullbackCongr_trans]
  simp

/-- **Right unit law** for inverse image along `p ≫ 𝟙 X = p`: the composite of `(𝟙 X)^*` and
`p^*` is identified with `p^*` through `smallEtalePullbackId X`. -/
theorem smallEtalePullbackComp_id_right (p : Y ⟶ X) [(p.smallEtalePushforward A).IsRightAdjoint]
    [((p ≫ 𝟙 X).smallEtalePushforward A).IsRightAdjoint] :
    (p.smallEtalePullbackComp (𝟙 X) A).symm =
      isoWhiskerRight (smallEtalePullbackId X A) (p.smallEtalePullback A) ≪≫ leftUnitor _ ≪≫
        smallEtalePullbackCongr (Category.comp_id p).symm A := by
  have h := sheafPullbackComp'_smallEtaleBaseChangeComp A p (𝟙 X) p (Category.comp_id p).symm
  rw [sheafPullbackComp'_eq_isoWhiskerRight_sheafPullbackId' _ (smallEtaleBaseChangeId X) A _ _
    (fun V ↦ smallEtaleBaseChangeComp_comp_id p (Category.comp_id p).symm V)] at h
  rw [← Iso.trans_assoc, h, Iso.trans_assoc, smallEtalePullbackCongr_trans]
  simp

/-- The left unit law at a sheaf `F` on `X`: along `𝟙 Y ≫ p = p`, the inverse of the composition
comparison, followed by `smallEtalePullbackCongr`, is `smallEtalePullbackId Y` at `p^* F`. -/
@[reassoc]
theorem smallEtalePullbackComp_id_left_inv_app (p : Y ⟶ X)
    [(p.smallEtalePushforward A).IsRightAdjoint]
    [((𝟙 Y ≫ p).smallEtalePushforward A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A) :
    (smallEtalePullbackComp (𝟙 Y) p A).inv.app F ≫
        (smallEtalePullbackCongr (Category.id_comp p) A).hom.app F =
      (smallEtalePullbackId Y A).hom.app ((p.smallEtalePullback A).obj F) := by
  rw [← Iso.symm_hom, smallEtalePullbackComp_id_left]
  simp only [Iso.trans_hom, Category.assoc, ← NatTrans.comp_app]
  simp

/-- The right unit law at a sheaf `F` on `X`: along `p ≫ 𝟙 X = p`, the inverse of the composition
comparison, followed by `smallEtalePullbackCongr`, is `p^*` of `smallEtalePullbackId X` at `F`. -/
@[reassoc]
theorem smallEtalePullbackComp_id_right_inv_app (p : Y ⟶ X)
    [(p.smallEtalePushforward A).IsRightAdjoint]
    [((p ≫ 𝟙 X).smallEtalePushforward A).IsRightAdjoint] (F : Sheaf (smallEtaleTopology X) A) :
    (p.smallEtalePullbackComp (𝟙 X) A).inv.app F ≫
        (smallEtalePullbackCongr (Category.comp_id p) A).hom.app F =
      (p.smallEtalePullback A).map ((smallEtalePullbackId X A).hom.app F) := by
  rw [← Iso.symm_hom, smallEtalePullbackComp_id_right]
  simp only [Iso.trans_hom, Category.assoc, ← NatTrans.comp_app]
  simp

/-- **The identity square.** For the square `𝟙 Y ≫ p = p ≫ 𝟙 X`, the comparison
`smallEtalePullbackSquareIso : p^* ⋙ (𝟙 Y)^* ≅ (𝟙 X)^* ⋙ p^*` is the composite of the unit
isomorphisms `smallEtalePullbackId Y` and `smallEtalePullbackId X` with the unitors. -/
theorem smallEtalePullbackSquareIso_id (p : Y ⟶ X) [(p.smallEtalePushforward A).IsRightAdjoint]
    (w : 𝟙 Y ≫ p = p ≫ 𝟙 X) :
    smallEtalePullbackSquareIso (𝟙 X) p (𝟙 Y) p A w =
      isoWhiskerLeft (p.smallEtalePullback A) (smallEtalePullbackId Y A) ≪≫ rightUnitor _ ≪≫
        (leftUnitor _).symm ≪≫
          isoWhiskerRight (smallEtalePullbackId X A).symm (p.smallEtalePullback A) := by
  have := isRightAdjoint_smallEtalePushforward_comp (𝟙 Y) p A
  have := p.isRightAdjoint_smallEtalePushforward_comp (𝟙 X) A
  have h₂ := congrArg Iso.symm (smallEtalePullbackComp_id_right A p)
  rw [Iso.symm_symm_eq] at h₂
  have hc : (smallEtalePullbackCongr (Category.id_comp p).symm A).hom ≫
      (smallEtalePullbackCongr w A).hom ≫
        (smallEtalePullbackCongr (Category.comp_id p).symm A).inv = 𝟙 _ := by simp
  rw [smallEtalePullbackSquareIso_def, smallEtalePullbackComp_id_left, h₂]
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc, reassoc_of% hc,
    ← isoWhiskerRight_symm]

end AlgebraicGeometry.Scheme.Hom
