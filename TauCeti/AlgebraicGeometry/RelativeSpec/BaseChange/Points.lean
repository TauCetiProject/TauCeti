/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Points of a base change of a relative spectrum

Let `g : Y ⟶ X` be a morphism of schemes and `A` a quasicoherent algebra on `X`. For a quasicoherent
algebra `B` on `Y` and a morphism `b : g^* A ⟶ B`, this file defines the morphism
`Spec_Y B ⟶ Spec_X A` over `g`, as a morphism of schemes over `X`, and computes the algebra map of
the image of a point of `Spec_Y B`. If `b` is an isomorphism, then `Spec_Y B` is the base change of
`Spec_X A`, so that its points over `T ⟶ Y` are the points of `Spec_X A` over `T ⟶ Y ⟶ X`.

The algebra `B` is allowed to differ from `g^* A` because the algebras of linear schemes and of
cones over `Y` are only isomorphic to the pullbacks of those over `X`.

## Main declarations

* `TauCeti.AlgebraicGeometry.relativeSpecOverMap g b`: the morphism `Spec_Y B ⟶ Spec_X A`.
* `TauCeti.AlgebraicGeometry.isPullback_relativeSpecOverMap`,
  `TauCeti.AlgebraicGeometry.bijective_map_comp_relativeSpecOverMap`: it is a base change if `b` is
  an isomorphism.
* `TauCeti.AlgebraicGeometry.relativeSpecHomIso_hom_app_app_map_comp_relativeSpecOverMap`: the
  algebra map of the image of a point.

## References

* [Stacks Project, Section 01LL](https://stacks.math.columbia.edu/tag/01LL)
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (g : Y ⟶ X)

variable {g} in
/-- The morphism `Spec_Y B ⟶ Spec_X A` over `X` given by a morphism `b : g^* A ⟶ B` of quasicoherent
algebras: the morphism `Spec_Y B ⟶ Spec_Y (g^* A)` followed by the projection. -/
def relativeSpecOverMap {A : QuasicoherentAlgebra X} {B : QuasicoherentAlgebra Y}
    (b : (QuasicoherentAlgebra.pullback g).obj A ⟶ B) :
    (Over.map g).obj ((MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj (op B))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((relativeSpec X).obj (op A)) :=
  Over.homMk (CommMon.relativeSpecMap b.hom ≫ relativeSpecPullbackFst A g) <| by
    -- the structure morphisms of the relative spectra are `relativeSpecToBase` by definition
    change (CommMon.relativeSpecMap b.hom ≫ relativeSpecPullbackFst A g) ≫
      A.obj.relativeSpecToBase = B.obj.relativeSpecToBase ≫ g
    simp

variable {A : QuasicoherentAlgebra X} {B : QuasicoherentAlgebra Y}
  (b : (QuasicoherentAlgebra.pullback g).obj A ⟶ B)

/-- The underlying morphism of schemes of `relativeSpecOverMap`. -/
@[simp]
lemma relativeSpecOverMap_left : (relativeSpecOverMap b).left =
    CommMon.relativeSpecMap b.hom ≫ relativeSpecPullbackFst A g :=
  (rfl)

/-- For `b : g^* A ⟶ B` and a morphism `c : B ⟶ B'` of quasicoherent algebras on `Y`, the morphism
`Spec_Y B' ⟶ Spec_X A` given by `b ≫ c` is `Spec_Y B' ⟶ Spec_Y B` followed by the one given by
`b`. -/
lemma relativeSpecOverMap_comp {B' : QuasicoherentAlgebra Y} (c : B ⟶ B') :
    relativeSpecOverMap (b ≫ c) = (Over.map g).map ((MorphismProperty.Over.forget _ _ Y).map
      ((relativeSpec Y).map c.op)) ≫ relativeSpecOverMap b := by
  ext1
  -- the forgetful functor to `Over Y` keeps the underlying morphism of schemes by definition
  have hc : ((MorphismProperty.Over.forget _ _ Y).map ((relativeSpec Y).map c.op)).left =
      CommMon.relativeSpecMap c.hom := relativeSpec_map_left c.op
  rw [Over.comp_left, Over.map_map_left, relativeSpecOverMap_left, relativeSpecOverMap_left, hc,
    ObjectProperty.FullSubcategory.comp_hom, CommMon.relativeSpecMap_comp]
  exact Category.assoc _ _ _

/-- If `b : g^* A ⟶ B` is an isomorphism, then `Spec_Y B` is the base change of `Spec_X A`. -/
lemma isPullback_relativeSpecOverMap [IsIso b] :
    IsPullback (relativeSpecOverMap b).left B.obj.relativeSpecToBase A.obj.relativeSpecToBase
      g := by
  have : IsIso b.hom := (ObjectProperty.ι _).map_isIso b
  rw [relativeSpecOverMap_left]
  have h := (IsPullback.of_horiz_isIso ⟨(CommMon.relativeSpecMap_relativeSpecToBase b.hom).trans
    (Category.comp_id _).symm⟩).paste_horiz
      (isPullback_relativeSpecPullbackFst A g)
  rwa [Category.id_comp] at h

/-- If `b : g^* A ⟶ B` is an isomorphism, then the points of `Spec_Y B` over `T ⟶ Y` are the points
of `Spec_X A` over `T ⟶ Y ⟶ X`. -/
lemma bijective_map_comp_relativeSpecOverMap [IsIso b] (T : Over Y) :
    Function.Bijective
      fun t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj (op B)) ↦
        (Over.map g).map t ≫ relativeSpecOverMap b :=
  Over.bijective_map_comp_of_isPullback _ (isPullback_relativeSpecOverMap g b) T

/-- The algebra map of the composite of a morphism `s : T ⟶ Spec_Y B` with the two factors of
`relativeSpecOverMap b`, by naturality of the universal property of relative Spec in the algebra and
its compatibility with base change. -/
private lemma relativeSpecHomEquiv_comp_relativeSpecMap_comp_relativeSpecPullbackFst
    {T : Scheme.{u}} {q : T ⟶ Y}
    (s : {s : T ⟶ B.obj.relativeSpec // s ≫ B.obj.relativeSpecToBase = q}) :
    A.obj.relativeSpecHomEquiv (q ≫ g)
        ⟨(s.val ≫ CommMon.relativeSpecMap b.hom) ≫ relativeSpecPullbackFst A g, by
          simp [reassoc_of% s.property]⟩ =
      QuasicoherentAlgebra.pullbackHomEquiv g A q.pushforwardStructureAlgebra
        (b.hom ≫ B.obj.relativeSpecHomEquiv q s) ≫
          (q.pushforwardStructureAlgebraCompIso g).hom := by
  rw [← CommMon.relativeSpecHomEquiv_comp_relativeSpecMap]
  exact relativeSpecHomEquiv_comp_relativeSpecPullbackFst A g
    ⟨s.val ≫ CommMon.relativeSpecMap b.hom, by simp [s.property]⟩

/-- The algebra map `A ⟶ (q ≫ g)_* 𝒪_T` of the image in `Spec_X A` of a point `t` of `Spec_Y B` over
`q : T ⟶ Y` is the transpose of `b` followed by the algebra map `B ⟶ q_* 𝒪_T` of `t`. -/
lemma relativeSpecHomIso_hom_app_app_map_comp_relativeSpecOverMap {T : Over Y}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj (op B))) :
    ((relativeSpecHomIso X).hom.app (op A)).app (op ((Over.map g).obj T))
        ((Over.map g).map t ≫ relativeSpecOverMap b) =
      QuasicoherentAlgebra.pullbackHomEquiv g A T.hom.pushforwardStructureAlgebra
        (b.hom ≫ ((relativeSpecHomIso Y).hom.app (op B)).app (op T) t) ≫
          (T.hom.pushforwardStructureAlgebraCompIso g).hom := by
  have ht : ((Over.map g).map t ≫ relativeSpecOverMap b).left =
      (t.left ≫ CommMon.relativeSpecMap b.hom) ≫ relativeSpecPullbackFst A g := by
    rw [Over.comp_left, Over.map_map_left, relativeSpecOverMap_left]
    exact (Category.assoc _ _ _).symm
  simp only [relativeSpecHomIso_hom_app_app, ht]
  exact relativeSpecHomEquiv_comp_relativeSpecMap_comp_relativeSpecPullbackFst g b
    ⟨t.left, Over.w t⟩

end

end TauCeti.AlgebraicGeometry
