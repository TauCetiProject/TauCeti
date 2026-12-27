/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange
public import TauCeti.CategoryTheory.Comma.Over.Cartesian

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
  Over.homMk (CommMon.relativeSpecMap b.hom ≫ relativeSpecPullbackFst A g)
    ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (relativeSpecPullbackFst_relativeSpecToBase A g)).trans
        (CommMon.relativeSpecMap_relativeSpecToBase_assoc _ _)))

variable {A : QuasicoherentAlgebra X} {B : QuasicoherentAlgebra Y}
  (b : (QuasicoherentAlgebra.pullback g).obj A ⟶ B)

/-- The underlying morphism of schemes of `relativeSpecOverMap`. -/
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
  exact (congrArg (· ≫ relativeSpecPullbackFst A g) (CommMon.relativeSpecMap_comp _ _)).trans
    (Category.assoc _ _ _)

/-- If `b : g^* A ⟶ B` is an isomorphism, then `Spec_Y B` is the base change of `Spec_X A`. -/
lemma isPullback_relativeSpecOverMap [IsIso b] :
    IsPullback (relativeSpecOverMap b).left B.obj.relativeSpecToBase A.obj.relativeSpecToBase
      g := by
  have : IsIso (CommMon.relativeSpecMap b.hom) :=
    inferInstanceAs (IsIso (((relativeSpec Y ⋙ MorphismProperty.Over.forget _ _ Y ⋙
      Over.forget Y).map b.op)))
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

/-- The algebra map `A ⟶ (q ≫ g)_* 𝒪_T` of the image in `Spec_X A` of a point `t` of `Spec_Y B` over
`q : T ⟶ Y` is the transpose of `b` followed by the algebra map `B ⟶ q_* 𝒪_T` of `t`. -/
lemma relativeSpecHomIso_hom_app_app_map_comp_relativeSpecOverMap {T : Over Y}
    (t : T ⟶ (MorphismProperty.Over.forget _ _ Y).obj ((relativeSpec Y).obj (op B))) :
    ((relativeSpecHomIso X).hom.app (op A)).app (op ((Over.map g).obj T))
        ((Over.map g).map t ≫ relativeSpecOverMap b) =
      QuasicoherentAlgebra.pullbackHomEquiv g A T.hom.pushforwardStructureAlgebra
        (b.hom ≫ ((relativeSpecHomIso Y).hom.app (op B)).app (op T) t) ≫
          (T.hom.pushforwardStructureAlgebraCompIso g).hom := by
  rw [relativeSpecHomIso_hom_app_app, relativeSpecHomIso_hom_app_app]
  have h := relativeSpecHomEquiv_comp_relativeSpecPullbackFst A g (q := T.hom)
    ⟨t.left ≫ CommMon.relativeSpecMap b.hom, by
      exact (Category.assoc _ _ _).trans ((congrArg (t.left ≫ ·)
        (CommMon.relativeSpecMap_relativeSpecToBase b.hom)).trans (Over.w t))⟩
  have h' := CommMon.relativeSpecHomEquiv_comp_relativeSpecMap b.hom ⟨t.left, Over.w t⟩
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (h.trans ?_)
  · exact (Category.assoc _ _ _).symm
  · exact congrArg (fun k ↦ QuasicoherentAlgebra.pullbackHomEquiv g A _ k ≫ _) h'

end

end TauCeti.AlgebraicGeometry
