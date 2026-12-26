/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
import TauCeti.AlgebraicGeometry.Sites.Etale.Over.Equivalence
import TauCeti.CategoryTheory.Sites.Equivalence

/-!
# Topological invariance for sheaves on the small étale site

Let `f : X ⟶ Y` be a surjective morphism of schemes such that base change along `f` is an
equivalence from étale `Y`-schemes to étale `X`-schemes. Examples are the thickenings
(`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtaleBaseChange_of_isThickening`) and the
universal homeomorphisms in characteristic `p`
(`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtaleBaseChange_of_natCast_eq_zero`). Then direct
image `f_*` and inverse image `f^*` are equivalences between the categories of étale sheaves on `X`
and on `Y` with values in any category `A`
(`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtalePushforward` and
`AlgebraicGeometry.Scheme.Hom.isEquivalence_smallEtalePullback`).

Moreover a sheaf `F` on `Y` is locally constant with values in a property `P` of objects of `A` if
and only if `f^* F` is (`CategoryTheory.Sheaf.isLocallyConstantIn_smallEtalePullback_iff`). In
particular a sheaf of `Λ`-modules `F` is finite lisse if and only if `f^* F` is
(`CategoryTheory.Sheaf.isFiniteLisse_smallEtalePullback_iff`).

## References

* The Stacks Project, [Tag 04DZ](https://stacks.math.columbia.edu/tag/04DZ), topological
  invariance of the small étale site.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry Scheme

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f] [f.smallEtaleBaseChange.IsEquivalence]
  (A : Type*) [Category* A]

/-- If base change along the surjective morphism `f` is an equivalence of étale schemes, then direct
image along `f` is an equivalence of categories of étale sheaves. -/
instance isEquivalence_smallEtalePushforward : (f.smallEtalePushforward A).IsEquivalence :=
  let e := f.smallEtaleBaseChange.asEquivalence.symm
  -- `e.inverse` is `f.smallEtaleBaseChange` by definition.
  have : e.inverse.IsDenseSubsite (smallEtaleTopology Y) (smallEtaleTopology X) :=
    f.isDenseSubsite_smallEtaleBaseChange
  e.isEquivalence_sheafPushforwardContinuous_inverse (smallEtaleTopology X) (smallEtaleTopology Y) A

/-- If base change along the surjective morphism `f` is an equivalence of étale schemes, then
inverse image along `f` is an equivalence of categories of étale sheaves. -/
instance isEquivalence_smallEtalePullback : (f.smallEtalePullback A).IsEquivalence :=
  (f.smallEtaleAdjunction A).isEquivalence_left_of_isEquivalence_right

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Sheaf

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f] [f.smallEtaleBaseChange.IsEquivalence]

section LocallyConstant

variable {A : Type*} [Category* A] [∀ X : Scheme.{u}, HasWeakSheafify (smallEtaleTopology X) A]

/-- **Topological invariance of local constancy.** Let `f : X ⟶ Y` be a surjective morphism along
which base change is an equivalence of étale schemes. Then an étale sheaf `F` on `Y` is locally
constant with values in `P` if and only if its inverse image on `X` is. -/
theorem isLocallyConstantIn_smallEtalePullback_iff (P : ObjectProperty A)
    (F : Sheaf (smallEtaleTopology Y) A) :
    ((f.smallEtalePullback A).obj F).IsLocallyConstantIn (smallEtaleTopology X) P ↔
      F.IsLocallyConstantIn (smallEtaleTopology Y) P := by
  -- the last argument is passed by hand: instance search does not use the hypothesis `Etale v`
  refine ⟨fun hF ↦ ?_, fun hF ↦ @IsLocallyConstantIn.smallEtalePullback _ _ _ _ _ _ _ hF f _
    fun _ _ ↦ inferInstance⟩
  obtain ⟨ι, U, u, hu, hcov, h⟩ := (isLocallyConstantIn_smallEtaleTopology_iff _ P).1 hF
  -- the étale cover `U i ⟶ X` trivializing `f^* F` is the base change of an étale cover of `Y`
  choose T t g ht hT using fun i ↦ (f.mem_essImage_smallEtaleBaseChange_iff
    (Etale.mk (u i))).1 (Functor.EssSurj.mem_essImage _ _)
  refine .of_etaleCover_constantSheaf t (Set.eq_univ_of_forall fun y ↦ ?_) fun i ↦ ?_
  · obtain ⟨x, rfl⟩ := f.surjective y
    obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.1 (hcov ▸ Set.mem_univ x)
    exact Set.mem_iUnion.2 ⟨i, g i z, congr($((hT i).w) z)⟩
  obtain ⟨M, hM, ⟨e⟩⟩ := h i
  let φ : pullback (t i) f ≅ U i := (hT i).isoPullback.symm
  have hφ : φ.hom ≫ u i = pullback.snd (t i) f := (hT i).isoPullback_inv_snd
  have := φ.hom.isRightAdjoint_smallEtalePushforward_comp (u i) A
  -- `f^* F` is constant on `T i ×_Y X`, and inverse image from `T i` is fully faithful
  refine ⟨M, hM, ⟨((pullback.fst (t i) f).smallEtalePullback A).preimageIso ?_⟩⟩
  exact (Hom.smallEtalePullbackSquareIso f (t i) (pullback.fst (t i) f) (pullback.snd (t i) f) A
      pullback.condition).app F ≪≫
    (Hom.smallEtalePullbackCongr hφ.symm A).app _ ≪≫
    (φ.hom.smallEtalePullbackComp (u i) A).app _ ≪≫ (φ.hom.smallEtalePullback A).mapIso e ≪≫
    φ.hom.smallEtalePullbackConstantSheafIso A M ≪≫
    ((pullback.fst (t i) f).smallEtalePullbackConstantSheafIso A M).symm

end LocallyConstant

/-- **Topological invariance of lissity.** Let `f : X ⟶ Y` be a surjective morphism along which base
change is an equivalence of étale schemes, for instance a thickening. Then an étale sheaf of
`Λ`-modules on `Y` is finite lisse if and only if its inverse image on `X` is. -/
theorem isFiniteLisse_smallEtalePullback_iff {Λ : Type u} [Ring Λ]
    (F : Sheaf (smallEtaleTopology Y) (ModuleCat.{u} Λ)) :
    ((f.smallEtalePullback (ModuleCat.{u} Λ)).obj F).IsFiniteLisse ↔ F.IsFiniteLisse :=
  isLocallyConstantIn_smallEtalePullback_iff f _ F

end CategoryTheory.Sheaf
