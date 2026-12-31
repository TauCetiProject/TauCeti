/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic.FiberProduct
public import TauCeti.AlgebraicGeometry.Stack.PointSet.Compact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Stack.PointSet.FiberProduct
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.LeftPasting
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.MapBase
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Quasi-compact morphisms of stacks

A morphism `f : X ⟶ Y` of algebraic stacks is *quasi-compact*, `QuasiCompactStack f`, if the space
of points `|X ×_Y T|` is quasi-compact for every affine scheme `T` over `Y`.

In the Stacks Project, `f` is quasi-compact if `X ×_Y Z` is quasi-compact for every quasi-compact
algebraic stack `Z` over `Y`. For algebraic stacks this is equivalent to the condition on affine
schemes used here: affine schemes are quasi-compact stacks, and conversely the base change
`X ×_Y Z ⟶ Z` is quasi-compact (`QuasiCompactStack.baseChange_snd`), so that its source is
quasi-compact if `Z` is (`QuasiCompactStack.compactSpace_pointSet_source`).

## Main declarations

* `TauCeti.AlgebraicGeometry.QuasiCompactStack`: quasi-compact morphisms of stacks.
* `TauCeti.AlgebraicGeometry.QuasiCompactStack.compactSpace_pointSet`: affine schemes `T` may be
  replaced by quasi-compact ones.
* `TauCeti.AlgebraicGeometry.quasiCompactStack_ofSchemeMap_iff`: agreement with schemes.
* `TauCeti.AlgebraicGeometry.QuasiCompactStack.baseChange`,
  `TauCeti.AlgebraicGeometry.QuasiCompactStack.comp`: base change and composition.
* `TauCeti.AlgebraicGeometry.quasiCompactStack_snd_iff`: locality on the target, for smooth
  surjective morphisms representable by algebraic spaces.
* `TauCeti.AlgebraicGeometry.quasiCompactStack_iff_of_sourceEquiv`,
  `TauCeti.AlgebraicGeometry.quasiCompactStack_comp_iff_of_isEquivalence`: invariance under
  equivalence.

## References

* [Stacks Project, Definition 101.7.2](https://stacks.math.columbia.edu/tag/050U)
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack SchPseudofunctor
open StackInGroupoids (ofScheme ofSchemeMap)

universe u

variable {X Y Z : SchPseudofunctor.{u}} {U V : Scheme.{u}}

/-- A morphism `f : X ⟶ Y` of stacks is *quasi-compact* if the space of points `|X ×_Y T|` is
quasi-compact for every affine scheme `T` and every morphism `T ⟶ Y`. -/
def QuasiCompactStack (f : X ⟶ Y) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ [IsAffine T] (y : (ofScheme T).toSchPseudofunctor ⟶ Y),
    CompactSpace (pointSet (twoFiberProduct.{u + 1, u} f y))

/-- Unfolds `QuasiCompactStack`. -/
theorem quasiCompactStack_iff {f : X ⟶ Y} :
    QuasiCompactStack f ↔ ∀ ⦃T : Scheme.{u}⦄ [IsAffine T]
      (y : (ofScheme T).toSchPseudofunctor ⟶ Y),
        CompactSpace (pointSet (twoFiberProduct.{u + 1, u} f y)) :=
  Iff.rfl

/-- The points of an iterated base change are quasi-compact exactly when those of the base change
along the composite are. -/
theorem compactSpace_pointSet_twoFiberProduct_snd_iff {A : SchPseudofunctor.{u}} (f : X ⟶ Y)
    (r : Z ⟶ Y) (v : A ⟶ Z) :
    CompactSpace (pointSet (twoFiberProduct.{u + 1, u} (twoFiberProduct.snd.{u + 1, u} f r) v)) ↔
      CompactSpace (pointSet (twoFiberProduct.{u + 1, u} f (v ≫ r))) :=
  compactSpace_pointSet_iff_of_isEquivalence
    (twoFiberProduct.pullbackLeftPullbackSnd.{u + 1, u} f r v)

namespace QuasiCompactStack

variable {f : X ⟶ Y}

/-- If `f : X ⟶ Y` is quasi-compact, then `|X ×_Y V|` is quasi-compact for every quasi-compact
scheme `V` over `Y`. -/
theorem compactSpace_pointSet (hf : QuasiCompactStack f) [CompactSpace V]
    (y : (ofScheme V).toSchPseudofunctor ⟶ Y) :
    CompactSpace (pointSet (twoFiberProduct.{u + 1, u} f y)) := by
  -- `V` is the image of an affine scheme `Spec R`.
  obtain ⟨R, p, hp⟩ := compactSpace_iff_exists.1 ‹CompactSpace V›
  have := (compactSpace_pointSet_twoFiberProduct_snd_iff f y (ofSchemeMap p)).2
    (hf (ofSchemeMap p ≫ y))
  exact compactSpace_pointSet_of_surjective (pointSetMap_fst_surjective
    (twoFiberProduct.snd.{u + 1, u} f y) (pointSetMap_ofSchemeMap_surjective_iff.2 hp))

/-- A quasi-compact morphism to a quasi-compact stack with a smooth atlas has quasi-compact
source. -/
theorem compactSpace_pointSet_source (hf : QuasiCompactStack f) [CompactSpace Y.pointSet]
    (hY : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas b) :
    CompactSpace X.pointSet := by
  obtain ⟨V, b, hb, _⟩ := (compactSpace_pointSet_iff_exists_smoothAtlas hY).1 inferInstance
  have := hf.compactSpace_pointSet b
  exact compactSpace_pointSet_of_surjective (hb.isOpenQuotientMap_pointSetMap_fst f).surjective

/-- **Base change**, as the second projection of a 2-fibre product. -/
theorem baseChange_snd (hf : QuasiCompactStack f) (g : Z ⟶ Y) :
    QuasiCompactStack (twoFiberProduct.snd.{u + 1, u} f g) := fun _ _ y ↦
  (compactSpace_pointSet_twoFiberProduct_snd_iff f g y).2 (hf (y ≫ g))

/-- If `p : Z ⟶ X` is surjective on points and `p ≫ f` is quasi-compact, then `f` is
quasi-compact. -/
theorem of_comp_of_surjective {p : Z ⟶ X} (hp : Function.Surjective (pointSetMap p))
    (h : QuasiCompactStack (p ≫ f)) : QuasiCompactStack f := fun _ _ y ↦ by
  have := (compactSpace_pointSet_iff_of_isEquivalence
    (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} f y p)).2 (h y)
  exact compactSpace_pointSet_of_surjective
    (pointSetMap_snd_surjective hp (twoFiberProduct.fst.{u + 1, u} f y))

/-- The composite of quasi-compact morphisms `X ⟶ Y` and `Y ⟶ V` is quasi-compact, if `Y` has a
smooth atlas and `V` is a scheme. It is a case of `QuasiCompactStack.comp`, which is deduced from
it. -/
private theorem comp_ofScheme (hf : QuasiCompactStack f)
    {g : Y ⟶ (ofScheme V).toSchPseudofunctor} (hg : QuasiCompactStack g)
    (hY : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas b) :
    QuasiCompactStack (f ≫ g) := fun T _ z ↦ by
  let r := twoFiberProduct.fst.{u + 1, u} g z
  -- `Y ×_V T` has a smooth atlas `c` by a quasi-compact scheme `W`.
  have := hg z
  obtain ⟨W, c, hc, _⟩ := (compactSpace_pointSet_iff_exists_smoothAtlas
    (exists_smoothAtlas_of_isRepresentableBySpaces ((IsRepresentableBySpaces.ofScheme z).baseChange g)
      hY)).1 this
  -- `X ×_V T = X ×_Y (Y ×_V T)` is covered by `X ×_Y W`.
  have := (compactSpace_pointSet_twoFiberProduct_snd_iff f r c).2
    (hf.compactSpace_pointSet (c ≫ r))
  have : CompactSpace (pointSet (twoFiberProduct.{u + 1, u} f r)) :=
    compactSpace_pointSet_of_surjective
      (hc.isOpenQuotientMap_pointSetMap_fst (twoFiberProduct.snd.{u + 1, u} f r)).surjective
  exact (compactSpace_pointSet_iff_of_isEquivalence
    (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g z f)).1 this

end QuasiCompactStack

/-- Quasi-compactness is invariant under equivalences of the source over the target. -/
theorem quasiCompactStack_iff_of_sourceEquiv {X' : SchPseudofunctor.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y}
    (κ : X' ⟶ X) (e : f' ≅ κ ≫ f) [∀ S, (κ.app S).toFunctor.IsEquivalence] :
    QuasiCompactStack f' ↔ QuasiCompactStack f :=
  have key {T : Scheme.{u}} (y : (ofScheme T).toSchPseudofunctor ⟶ Y) :=
    (compactSpace_pointSet_iff_of_isEquivalence
      (twoFiberProduct.swap.{u + 1, u} f' y)).trans <|
      (compactSpace_pointSet_iff_of_isEquivalence (twoFiberProduct.mapRight.{u + 1, u} y κ e)).trans
        (compactSpace_pointSet_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} y f))
  ⟨fun h _ _ y ↦ (key y).1 (h y), fun h _ _ y ↦ (key y).2 (h y)⟩

/-- Quasi-compactness is invariant under isomorphism of morphisms. -/
theorem quasiCompactStack_iff_of_iso {f f' : X ⟶ Y} (e : f ≅ f') :
    QuasiCompactStack f ↔ QuasiCompactStack f' :=
  quasiCompactStack_iff_of_sourceEquiv (𝟙 X) (e ≪≫ (λ_ f').symm)

/-- Quasi-compactness is invariant under equivalences of the target. -/
theorem quasiCompactStack_comp_iff_of_isEquivalence {f : X ⟶ Y} (ψ : Y ⟶ Z)
    [∀ S, (ψ.app S).toFunctor.IsEquivalence] :
    QuasiCompactStack (f ≫ ψ) ↔ QuasiCompactStack f := by
  -- `X ×_A T` is equivalent to `X ×_B T`.
  have key {A B : SchPseudofunctor.{u}} {h : X ⟶ A} (χ : A ⟶ B)
      [∀ S, (χ.app S).toFunctor.IsEquivalence] (H : QuasiCompactStack (h ≫ χ)) :
      QuasiCompactStack h := fun _ _ y ↦
    (compactSpace_pointSet_iff_of_isEquivalence (twoFiberProduct.mapBase.{u + 1, u} h y χ)).2
      (H (y ≫ χ))
  let E := ψ.equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  -- By definition, `E.hom` is `ψ`.
  exact ⟨key ψ, fun h ↦ key E.inv ((quasiCompactStack_iff_of_iso (E.compCompInvIso f)).2 h)⟩

/-- A morphism whose components are equivalences, for instance an identity, is quasi-compact. -/
theorem QuasiCompactStack.of_isEquivalence (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] : QuasiCompactStack f := fun _ _ y ↦
  (compactSpace_pointSet_iff_of_isEquivalence (twoFiberProduct.snd.{u + 1, u} f y)).2
    (compactSpace_pointSet_ofScheme_iff.2 inferInstance)

/-- **Base change**, as the first projection of a 2-fibre product. -/
theorem QuasiCompactStack.baseChange {f : X ⟶ Y} (hf : QuasiCompactStack f) (g : Z ⟶ Y) :
    QuasiCompactStack (twoFiberProduct.fst.{u + 1, u} g f) :=
  (quasiCompactStack_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} g f)
    (twoFiberProduct.swapCompSnd.{u + 1, u} g f).symm).2 (hf.baseChange_snd g)

/-- **Locality on the target.** Let `b : Y' ⟶ Y` be representable by algebraic spaces, smooth and
surjective, for instance a smooth atlas. Then `f` is quasi-compact exactly when its base change
`X ×_Y Y' ⟶ Y'` is. -/
theorem quasiCompactStack_snd_iff {Y' : SchPseudofunctor.{u}} {b : Y' ⟶ Y}
    (hb : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) b) (f : X ⟶ Y) :
    QuasiCompactStack (twoFiberProduct.snd.{u + 1, u} f b) ↔ QuasiCompactStack f := by
  refine ⟨fun h T _ y ↦ ?_, fun h ↦ h.baseChange_snd b⟩
  -- An atlas `d` of `T ×_Y Y'` is one of `T`, and restricts to an atlas `w` of `T` by a
  -- quasi-compact scheme `W`.
  let p := twoFiberProduct.fst.{u + 1, u} y b
  let q := twoFiberProduct.snd.{u + 1, u} y b
  obtain ⟨_, d, hd⟩ := exists_smoothAtlas_of_isRepresentableBySpaces
    (hb.baseChange y).isRepresentableBySpaces ⟨T, _, StackInGroupoids.smoothAtlas_id T⟩
  have : CompactSpace (ofScheme T).toSchPseudofunctor.pointSet :=
    compactSpace_pointSet_ofScheme_iff.2 inferInstance
  obtain ⟨W, hw, _⟩ := (hd.comp (hb.baseChange y)).exists_compactSpace
  let i := ofSchemeMap W.ι
  -- `|X ×_Y W|` is quasi-compact, as `W` lies over `Y'`.
  have := (compactSpace_pointSet_twoFiberProduct_snd_iff f b (i ≫ d ≫ q)).1
    (h.compactSpace_pointSet (i ≫ d ≫ q))
  let e : (i ≫ d ≫ p) ≫ y ≅ 𝟙 _ ≫ (i ≫ d ≫ q) ≫ b :=
    α_ _ _ _ ≪≫ whiskerLeftIso i (α_ _ _ _ ≪≫
      whiskerLeftIso d (twoFiberProduct.iso.{u + 1, u} y b) ≪≫ (α_ _ _ _).symm) ≪≫
        (α_ _ _ _).symm ≪≫ (λ_ _).symm
  have := (compactSpace_pointSet_iff_of_isEquivalence
    (twoFiberProduct.mapRight.{u + 1, u} f (𝟙 _) e)).2 this
  have := (compactSpace_pointSet_twoFiberProduct_snd_iff f y (i ≫ d ≫ p)).2 this
  -- `X ×_Y W ⟶ X ×_Y T` is surjective on points, as `W ⟶ T` is.
  exact compactSpace_pointSet_of_surjective
    (hw.isOpenQuotientMap_pointSetMap_fst (twoFiberProduct.snd.{u + 1, u} f y)).surjective

/-- **Composition.** Let `f : X ⟶ Y` and `g : Y ⟶ Z` be quasi-compact, where `Y` and `Z` have smooth
atlases, for instance algebraic stacks. Then `f ≫ g` is quasi-compact. -/
theorem QuasiCompactStack.comp {f : X ⟶ Y} (hf : QuasiCompactStack f) {g : Y ⟶ Z}
    (hg : QuasiCompactStack g)
    (hY : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas b)
    (hZ : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Z), SmoothAtlas b) :
    QuasiCompactStack (f ≫ g) := by
  obtain ⟨V, b, hb⟩ := hZ
  have hb := smoothAtlas_iff_representableProperty.1 hb
  -- The base change of `f ≫ g` to `V` is `X ×_Y (Y ×_Z V) ⟶ Y ×_Z V ⟶ V`.
  have h := (hf.baseChange_snd (twoFiberProduct.fst.{u + 1, u} g b)).comp_ofScheme
    (hg.baseChange_snd b)
    (exists_smoothAtlas_of_isRepresentableBySpaces (hb.baseChange g).isRepresentableBySpaces hY)
  exact (quasiCompactStack_snd_iff hb _).1 ((quasiCompactStack_iff_of_sourceEquiv
    (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g b f)
    (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} g b f).symm).1 h)

/-- **Agreement with schemes.** The morphism of stacks induced by a morphism of schemes `g` is
quasi-compact exactly when `g` is. -/
@[simp]
theorem quasiCompactStack_ofSchemeMap_iff {g : U ⟶ V} :
    QuasiCompactStack (ofSchemeMap g) ↔ QuasiCompact g := by
  -- The 2-fibre product with a scheme `T` over `V` is the stack of the scheme `U ×_V T`.
  have key {T : Scheme.{u}} (t : T ⟶ V) :
      CompactSpace (pointSet (twoFiberProduct.{u + 1, u} (ofSchemeMap g) (ofSchemeMap t))) ↔
        CompactSpace ↥(pullback g t) := by
    obtain ⟨φ, _, -⟩ :=
      StackInGroupoids.exists_isEquivalence_twoFiberProduct_ofSchemeMap
        (.of_hasPullback g t)
    exact (compactSpace_pointSet_iff_of_isEquivalence φ).symm.trans
      compactSpace_pointSet_ofScheme_iff
  refine ⟨fun h ↦ quasiCompact_iff_forall_isAffineOpen.2 fun W hW ↦ ?_, fun _ T _ y ↦ ?_⟩
  · have : IsAffine W := hW
    have := (key W.ι).1 (h (ofSchemeMap W.ι))
    have hr : Set.range (pullback.fst g W.ι) = (g ⁻¹ᵁ W : Set U) := by
      rw [Scheme.Hom.coe_preimage, Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    exact hr ▸ isCompact_range (pullback.fst g W.ι).continuous
  · obtain ⟨t, rfl⟩ := StackInGroupoids.exists_ofSheafMap_yoneda_map_eq y
    exact (key t).2 inferInstance

end TauCeti.AlgebraicGeometry
