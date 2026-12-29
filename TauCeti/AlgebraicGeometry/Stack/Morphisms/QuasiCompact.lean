/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Morphisms.SmoothLocal.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

/-!
# Quasi-compact morphisms of stacks and morphisms of finite type

A morphism `f : X ⟶ Y` of algebraic stacks is *quasi-compact*, `QuasiCompactStack f`, if the space
of points `|X ×_Y T|` is quasi-compact for every affine scheme `T` over `Y`. It is *of finite type*,
`FiniteTypeStack f`, if it is quasi-compact and locally of finite type, the second condition being
tested on smooth atlases (`SmoothLocal`).

The points of a stack with a smooth atlas form a quasi-compact space exactly when there is a smooth
atlas by a quasi-compact scheme (`compactSpace_pointSet_iff_exists_smoothAtlas`).

## Main declarations

* `TauCeti.AlgebraicGeometry.QuasiCompactStack`, `TauCeti.AlgebraicGeometry.FiniteTypeStack`.
* `TauCeti.AlgebraicGeometry.compactSpace_pointSet_iff_exists_smoothAtlas`: quasi-compactness of a
  stack through its atlases.
* `TauCeti.AlgebraicGeometry.QuasiCompactStack.compactSpace_pointSet`: affine schemes `T` may be
  replaced by quasi-compact ones.
* `TauCeti.AlgebraicGeometry.quasiCompactStack_ofSchemeMap_iff`,
  `TauCeti.AlgebraicGeometry.finiteTypeStack_ofSchemeMap_iff`: agreement with schemes.
* `TauCeti.AlgebraicGeometry.QuasiCompactStack.baseChange`,
  `TauCeti.AlgebraicGeometry.QuasiCompactStack.comp`,
  `TauCeti.AlgebraicGeometry.FiniteTypeStack.baseChange`,
  `TauCeti.AlgebraicGeometry.FiniteTypeStack.comp`: base change and composition.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack SchPseudofunctor
open StackInGroupoids (ofScheme ofSchemeMap)

universe u

variable {X Y Z : SchPseudofunctor.{u}} {U V : Scheme.{u}}

/-! ### Quasi-compact stacks -/

section Points

/-- Equivalent stacks have quasi-compact spaces of points simultaneously. -/
theorem compactSpace_pointSet_iff_of_isEquivalence (κ : X ⟶ Y)
    [∀ S, (κ.app S).toFunctor.IsEquivalence] :
    CompactSpace X.pointSet ↔ CompactSpace Y.pointSet :=
  ⟨fun _ ↦ (pointSetHomeomorphOfIsEquivalence κ).compactSpace,
    fun _ ↦ (pointSetHomeomorphOfIsEquivalence κ).symm.compactSpace⟩

/-- The target of a morphism of stacks which is surjective on points has a quasi-compact space of
points if the source does. -/
theorem compactSpace_pointSet_of_surjective [CompactSpace X.pointSet] {f : X ⟶ Y}
    (hf : Function.Surjective (pointSetMap f)) : CompactSpace Y.pointSet :=
  Function.Surjective.compactSpace (continuous_pointSetMap f) hf

/-- The stack of a scheme has a quasi-compact space of points exactly when the scheme is
quasi-compact. -/
@[simp]
theorem compactSpace_pointSet_ofScheme_iff :
    CompactSpace (ofScheme U).toSchPseudofunctor.pointSet ↔ CompactSpace U :=
  ⟨fun _ ↦ (schemeHomeomorphPointSet U).symm.compactSpace,
    fun _ ↦ (schemeHomeomorphPointSet U).compactSpace⟩

/-- A morphism of schemes is surjective exactly when the morphism of stacks is surjective on
points. -/
theorem pointSetMap_ofSchemeMap_surjective_iff {g : U ⟶ V} :
    Function.Surjective (pointSetMap (ofSchemeMap g)) ↔ Function.Surjective g :=
  (((StackInGroupoids.smoothAtlas_id U).surjective_iff_pointSetMap_surjective
    (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (λ_ (ofSchemeMap g)))).symm.trans
      (surjective_iff g))

/-- **Quasi-compact atlases.** If `X` has a smooth atlas and `|X|` is quasi-compact, then `X` has a
smooth atlas by a quasi-compact scheme: finitely many quasi-compact opens of a given atlas cover
`|X|`, as the atlas is open on points. -/
theorem SmoothAtlas.exists_compactSpace [CompactSpace X.pointSet]
    {a : (ofScheme U).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) :
    ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ X),
      SmoothAtlas b ∧ CompactSpace V := by
  obtain ⟨V, hV, hVa⟩ :=
    ha.isOpenQuotientMap.isOpenMap.exists_opens_image_eq_of_prespectralSpace
      (continuous_pointSetOfHom a) (U := Set.univ) ha.pointSetOfHom_surjective.range_eq.ge
      isOpen_univ isCompact_univ
  let W : U.Opens := V
  -- The restriction of the atlas to `W` is smooth, and surjective on points by the choice of `W`.
  have hι : RepresentableProperty Spaces.SmoothSpace (ofSchemeMap W.ι) :=
    (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace
      (.yoneda_obj _) (.yoneda_obj _) _).2 (Spaces.SmoothSpace.yoneda_map_iff.2 inferInstance)
  have hsm : RepresentableProperty Spaces.SmoothSpace (ofSchemeMap W.ι ≫ a) :=
    hι.comp (Spaces.smoothSpace_def ▸ ha.smooth)
  have hsurj : Function.Surjective (pointSetOfHom (ofSchemeMap W.ι ≫ a)) := fun p ↦ by
    obtain ⟨x, hx, rfl⟩ : p ∈ pointSetOfHom a '' V.carrier := hVa.symm ▸ Set.mem_univ p
    exact ⟨⟨x, hx⟩, pointSetOfHom_ofSheafMap_yoneda_map_comp W.ι a ⟨x, hx⟩⟩
  exact ⟨W, ofSchemeMap W.ι ≫ a, ⟨Spaces.smoothSpace_def ▸ hsm,
    (pointSetMap_surjective_iff hsm.isRepresentableBySpaces).1
      (pointSetOfHom_surjective_iff.1 hsurj)⟩, isCompact_iff_compactSpace.1 hV⟩

/-- For a stack with a smooth atlas, the space of points `|X|` is quasi-compact exactly when there
is a smooth atlas by a quasi-compact scheme. -/
theorem compactSpace_pointSet_iff_exists_smoothAtlas
    (hX : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X), SmoothAtlas a) :
    CompactSpace X.pointSet ↔ ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ X),
      SmoothAtlas b ∧ CompactSpace V := by
  refine ⟨fun _ ↦ ?_, fun ⟨V, b, hb, _⟩ ↦
    Function.Surjective.compactSpace (continuous_pointSetOfHom b) hb.pointSetOfHom_surjective⟩
  obtain ⟨U, a, ha⟩ := hX
  exact ha.exists_compactSpace

end Points

/-! ### Quasi-compact morphisms -/

/-- A morphism `f : X ⟶ Y` of stacks is *quasi-compact* if the space of points `|X ×_Y T|` is
quasi-compact for every affine scheme `T` and every morphism `T ⟶ Y`. -/
def QuasiCompactStack (f : X ⟶ Y) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ [IsAffine T] (y : (ofScheme T).toSchPseudofunctor ⟶ Y),
    CompactSpace (twoFiberProduct.{u + 1, u} f y).pointSet

/-- Unfolds `QuasiCompactStack`. -/
theorem quasiCompactStack_iff {f : X ⟶ Y} :
    QuasiCompactStack f ↔ ∀ ⦃T : Scheme.{u}⦄ [IsAffine T]
      (y : (ofScheme T).toSchPseudofunctor ⟶ Y),
        CompactSpace (twoFiberProduct.{u + 1, u} f y).pointSet :=
  Iff.rfl

/-- The points of an iterated base change are quasi-compact exactly when those of the base change
along the composite are. -/
theorem compactSpace_pointSet_twoFiberProduct_snd_iff (f : X ⟶ Y) (r : Z ⟶ Y)
    (v : (ofScheme V).toSchPseudofunctor ⟶ Z) :
    CompactSpace (twoFiberProduct.{u + 1, u} (twoFiberProduct.snd.{u + 1, u} f r) v).pointSet ↔
      CompactSpace (twoFiberProduct.{u + 1, u} f (v ≫ r)).pointSet :=
  compactSpace_pointSet_iff_of_isEquivalence
    (twoFiberProduct.pullbackLeftPullbackSnd.{u + 1, u} f r v)

namespace QuasiCompactStack

variable {f : X ⟶ Y}

/-- If `f : X ⟶ Y` is quasi-compact, then `|X ×_Y V|` is quasi-compact for every quasi-compact
scheme `V` over `Y`. -/
theorem compactSpace_pointSet (hf : QuasiCompactStack f) [CompactSpace V]
    (y : (ofScheme V).toSchPseudofunctor ⟶ Y) :
    CompactSpace (twoFiberProduct.{u + 1, u} f y).pointSet := by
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
  exact compactSpace_pointSet_of_surjective (pointSetMap_fst_surjective f
    (pointSetOfHom_surjective_iff.1 hb.pointSetOfHom_surjective))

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

/-- **Composition.** Let `f : X ⟶ Y` and `g : Y ⟶ Z` be quasi-compact, where `Y` has a smooth atlas
and the diagonal of `Z` is representable by algebraic spaces, for instance `Y` and `Z` algebraic
stacks. Then `f ≫ g` is quasi-compact. -/
theorem comp {Z : StackInGroupoids.{u}} (hf : QuasiCompactStack f) {g : Y ⟶ Z.toSchPseudofunctor}
    (hg : QuasiCompactStack g)
    (hY : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas b)
    (hZ : IsRepresentableBySpaces (StackInGroupoids.diagonal Z)) :
    QuasiCompactStack (f ≫ g) := fun T _ z ↦ by
  let r := twoFiberProduct.fst.{u + 1, u} g z
  -- `Y ×_Z T` has a smooth atlas `c` by a quasi-compact scheme `W`.
  have := hg z
  obtain ⟨W, c, hc, _⟩ := (compactSpace_pointSet_iff_exists_smoothAtlas
    (exists_smoothAtlas_of_isRepresentableBySpaces ((hZ.of_diagonal z).baseChange g) hY)).1 this
  -- `X ×_Z T = X ×_Y (Y ×_Z T)` is covered by `X ×_Y W`.
  have := (compactSpace_pointSet_twoFiberProduct_snd_iff f r c).2
    (hf.compactSpace_pointSet (c ≫ r))
  have : CompactSpace (twoFiberProduct.{u + 1, u} f r).pointSet :=
    compactSpace_pointSet_of_surjective
      (pointSetMap_fst_surjective (twoFiberProduct.snd.{u + 1, u} f r)
        (pointSetOfHom_surjective_iff.1 hc.pointSetOfHom_surjective))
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

/-- **Base change**, as the first projection of a 2-fibre product. -/
theorem QuasiCompactStack.baseChange {f : X ⟶ Y} (hf : QuasiCompactStack f) (g : Z ⟶ Y) :
    QuasiCompactStack (twoFiberProduct.fst.{u + 1, u} g f) :=
  (quasiCompactStack_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} g f)
    (twoFiberProduct.swapCompSnd.{u + 1, u} g f).symm).2 (hf.baseChange_snd g)

/-- **Agreement with schemes.** The morphism of stacks induced by a morphism of schemes `g` is
quasi-compact exactly when `g` is. -/
@[simp]
theorem quasiCompactStack_ofSchemeMap_iff {g : U ⟶ V} :
    QuasiCompactStack (ofSchemeMap g) ↔ QuasiCompact g := by
  -- The 2-fibre product with a scheme `T` over `V` is the stack of the scheme `U ×_V T`.
  have key {T : Scheme.{u}} (t : T ⟶ V) :
      CompactSpace (twoFiberProduct.{u + 1, u} (ofSchemeMap g) (ofSchemeMap t)).pointSet ↔
        CompactSpace ↥(pullback g t) := by
    obtain ⟨φ, _, -⟩ := StackInGroupoids.exists_isEquivalence_comp_snd_eq (.of_hasPullback g t)
    exact (compactSpace_pointSet_iff_of_isEquivalence φ).symm.trans
      compactSpace_pointSet_ofScheme_iff
  refine ⟨fun h ↦ quasiCompact_iff_forall_isAffineOpen.2 fun W hW ↦ ?_, fun _ T _ y ↦ ?_⟩
  · have : IsAffine W := hW
    have := (key W.ι).1 (h (ofSchemeMap W.ι))
    have hr : Set.range (pullback.fst g W.ι) = (g ⁻¹ᵁ W : Set U) := by
      -- By definition `g ⁻¹ᵁ W` is the inverse image of `W` under the map underlying `g`.
      change Set.range (pullback.fst g W.ι) = g ⁻¹' (W : Set V)
      rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι]
    exact hr ▸ isCompact_range (pullback.fst g W.ι).continuous
  · obtain ⟨t, rfl⟩ := StackInGroupoids.exists_ofSchemeMap_eq y
    exact (key t).2 inferInstance

/-! ### Morphisms of finite type -/

/-- A morphism of algebraic stacks is *of finite type* if it is locally of finite type, tested on
smooth atlases, and quasi-compact. -/
structure FiniteTypeStack (f : X ⟶ Y) : Prop where
  /-- A morphism of finite type is locally of finite type. -/
  locallyOfFiniteType : SmoothLocal @LocallyOfFiniteType f
  /-- A morphism of finite type is quasi-compact. -/
  quasiCompact : QuasiCompactStack f

/-- Unfolds `FiniteTypeStack`. -/
theorem finiteTypeStack_iff {f : X ⟶ Y} :
    FiniteTypeStack f ↔ SmoothLocal @LocallyOfFiniteType f ∧ QuasiCompactStack f :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- **Agreement with schemes.** The morphism of stacks induced by a morphism of schemes `g` is of
finite type exactly when `g` is locally of finite type and quasi-compact. -/
@[simp]
theorem finiteTypeStack_ofSchemeMap_iff {g : U ⟶ V} :
    FiniteTypeStack (ofSchemeMap g) ↔ LocallyOfFiniteType g ∧ QuasiCompact g :=
  finiteTypeStack_iff.trans (and_congr (smoothLocal_ofSchemeMap_iff (P := @LocallyOfFiniteType))
    quasiCompactStack_ofSchemeMap_iff)

namespace FiniteTypeStack

variable {f : X ⟶ Y}

/-- **Base change.** The base change of a morphism of finite type along a morphism from a stack with
a smooth atlas is of finite type. -/
theorem baseChange (hf : FiniteTypeStack f) (g : Z ⟶ Y)
    (hZ : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Z), SmoothAtlas b) :
    FiniteTypeStack (twoFiberProduct.fst.{u + 1, u} g f) :=
  ⟨SmoothLocal.baseChange (P := @LocallyOfFiniteType) hf.locallyOfFiniteType g hZ,
    hf.quasiCompact.baseChange g⟩

/-- **Composition.** The composite of two morphisms of finite type is of finite type, if the
diagonal of the target is representable by algebraic spaces, for instance if the target is an
algebraic stack. -/
theorem comp {Z : StackInGroupoids.{u}} (hf : FiniteTypeStack f) {g : Y ⟶ Z.toSchPseudofunctor}
    (hg : FiniteTypeStack g) (hZ : IsRepresentableBySpaces (StackInGroupoids.diagonal Z)) :
    FiniteTypeStack (f ≫ g) :=
  ⟨SmoothLocal.comp (P := @LocallyOfFiniteType) hf.locallyOfFiniteType hg.locallyOfFiniteType,
    hf.quasiCompact.comp hg.quasiCompact hg.locallyOfFiniteType.exists_smoothAtlas_source hZ⟩

end FiniteTypeStack

end TauCeti.AlgebraicGeometry
