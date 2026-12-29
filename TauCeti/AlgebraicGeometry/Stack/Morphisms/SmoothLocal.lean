/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.SmoothLocal
public import TauCeti.AlgebraicGeometry.Stack.Algebraic.FiberProduct
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf.SchemeMap
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.LeftPasting

/-!
# Smooth-local properties of morphisms of algebraic stacks

Let `P` be a property of morphisms of schemes which is smooth local on the source and on the target
(`IsSmoothLocalOnSourceTarget`), such as being smooth, flat, locally of finite presentation, locally
of finite type or surjective. A morphism `f : X ⟶ Y` of algebraic stacks *has `P`*,
`SmoothLocal P f`, if for a smooth atlas `V ⟶ Y` and a smooth atlas `U ⟶ X ×_Y V` the morphism of
schemes `U ⟶ V` has `P`. The morphism `f` need not be representable by algebraic spaces.

This does not depend on the atlases (`SmoothLocal.atlas_independent`). For two atlases of
`X ×_Y V`, a common refinement `W` is smooth and surjective over both, and `P` is tested on
`W ⟶ V`. For two atlases `V` and `V'` of `Y`, both sides are compared with the base change to a
common refinement of `V` and `V'`.

The definition makes sense for morphisms of pseudofunctors on schemes, and the results are stated
for those. That a pseudofunctor has a smooth atlas is assumed exactly where the statement needs it;
nothing is assumed about diagonals.

## Main declarations

* `TauCeti.AlgebraicGeometry.SmoothLocal`: the property of morphisms of stacks attached to `P`.
* `TauCeti.AlgebraicGeometry.SmoothLocalOver`: the case of a morphism to a scheme, read on one
  smooth atlas of the source; `smoothLocal_iff_smoothLocalOver` compares the two.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.exists_common_refinement`: two smooth atlases have a common
  refinement.
* `TauCeti.AlgebraicGeometry.SmoothLocal.atlas_independent`,
  `TauCeti.AlgebraicGeometry.smoothLocal_iff_forall`: independence of the atlases.
* `TauCeti.AlgebraicGeometry.smoothLocal_ofSchemeMap_iff`: agreement with `P` for schemes.
* `TauCeti.AlgebraicGeometry.SmoothLocal.comp`, `TauCeti.AlgebraicGeometry.SmoothLocal.baseChange`:
  stability under composition and base change.
* `TauCeti.AlgebraicGeometry.smoothLocal_comp_iff`,
  `TauCeti.AlgebraicGeometry.smoothLocal_snd_iff`: locality on the source and on the target, for
  smooth surjective morphisms representable by algebraic spaces.
* `TauCeti.AlgebraicGeometry.smoothLocal_iff_of_sourceEquiv`,
  `TauCeti.AlgebraicGeometry.smoothLocal_comp_iff_of_isEquivalence`: invariance under equivalence.

## References

* [The Stacks Project, Morphisms of Algebraic Stacks](https://stacks.math.columbia.edu/)
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack
open StackInGroupoids (ofScheme ofSchemeMap ofSchemeMap_comp ofSchemeMap_id ofSchemeMap_injective
  exists_ofSchemeMap_eq smoothAtlas_ofSchemeMap_iff smoothAtlas_id)
open CategoryTheory.Pseudofunctor.StrongTrans (eq_of_iso_of_isDiscrete)

universe u

variable {P Q : MorphismProperty Scheme.{u}} {X Y Z : SchPseudofunctor.{u}} {U V V' : Scheme.{u}}

/-! ### Atlases -/

section Atlas

/-- The composite of a smooth atlas with a smooth surjective morphism is a smooth atlas. -/
theorem SmoothAtlas.comp {a : (ofScheme U).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) {f : X ⟶ Y}
    (hf : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) f) :
    SmoothAtlas (a ≫ f) :=
  smoothAtlas_iff_representableProperty.2 ((smoothAtlas_iff_representableProperty.1 ha).comp hf)

/-- If `X` has a smooth atlas and `f : Y ⟶ X` is representable by algebraic spaces, then `Y` has a
smooth atlas. -/
theorem exists_smoothAtlas_of_isRepresentableBySpaces {f : Y ⟶ X} (hf : IsRepresentableBySpaces f)
    (hX : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X), SmoothAtlas a) :
    ∃ (W : Scheme.{u}) (c : (ofScheme W).toSchPseudofunctor ⟶ Y), SmoothAtlas c := by
  simp only [smoothAtlas_iff_representableProperty] at hX ⊢
  obtain ⟨U, a, ha⟩ := hX
  exact exists_representableProperty_of_isRepresentableBySpaces
    (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints) hf ha

/-- **Common refinements.** Two smooth atlases `a : U ⟶ X` and `b : V ⟶ X` have a common
refinement: a scheme `W` with smooth surjective morphisms to `U` and to `V` whose composites to `X`
are isomorphic. -/
theorem SmoothAtlas.exists_common_refinement {a : (ofScheme U).toSchPseudofunctor ⟶ X}
    {b : (ofScheme V).toSchPseudofunctor ⟶ X} (ha : SmoothAtlas a) (hb : SmoothAtlas b) :
    ∃ (W : Scheme.{u}) (s : W ⟶ U) (t : W ⟶ V), (Smooth s ∧ Surjective s) ∧
      (Smooth t ∧ Surjective t) ∧ Nonempty (ofSchemeMap s ≫ a ≅ ofSchemeMap t ≫ b) := by
  have ha' := smoothAtlas_iff_representableProperty.1 ha
  have hb' := smoothAtlas_iff_representableProperty.1 hb
  -- `W` is an atlas of the 2-fibre product of `U` and `V` over `X`.
  obtain ⟨W, d, hd⟩ := exists_smoothAtlas_of_isRepresentableBySpaces
    (hb'.baseChange a).isRepresentableBySpaces ⟨U, _, smoothAtlas_id U⟩
  obtain ⟨s, hs⟩ := exists_ofSchemeMap_eq (d ≫ twoFiberProduct.fst.{u + 1, u} a b)
  obtain ⟨t, ht⟩ := exists_ofSchemeMap_eq (d ≫ twoFiberProduct.snd.{u + 1, u} a b)
  refine ⟨W, s, t, smoothAtlas_ofSchemeMap_iff.1 (hs ▸ hd.comp (hb'.baseChange a)),
    smoothAtlas_ofSchemeMap_iff.1 (ht ▸ hd.comp (ha'.baseChange_snd b)), ⟨?_⟩⟩
  exact eqToIso (by rw [hs]) ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso d (twoFiberProduct.iso.{u + 1, u} a b) ≪≫ (α_ _ _ _).symm ≪≫
      eqToIso (by rw [ht])

/-- **Base change of an atlas over a scheme.** Let `q : Z ⟶ h_V` be a morphism to a scheme,
`u : U ⟶ Z` a smooth atlas, and `g : U ⟶ V` the composite. For `t : V' ⟶ V`, the scheme `U ×_V V'`
is a smooth atlas of `Z ×_V V'`, compatibly with the projections to `V'`. -/
theorem SmoothAtlas.exists_baseChange {q : Z ⟶ (ofScheme V).toSchPseudofunctor}
    {u : (ofScheme U).toSchPseudofunctor ⟶ Z} {g : U ⟶ V} (hu : SmoothAtlas u)
    (hg : u ≫ q = ofSchemeMap g) (t : V' ⟶ V) :
    ∃ u' : (ofScheme (pullback g t)).toSchPseudofunctor ⟶
        twoFiberProduct.{u + 1, u} q (ofSchemeMap t),
      SmoothAtlas u' ∧ u' ≫ twoFiberProduct.snd.{u + 1, u} q (ofSchemeMap t) =
        ofSchemeMap (pullback.snd g t) := by
  -- `U ×_V V'` presents the 2-fibre product of `u ≫ q` and `t`, which by the pasting law is the
  -- base change of `u` to `Z ×_V V'`.
  have hl : ∃ l : (ofScheme (pullback g t)).toSchPseudofunctor ⟶
      twoFiberProduct.{u + 1, u} (u ≫ q) (ofSchemeMap t),
      (∀ S, (l.app S).toFunctor.IsEquivalence) ∧
        l ≫ twoFiberProduct.snd.{u + 1, u} (u ≫ q) (ofSchemeMap t) =
          ofSchemeMap (pullback.snd g t) := by
    rw [hg]
    exact StackInGroupoids.exists_isEquivalence_comp_snd_eq (.of_hasPullback g t)
  obtain ⟨l, _, hl⟩ := hl
  let E := (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} q
    (ofSchemeMap t) u).equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  let κ := l ≫ E.inv
  have hκ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (κ.app S).toFunctor.IsEquivalence :=
    Pseudofunctor.StrongTrans.isEquivalence_comp_app l E.inv S
  refine ⟨κ ≫ twoFiberProduct.snd.{u + 1, u} u (twoFiberProduct.fst.{u + 1, u} q (ofSchemeMap t)),
    smoothAtlas_iff_representableProperty.2 ((representableProperty_iff_of_sourceEquiv κ
      (Iso.refl _)).2 ((smoothAtlas_iff_representableProperty.1 hu).baseChange_snd _)), ?_⟩
  rw [← hl]
  exact eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
    whiskerLeftIso κ
      (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} q (ofSchemeMap t) u).symm ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso l ((α_ _ _ _).symm ≪≫ whiskerRightIso E.counit _ ≪≫ λ_ _))

end Atlas

/-! ### Morphisms to a scheme -/

/-- A morphism `q : Z ⟶ h_V` from a stack to a scheme *has the property `P` of morphisms of schemes
smooth locally on the source* if there is a smooth atlas `U ⟶ Z` such that the composite `U ⟶ V` has
`P`. If `P` is smooth local on the source and on the target, this does not depend on the atlas
(`SmoothAtlas.smoothLocalOver_iff`). -/
def SmoothLocalOver (P : MorphismProperty Scheme.{u}) {Z : SchPseudofunctor.{u}} {V : Scheme.{u}}
    (q : Z ⟶ (ofScheme V).toSchPseudofunctor) : Prop :=
  ∃ (U : Scheme.{u}) (u : (ofScheme U).toSchPseudofunctor ⟶ Z) (g : U ⟶ V),
    SmoothAtlas u ∧ u ≫ q = ofSchemeMap g ∧ P g

section Over

variable {Z' : SchPseudofunctor.{u}} {q : Z ⟶ (ofScheme V).toSchPseudofunctor}

/-- Unfolds `SmoothLocalOver`. -/
theorem smoothLocalOver_iff_exists :
    SmoothLocalOver P q ↔ ∃ (U : Scheme.{u}) (u : (ofScheme U).toSchPseudofunctor ⟶ Z) (g : U ⟶ V),
      SmoothAtlas u ∧ u ≫ q = ofSchemeMap g ∧ P g :=
  Iff.rfl

/-- `SmoothLocalOver P` is monotone in `P`. -/
theorem SmoothLocalOver.mono (hPQ : P ≤ Q) (h : SmoothLocalOver P q) : SmoothLocalOver Q q := by
  obtain ⟨U, u, g, hu, hg, hP⟩ := h
  exact ⟨U, u, g, hu, hg, hPQ g hP⟩

/-- **Independence of the atlas of the source.** -/
theorem SmoothAtlas.smoothLocalOver_iff [IsSmoothLocalOnSourceTarget P]
    {u : (ofScheme U).toSchPseudofunctor ⟶ Z} {g : U ⟶ V} (hu : SmoothAtlas u)
    (hg : u ≫ q = ofSchemeMap g) : SmoothLocalOver P q ↔ P g := by
  refine ⟨fun ⟨U', u', g', hu', hg', h⟩ ↦ ?_, fun h ↦ ⟨U, u, g, hu, hg, h⟩⟩
  obtain ⟨W, s, t, ⟨_, _⟩, ⟨_, _⟩, ⟨e⟩⟩ := hu.exists_common_refinement hu'
  have hst : s ≫ g = t ≫ g' := by
    refine ofSchemeMap_injective ?_
    rw [ofSchemeMap_comp, ofSchemeMap_comp, ← hg, ← hg']
    exact eq_of_iso_of_isDiscrete ((α_ _ _ _).symm ≪≫ whiskerRightIso e q ≪≫ α_ _ _ _)
  have h' : P (t ≫ g') := (IsSmoothLocalOnSourceTarget.comp_iff t g').2 h
  rw [← hst] at h'
  exact (IsSmoothLocalOnSourceTarget.comp_iff s g).1 h'

/-- Being `P` smooth locally on the source is invariant under equivalences of the source over the
target, for every `P`. -/
theorem smoothLocalOver_iff_of_sourceEquiv {q' : Z' ⟶ (ofScheme V).toSchPseudofunctor}
    (κ : Z' ⟶ Z) (e : q' ≅ κ ≫ q) [∀ S, (κ.app S).toFunctor.IsEquivalence] :
    SmoothLocalOver P q' ↔ SmoothLocalOver P q := by
  let E := κ.equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  refine ⟨fun ⟨U, u, g, hu, hg, h⟩ ↦ ⟨U, u ≫ κ, g, hu.comp_of_isEquivalence κ, ?_, h⟩,
    fun ⟨U, u, g, hu, hg, h⟩ ↦ ⟨U, u ≫ E.inv, g, hu.comp_of_isEquivalence E.inv, ?_, h⟩⟩
  · rw [← hg]
    exact eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫ whiskerLeftIso u e.symm)
  · rw [← hg]
    exact eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫ whiskerLeftIso u
      (whiskerLeftIso E.inv e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso E.counit q ≪≫ λ_ q))

/-- **Locality on the source.** For `r : Z' ⟶ Z` representable by algebraic spaces, smooth and
surjective, `r ≫ q` has `P` smooth locally on the source exactly when `q` does. -/
theorem smoothLocalOver_comp_iff [IsSmoothLocalOnSourceTarget P] {r : Z' ⟶ Z}
    (hr : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) r)
    (q : Z ⟶ (ofScheme V).toSchPseudofunctor) :
    SmoothLocalOver P (r ≫ q) ↔ SmoothLocalOver P q := by
  refine ⟨fun ⟨U, u, g, hu, hg, h⟩ ↦ ⟨U, u ≫ r, g, hu.comp hr, ?_, h⟩, fun h ↦ ?_⟩
  · rw [← hg]
    exact eq_of_iso_of_isDiscrete (α_ _ _ _)
  · obtain ⟨U, u, _, hu, -, -⟩ := id h
    obtain ⟨W, c, hc⟩ :=
      exists_smoothAtlas_of_isRepresentableBySpaces hr.isRepresentableBySpaces ⟨U, u, hu⟩
    obtain ⟨g, hg⟩ := exists_ofSchemeMap_eq (c ≫ r ≫ q)
    refine ⟨W, c, g, hc, hg, ((hc.comp hr).smoothLocalOver_iff (q := q) ?_).1 h⟩
    rw [← hg]
    exact eq_of_iso_of_isDiscrete (α_ _ _ _)

/-- Being `P` smooth locally on the source is stable under base change to schemes, if `P` is stable
under base change. -/
theorem SmoothLocalOver.baseChange [P.IsStableUnderBaseChange] (h : SmoothLocalOver P q)
    (t : V' ⟶ V) :
    SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} q (ofSchemeMap t)) := by
  obtain ⟨U, u, g, hu, hg, hP⟩ := h
  obtain ⟨u', hu', hg'⟩ := hu.exists_baseChange hg t
  exact ⟨_, u', _, hu', hg', P.pullback_snd g t hP⟩

/-- **Locality on the target.** For `t : V' ⟶ V` smooth and surjective, `q` has `P` smooth locally
on the source exactly when its base change along `t` does. -/
theorem smoothLocalOver_snd_iff [IsSmoothLocalOnSourceTarget P]
    (q : Z ⟶ (ofScheme V).toSchPseudofunctor) (t : V' ⟶ V) [Smooth t] [Surjective t] :
    SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} q (ofSchemeMap t)) ↔
      SmoothLocalOver P q := by
  refine ⟨fun h ↦ ?_, fun ⟨U, u, g, hu, hg, h⟩ ↦ ?_⟩
  · obtain ⟨U, u', g', hu', hg', -⟩ := id h
    -- An atlas of `Z ×_V V'` is one of `Z`.
    have ht := smoothAtlas_iff_representableProperty.1
      (smoothAtlas_ofSchemeMap_iff.2 ⟨‹Smooth t›, ‹Surjective t›⟩)
    have hu := hu'.comp (ht.baseChange q)
    have hg : (u' ≫ twoFiberProduct.fst.{u + 1, u} q (ofSchemeMap t)) ≫ q =
        ofSchemeMap (g' ≫ t) := by
      rw [ofSchemeMap_comp, ← hg']
      exact eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
        whiskerLeftIso u' (twoFiberProduct.iso.{u + 1, u} q (ofSchemeMap t)) ≪≫ (α_ _ _ _).symm)
    obtain ⟨u'', hu'', hg''⟩ := hu.exists_baseChange hg t
    exact ⟨U, _, g' ≫ t, hu, hg, (IsSmoothLocalOnSourceTarget.pullback_snd_iff P (g' ≫ t) t).1
      ((hu''.smoothLocalOver_iff hg'').1 h)⟩
  · obtain ⟨u', hu', hg'⟩ := hu.exists_baseChange hg t
    exact ⟨_, u', _, hu', hg', (IsSmoothLocalOnSourceTarget.pullback_snd_iff P g t).2 h⟩

end Over

/-! ### Base changes of a morphism to schemes -/

section BaseChange

variable {A : SchPseudofunctor.{u}} (f : X ⟶ Y)

/-- The base change of `f : X ⟶ Y` along `y : V ⟶ Y` may be formed as `V ×_Y X` or as `X ×_Y V`. -/
theorem smoothLocalOver_fst_iff (y : (ofScheme V).toSchPseudofunctor ⟶ Y) :
    SmoothLocalOver P (twoFiberProduct.fst.{u + 1, u} y f) ↔
      SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f y) :=
  smoothLocalOver_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} y f)
    (twoFiberProduct.swapCompSnd.{u + 1, u} y f).symm

/-- The base change of `f : X ⟶ Y` along `V ⟶ A ⟶ Y` may be formed in two steps. -/
theorem smoothLocalOver_snd_snd_iff (y : A ⟶ Y) (w : (ofScheme V).toSchPseudofunctor ⟶ A) :
    SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} (twoFiberProduct.snd.{u + 1, u} f y) w) ↔
      SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f (w ≫ y)) :=
  smoothLocalOver_iff_of_sourceEquiv (twoFiberProduct.pullbackLeftPullbackSnd.{u + 1, u} f y w)
    (twoFiberProduct.pullbackLeftPullbackSndCompSnd.{u + 1, u} f y w).symm

/-- The condition on the base change of `f : X ⟶ Y` along `y : V ⟶ Y` only depends on `y` up to
isomorphism. -/
theorem smoothLocalOver_snd_iff_of_iso {y y' : (ofScheme V).toSchPseudofunctor ⟶ Y} (e : y ≅ y') :
    SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f y) ↔
      SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f y') :=
  let e' : y ≅ 𝟙 _ ≫ y' := e ≪≫ (λ_ y').symm
  smoothLocalOver_iff_of_sourceEquiv (twoFiberProduct.mapRight.{u + 1, u} f (𝟙 _) e')
    (twoFiberProduct.mapRightCompSnd.{u + 1, u} f (𝟙 _) e' ≪≫ ρ_ _).symm

/-- The condition on the base change of `f : X ⟶ Y` along `y : V ⟶ Y` may be tested on a smooth
surjective morphism `s : V' ⟶ V`. -/
theorem smoothLocalOver_snd_ofSchemeMap_comp_iff [IsSmoothLocalOnSourceTarget P]
    (y : (ofScheme V).toSchPseudofunctor ⟶ Y) (s : V' ⟶ V) [Smooth s] [Surjective s] :
    SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f (ofSchemeMap s ≫ y)) ↔
      SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f y) :=
  (smoothLocalOver_snd_snd_iff f y (ofSchemeMap s)).symm.trans (smoothLocalOver_snd_iff _ s)

end BaseChange

/-! ### Definition and independence of the atlases -/

/-- Let `P` be a property of morphisms of schemes which is smooth local on the source and on the
target (`IsSmoothLocalOnSourceTarget`). A morphism `f : X ⟶ Y` of algebraic stacks *has `P`* if
there are a smooth atlas `V ⟶ Y` and a smooth atlas `U ⟶ X ×_Y V` such that the composite `U ⟶ V`
has `P`. By `SmoothLocal.atlas_independent` this holds for all such atlases as soon as it holds for
one pair. -/
def SmoothLocal (P : MorphismProperty Scheme.{u}) {X Y : SchPseudofunctor.{u}} (f : X ⟶ Y) : Prop :=
  ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas v ∧
    SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f v)

section SmoothLocal

variable {f : X ⟶ Y} {v : (ofScheme V).toSchPseudofunctor ⟶ Y}

/-- Unfolds `SmoothLocal`. -/
theorem smoothLocal_iff_exists :
    SmoothLocal P f ↔ ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y) (U : Scheme.{u})
      (u : (ofScheme U).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} f v) (g : U ⟶ V),
      SmoothAtlas v ∧ SmoothAtlas u ∧
        u ≫ twoFiberProduct.snd.{u + 1, u} f v = ofSchemeMap g ∧ P g :=
  ⟨fun ⟨V, v, hv, U, u, g, h⟩ ↦ ⟨V, v, U, u, g, hv, h⟩,
    fun ⟨V, v, U, u, g, hv, h⟩ ↦ ⟨V, v, hv, U, u, g, h⟩⟩

/-- `SmoothLocal P` is monotone in `P`. For instance, smooth morphisms of stacks are flat and
locally of finite presentation. -/
theorem SmoothLocal.mono (hPQ : P ≤ Q) (h : SmoothLocal P f) : SmoothLocal Q f := by
  obtain ⟨V, v, hv, h⟩ := h
  exact ⟨V, v, hv, h.mono hPQ⟩

/-- The target of a morphism with a smooth-local property has a smooth atlas. -/
theorem SmoothLocal.exists_smoothAtlas_target (h : SmoothLocal P f) :
    ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas v :=
  let ⟨V, v, hv, _⟩ := h
  ⟨V, v, hv⟩

/-- The source of a morphism with a smooth-local property has a smooth atlas. -/
theorem SmoothLocal.exists_smoothAtlas_source (h : SmoothLocal P f) :
    ∃ (U : Scheme.{u}) (u : (ofScheme U).toSchPseudofunctor ⟶ X), SmoothAtlas u :=
  let ⟨_, _, hv, U, _, _, hu, _⟩ := h
  ⟨U, _, hu.comp ((smoothAtlas_iff_representableProperty.1 hv).baseChange f)⟩

variable [IsSmoothLocalOnSourceTarget P]

/-- **Independence of the atlas of the target.** -/
theorem SmoothAtlas.smoothLocal_iff (hv : SmoothAtlas v) :
    SmoothLocal P f ↔ SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f v) := by
  refine ⟨fun ⟨V', v', hv', h⟩ ↦ ?_, fun h ↦ ⟨V, v, hv, h⟩⟩
  obtain ⟨W, s, t, ⟨_, _⟩, ⟨_, _⟩, ⟨e⟩⟩ := hv.exists_common_refinement hv'
  exact (smoothLocalOver_snd_ofSchemeMap_comp_iff f v s).1
    ((smoothLocalOver_snd_iff_of_iso f e).2
      ((smoothLocalOver_snd_ofSchemeMap_comp_iff f v' t).2 h))

/-- **Independence of the atlases.** Let `v : V ⟶ Y` and `u : U ⟶ X ×_Y V` be smooth atlases. Then
`f : X ⟶ Y` has the smooth-local property `P` exactly when the composite `g : U ⟶ V` has it. -/
theorem SmoothLocal.atlas_independent (hv : SmoothAtlas v)
    {u : (ofScheme U).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} f v} (hu : SmoothAtlas u)
    {g : U ⟶ V} (hg : u ≫ twoFiberProduct.snd.{u + 1, u} f v = ofSchemeMap g) :
    SmoothLocal P f ↔ P g :=
  hv.smoothLocal_iff.trans (hu.smoothLocalOver_iff hg)

/-- For a morphism `f : X ⟶ Y` between stacks with smooth atlases, `f` has the smooth-local property
`P` exactly when `U ⟶ V` has `P` for all smooth atlases `V ⟶ Y` and `U ⟶ X ×_Y V`. -/
theorem smoothLocal_iff_forall
    (hX : ∃ (U : Scheme.{u}) (a : (ofScheme U).toSchPseudofunctor ⟶ X), SmoothAtlas a)
    (hY : ∃ (V : Scheme.{u}) (b : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas b) :
    SmoothLocal P f ↔ ∀ ⦃V U : Scheme.{u}⦄ (v : (ofScheme V).toSchPseudofunctor ⟶ Y)
      (u : (ofScheme U).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} f v) (g : U ⟶ V),
      SmoothAtlas v → SmoothAtlas u → u ≫ twoFiberProduct.snd.{u + 1, u} f v = ofSchemeMap g →
        P g := by
  refine ⟨fun h _ _ _ _ _ hv hu hg ↦ (SmoothLocal.atlas_independent hv hu hg).1 h, fun h ↦ ?_⟩
  obtain ⟨V, v, hv⟩ := hY
  obtain ⟨U, u, hu⟩ := exists_smoothAtlas_of_isRepresentableBySpaces
    (hv.smooth.isRepresentableBySpaces.baseChange f) hX
  obtain ⟨g, hg⟩ := exists_ofSchemeMap_eq (u ≫ twoFiberProduct.snd.{u + 1, u} f v)
  exact ⟨V, v, hv, U, u, g, hu, hg, h v u g hv hu hg⟩

/-- A morphism has `Q ⊓ P` exactly when it has both `Q` and `P`, if `P` is smooth local on the
source and on the target. -/
theorem smoothLocal_inf_iff : SmoothLocal (Q ⊓ P) f ↔ SmoothLocal Q f ∧ SmoothLocal P f := by
  refine ⟨fun h ↦ ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun ⟨hQ, hP⟩ ↦ ?_⟩
  obtain ⟨V, v, hv, U, u, g, hu, hg, h⟩ := hQ
  exact ⟨V, v, hv, U, u, g, hu, hg, h, (SmoothLocal.atlas_independent hv hu hg).1 hP⟩

/-! ### Morphisms to schemes and morphisms of schemes -/

/-- For a morphism to a scheme, `P` may be tested on one smooth atlas of the source. -/
theorem smoothLocal_iff_smoothLocalOver {q : X ⟶ (ofScheme V).toSchPseudofunctor} :
    SmoothLocal P q ↔ SmoothLocalOver P q := by
  refine ((smoothAtlas_ofSchemeMap_iff (g := 𝟙 V)).2
    ⟨inferInstance, inferInstance⟩).smoothLocal_iff.trans ?_
  exact smoothLocalOver_snd_iff q (𝟙 V)

/-- **Agreement with schemes.** The morphism of stacks induced by a morphism of schemes `g` has the
smooth-local property `P` exactly when `g` has `P`. -/
@[simp]
theorem smoothLocal_ofSchemeMap_iff {g : U ⟶ V} : SmoothLocal P (ofSchemeMap g) ↔ P g := by
  refine smoothLocal_iff_smoothLocalOver.trans
    (((smoothAtlas_ofSchemeMap_iff (g := 𝟙 U)).2 ⟨inferInstance, inferInstance⟩).smoothLocalOver_iff
      ?_)
  rw [← ofSchemeMap_comp, Category.id_comp]

/-! ### Equivalences -/

omit [IsSmoothLocalOnSourceTarget P] in
/-- Smooth-local properties are invariant under equivalences of the source over the target. -/
theorem smoothLocal_iff_of_sourceEquiv {X' : SchPseudofunctor.{u}} {f' : X' ⟶ Y} (κ : X' ⟶ X)
    (e : f' ≅ κ ≫ f) [∀ S, (κ.app S).toFunctor.IsEquivalence] :
    SmoothLocal P f' ↔ SmoothLocal P f :=
  exists_congr fun _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    (smoothLocalOver_fst_iff f' v).symm.trans <|
      (smoothLocalOver_iff_of_sourceEquiv (twoFiberProduct.mapRight.{u + 1, u} v κ e)
        (twoFiberProduct.mapRightCompFst.{u + 1, u} v κ e).symm).trans (smoothLocalOver_fst_iff f v)

omit [IsSmoothLocalOnSourceTarget P] in
/-- Smooth-local properties are invariant under isomorphism of morphisms. -/
theorem smoothLocal_iff_of_iso {f' : X ⟶ Y} (e : f ≅ f') : SmoothLocal P f ↔ SmoothLocal P f' :=
  smoothLocal_iff_of_sourceEquiv (𝟙 X) (e ≪≫ (λ_ f').symm)

omit [IsSmoothLocalOnSourceTarget P] in
/-- A morphism whose components are equivalences, for instance an identity, has every property
containing the identities of schemes, if its target has a smooth atlas. -/
theorem SmoothLocal.of_isEquivalence [P.ContainsIdentities] (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence]
    (hY : ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas v) :
    SmoothLocal P f := by
  obtain ⟨V, v, hv⟩ := hY
  -- The projection `X ×_Y V ⟶ V` is an equivalence, and its inverse is an atlas.
  let E := (twoFiberProduct.snd.{u + 1, u} f v).equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  refine ⟨V, v, hv, V, 𝟙 _ ≫ E.inv, 𝟙 V, (smoothAtlas_id V).comp_of_isEquivalence E.inv, ?_,
    P.id_mem V⟩
  rw [ofSchemeMap_id]
  exact eq_of_iso_of_isDiscrete (whiskerRightIso (λ_ E.inv) _ ≪≫ E.counit)

/-! ### Locality on the source and on the target -/

/-- **Locality on the source.** Let `p : X' ⟶ X` be representable by algebraic spaces, smooth and
surjective, for instance a smooth atlas. Then `p ≫ f` has the smooth-local property `P` exactly when
`f` does. -/
theorem smoothLocal_comp_iff {X' : SchPseudofunctor.{u}} {p : X' ⟶ X}
    (hp : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) p) (f : X ⟶ Y) :
    SmoothLocal P (p ≫ f) ↔ SmoothLocal P f :=
  exists_congr fun _ ↦ exists_congr fun v ↦ and_congr_right fun _ ↦
    -- `X' ×_Y V ⟶ X ×_Y V` is a base change of `p`.
    (smoothLocalOver_iff_of_sourceEquiv
      (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} f v p)
      (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} f v p).symm).symm.trans
        (smoothLocalOver_comp_iff (hp.baseChange_snd _) _)

/-- **Locality on the target.** Let `b : Y' ⟶ Y` be representable by algebraic spaces, smooth and
surjective, where `Y'` has a smooth atlas; for instance `b` may be a smooth atlas. Then `f` has the
smooth-local property `P` exactly when its base change `X ×_Y Y' ⟶ Y'` does. -/
theorem smoothLocal_snd_iff {Y' : SchPseudofunctor.{u}} {b : Y' ⟶ Y}
    (hb : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) b)
    (hY' : ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y'), SmoothAtlas v)
    (f : X ⟶ Y) : SmoothLocal P (twoFiberProduct.snd.{u + 1, u} f b) ↔ SmoothLocal P f := by
  obtain ⟨V, v, hv⟩ := hY'
  exact hv.smoothLocal_iff.trans
    ((smoothLocalOver_snd_snd_iff f b v).trans (hv.comp hb).smoothLocal_iff.symm)

/-! ### Base change -/

section BaseChange

variable [P.IsStableUnderBaseChange]

/-- If `f : X ⟶ Y` has a smooth-local property `P` stable under base change, then so does its base
change to every scheme over `Y`. -/
theorem SmoothLocal.smoothLocalOver_snd (h : SmoothLocal P f)
    (y : (ofScheme V).toSchPseudofunctor ⟶ Y) :
    SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f y) := by
  obtain ⟨V₁, v, hv, h⟩ := h
  -- `T` is an atlas of the 2-fibre product of `V` and the atlas `V₁` over `Y`.
  obtain ⟨T, d, hd⟩ := exists_smoothAtlas_of_isRepresentableBySpaces
    (hv.smooth.isRepresentableBySpaces.baseChange y) ⟨V, _, smoothAtlas_id V⟩
  obtain ⟨s, hs⟩ := exists_ofSchemeMap_eq (d ≫ twoFiberProduct.fst.{u + 1, u} y v)
  obtain ⟨t, ht⟩ := exists_ofSchemeMap_eq (d ≫ twoFiberProduct.snd.{u + 1, u} y v)
  obtain ⟨_, _⟩ := smoothAtlas_ofSchemeMap_iff.1
    (hs ▸ hd.comp ((smoothAtlas_iff_representableProperty.1 hv).baseChange y))
  let e : ofSchemeMap s ≫ y ≅ ofSchemeMap t ≫ v :=
    eqToIso (by rw [hs]) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso d (twoFiberProduct.iso.{u + 1, u} y v) ≪≫ (α_ _ _ _).symm ≪≫
        eqToIso (by rw [ht])
  exact (smoothLocalOver_snd_ofSchemeMap_comp_iff f y s).1
    ((smoothLocalOver_snd_iff_of_iso f e).2
      ((smoothLocalOver_snd_snd_iff f v (ofSchemeMap t)).1 (h.baseChange t)))

/-- A morphism `f : X ⟶ Y` to a stack with a smooth atlas has a smooth-local property `P` stable
under base change exactly when all its base changes to schemes have it. -/
theorem smoothLocal_iff_forall_smoothLocalOver_snd
    (hY : ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y), SmoothAtlas v) :
    SmoothLocal P f ↔ ∀ ⦃T : Scheme.{u}⦄ (y : (ofScheme T).toSchPseudofunctor ⟶ Y),
      SmoothLocalOver P (twoFiberProduct.snd.{u + 1, u} f y) :=
  ⟨fun h _ y ↦ h.smoothLocalOver_snd y, fun h ↦
    let ⟨V, v, hv⟩ := hY
    ⟨V, v, hv, h v⟩⟩

/-- **Base change**, as the second projection of a 2-fibre product. Let `P` be a smooth-local
property stable under base change. If `f : X ⟶ Y` has `P`, so does `X ×_Y Y' ⟶ Y'`, for every
morphism `g : Y' ⟶ Y` from a stack with a smooth atlas. -/
theorem SmoothLocal.baseChange_snd (h : SmoothLocal P f) {Y' : SchPseudofunctor.{u}} (g : Y' ⟶ Y)
    (hY' : ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y'), SmoothAtlas v) :
    SmoothLocal P (twoFiberProduct.snd.{u + 1, u} f g) := by
  obtain ⟨V, v, hv⟩ := hY'
  exact ⟨V, v, hv, (smoothLocalOver_snd_snd_iff f g v).2 (h.smoothLocalOver_snd (v ≫ g))⟩

/-- **Base change**, as the first projection of a 2-fibre product. -/
theorem SmoothLocal.baseChange (h : SmoothLocal P f) {Y' : SchPseudofunctor.{u}} (g : Y' ⟶ Y)
    (hY' : ∃ (V : Scheme.{u}) (v : (ofScheme V).toSchPseudofunctor ⟶ Y'), SmoothAtlas v) :
    SmoothLocal P (twoFiberProduct.fst.{u + 1, u} g f) :=
  (smoothLocal_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} g f)
    (twoFiberProduct.swapCompSnd.{u + 1, u} g f).symm).2 (h.baseChange_snd g hY')

end BaseChange

/-! ### Composition -/

/-- **Composition.** Let `P` be a smooth-local property stable under composition. If `f : X ⟶ Y` and
`g : Y ⟶ Z` have `P`, so does `f ≫ g`. -/
theorem SmoothLocal.comp [P.IsStableUnderComposition] {g : Y ⟶ Z} (hf : SmoothLocal P f)
    (hg : SmoothLocal P g) : SmoothLocal P (f ≫ g) := by
  -- `W` is an atlas of `Z`, `V` one of `Y ×_Z W`, hence of `Y`, and `U` one of `X ×_Y V`.
  obtain ⟨W, w, hw, V, v, k, hv, hk, hPk⟩ := hg
  let r := twoFiberProduct.fst.{u + 1, u} g w
  have hvr := hv.comp ((smoothAtlas_iff_representableProperty.1 hw).baseChange g)
  obtain ⟨U, u, j, hu, hj, hPj⟩ := hvr.smoothLocal_iff.1 hf
  -- `c : X ×_Y V ⟶ X ×_Y (Y ×_Z W)` is a base change of `v`, and its target is `X ×_Z W`.
  let E := (twoFiberProduct.pullbackLeftPullbackSnd.{u + 1, u} f r v).equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  let p := twoFiberProduct.snd.{u + 1, u} f r
  let c := E.inv ≫ twoFiberProduct.fst.{u + 1, u} p v
  have hc : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) c :=
    (representableProperty_iff_of_sourceEquiv E.inv (Iso.refl _)).2
      ((smoothAtlas_iff_representableProperty.1 hv).baseChange p)
  let ec : c ≫ p ≅ twoFiberProduct.snd.{u + 1, u} f (v ≫ r) ≫ v :=
    α_ _ _ _ ≪≫ whiskerLeftIso E.inv (twoFiberProduct.iso.{u + 1, u} p v ≪≫
      whiskerRightIso
        (twoFiberProduct.pullbackLeftPullbackSndCompSnd.{u + 1, u} f r v).symm v) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso ((α_ _ _ _).symm ≪≫ whiskerRightIso E.counit _ ≪≫ λ_ _) v
  let π := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g w f
  refine ⟨W, w, hw, U, (u ≫ c) ≫ π, j ≫ k, (hu.comp hc).comp_of_isEquivalence π, ?_,
    P.comp_mem j k hPj hPk⟩
  rw [ofSchemeMap_comp, ← hj, ← hk]
  exact eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
    whiskerLeftIso (u ≫ c) (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} g w f) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso u ec ≪≫ (α_ _ _ _).symm) _ ≪≫
    α_ _ _ _)

/-- Smooth-local properties are invariant under equivalences of the target. -/
theorem smoothLocal_comp_iff_of_isEquivalence {Y' : SchPseudofunctor.{u}} (ψ : Y ⟶ Y')
    [∀ S, (ψ.app S).toFunctor.IsEquivalence] : SmoothLocal P (f ≫ ψ) ↔ SmoothLocal P f := by
  -- The statement for a given atlas `v` of `Y`, which gives the atlas `v ≫ ψ` of `Y'`.
  have key {V : Scheme.{u}} {v : (ofScheme V).toSchPseudofunctor ⟶ Y} (hv : SmoothAtlas v) :
      SmoothLocal P (f ≫ ψ) ↔ SmoothLocal P f := by
    let w := v ≫ ψ
    let N := (twoFiberProduct.snd.{u + 1, u} ψ w).equivalenceOfIsEquivalence
    have hN := N.isEquivalence_inv_app
    let v' := N.inv ≫ twoFiberProduct.fst.{u + 1, u} ψ w
    let e : v' ≫ ψ ≅ w := α_ _ _ _ ≪≫ whiskerLeftIso N.inv (twoFiberProduct.iso.{u + 1, u} ψ w) ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso N.counit w ≪≫ λ_ w
    have hw : SmoothAtlas w := hv.comp_of_isEquivalence ψ
    have hv' : SmoothAtlas v' := smoothAtlas_iff_representableProperty.2
      ((representableProperty_comp_iff_of_isEquivalence ψ).1
        ((representableProperty_iff_of_iso e).2 (smoothAtlas_iff_representableProperty.1 hw)))
    let m := twoFiberProduct.mapRight.{u + 1, u} f N.inv (Iso.refl v')
    let π := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} ψ w f
    refine hw.smoothLocal_iff.trans (.trans ?_ hv'.smoothLocal_iff.symm)
    refine (smoothLocalOver_iff_of_sourceEquiv (m ≫ π) (Iso.symm ?_)).symm
    exact α_ _ _ _ ≪≫
      whiskerLeftIso m (twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} ψ w f) ≪≫
      (α_ _ _ _).symm ≪≫
      whiskerRightIso (twoFiberProduct.mapRightCompSnd.{u + 1, u} f N.inv (Iso.refl v')) _ ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso _ N.counit ≪≫ ρ_ _
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨V, v, hv⟩ := h.exists_smoothAtlas_target
    have hE := ψ.equivalenceOfIsEquivalence.isEquivalence_inv_app
    exact (key (hv.comp_of_isEquivalence ψ.equivalenceOfIsEquivalence.inv)).1 h
  · obtain ⟨V, v, hv⟩ := h.exists_smoothAtlas_target
    exact (key hv).2 h

end SmoothLocal

end TauCeti.AlgebraicGeometry
