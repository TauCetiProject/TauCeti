/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Neron.Model
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono

/-!
# Smooth base change of Néron models

Let `j : η ⟶ S` be a morphism of schemes, `g : S' ⟶ S` a smooth morphism, and let
`j' : η' ⟶ S'`, `g' : η' ⟶ η` exhibit `η'` as the pullback `η ×_S S'`. If an `S`-scheme `X` has
the Néron mapping property relative to `j`, then its base change `X ×_S S'` has the Néron mapping
property relative to `j'`. Consequently the base change of a Néron model of `A` is a Néron model
of `A ×_η η'`.

The arithmetic instances are étale base change of Dedekind schemes, an unramified extension of
discrete valuation rings, and the restriction of a Néron model to an open subscheme of the base:
étale morphisms and open immersions are smooth. The proof uses only that a smooth `S'`-scheme is
smooth over `S` when `g` is smooth. Arbitrary base change does not preserve Néron models: after
a ramified extension of discrete valuation rings the component group of a Tate curve grows, so
the smoothness of `g` cannot be dropped.

## Main results

* `TauCeti.AlgebraicGeometry.Neron.MappingProperty.pullback`: the mapping property is stable
  under base change along `g` when `P`-schemes over the new base are `P`-schemes over the old one.
* `TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty.pullback`: the Néron mapping property
  is stable under smooth base change.
* `TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty.fromSpecStalkOfMem`: at a point of an open
  subscheme `U` of `S`, the property relative to the local scheme of `U` gives the property relative
  to the local scheme of `S`.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.baseChange`: the base change of a Néron model of
  `A` along a smooth morphism, as a Néron model of the base change of `A`.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.pullback_map_extendHom`: base change commutes with
  the extension of morphisms to Néron models.
* `TauCeti.AlgebraicGeometry.Neron.NeronModel.restrict`: the restriction of a Néron model of `A`
  along a smooth monomorphism to the base through which `j` factors, such as an open subscheme,
  as a Néron model of `A` itself.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Proposition 2(c).
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Neron

universe u

variable {η S η' S' : Scheme.{u}} {j : η ⟶ S} {g : S' ⟶ S} {j' : η' ⟶ S'} {g' : η' ⟶ η}

/-- The mapping property for a class `P` of test morphisms is stable under base change along
`g : S' ⟶ S` when every `P`-scheme over `S'` is a `P`-scheme over `S` through `g`: if `X` has the
property relative to `j : η ⟶ S` and `j' : η' ⟶ S'`, `g' : η' ⟶ η` exhibit `η'` as the pullback
of `j` along `g`, then `X ×_S S'` has the property relative to `j'`. -/
theorem MappingProperty.pullback {P : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop}
    (hP : ∀ Y : Over S', P Y.hom → P ((Over.map g).obj Y).hom) (sq : IsPullback j' g' g j)
    {X : Over S} (h : MappingProperty P j X) : MappingProperty P j' ((Over.pullback g).obj X) where
  bijective Y hY := (sq.bijective_over_pullback_map_iff X Y).2 (h.bijective _ (hP Y hY))

/-- The Néron mapping property is stable under smooth base change: if `X` has the property
relative to `j : η ⟶ S`, `g : S' ⟶ S` is smooth and `j' : η' ⟶ S'`, `g' : η' ⟶ η` exhibit `η'`
as the pullback of `j` along `g`, then `X ×_S S'` has the property relative to `j'`
(Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.2, Proposition 2(c), for étale `g`). -/
theorem NeronMappingProperty.pullback [Smooth g] (sq : IsPullback j' g' g j) {X : Over S}
    (h : NeronMappingProperty j X) : NeronMappingProperty j' ((Over.pullback g).obj X) :=
  MappingProperty.pullback (fun Y (_ : Smooth Y.hom) ↦ by dsimp; infer_instance) sq h

/-- Let `s` be a point of an open `U` of `S`. The local schemes of `U` and of `S` at `s` are
isomorphic over `U`, so the Néron mapping property relative to `Spec 𝒪_{U,s} ⟶ U` gives the property
relative to `Spec 𝒪_{S,s} ⟶ U`. -/
theorem NeronMappingProperty.fromSpecStalkOfMem {U : S.Opens} {s : S} (hs : s ∈ U)
    {X : Over U.toScheme} (h : NeronMappingProperty (U.toScheme.fromSpecStalk ⟨s, hs⟩) X) :
    NeronMappingProperty (U.fromSpecStalkOfMem s hs) X := by
  let x : U.toScheme := ⟨s, hs⟩
  let t : Spec (U.toScheme.presheaf.stalk x) ⟶ Spec (S.presheaf.stalk s) :=
    Spec.map (U.ι.stalkMap x)
  -- Instance search does not find this for `f = U.ι` directly.
  have key {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    IsIso (Spec.map (f.stalkMap x)) := inferInstance
  have : IsIso t := key U.ι x
  have ht : t ≫ U.fromSpecStalkOfMem s hs = U.toScheme.fromSpecStalk x := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact Scheme.SpecMap_stalkMap_fromSpecStalk U.ι
  have sq : IsPullback (U.fromSpecStalkOfMem s hs) (inv t) (𝟙 _) (U.toScheme.fromSpecStalk x) :=
    .of_vert_isIso ⟨by rw [Category.comp_id, IsIso.eq_inv_comp, ht]⟩
  exact (h.pullback sq).of_iso ((Over.pullbackId).app X)

namespace NeronModel

variable {A B : Over η}

/-- The base change of a Néron model of `A` along a smooth morphism `g : S' ⟶ S`: its total space
is `M.model ×_S S'`, and its marking identifies the base change of `M.model` along `j'` with the
base change `A ×_η η'` of `A` along `g'`, through the marking of `M`. The body is exposed so
that `(M.baseChange sq).model` is definitionally `(Over.pullback g).obj M.model`, and base changes
of morphisms into `M.model` are morphisms into the base-changed model. -/
@[expose]
def baseChange [Smooth g] (sq : IsPullback j' g' g j) (M : NeronModel j A) :
    NeronModel j' ((Over.pullback g').obj A) where
  model := (Over.pullback g).obj M.model
  genericIso := (Over.pullbackPullbackIsoOfComm sq.w).app M.model ≪≫
    (Over.pullback g').mapIso M.genericIso
  smooth := by dsimp; infer_instance
  isSeparated := by dsimp; infer_instance
  quasiCompact := by dsimp; infer_instance
  mappingProperty := NeronMappingProperty.pullback sq M.mappingProperty

@[simp]
theorem baseChange_model [Smooth g] (sq : IsPullback j' g' g j) (M : NeronModel j A) :
    (M.baseChange sq).model = (Over.pullback g).obj M.model :=
  (rfl)

@[simp]
theorem baseChange_genericIso_hom [Smooth g] (sq : IsPullback j' g' g j) (M : NeronModel j A) :
    (M.baseChange sq).genericIso.hom =
      (Over.pullbackPullbackIsoOfComm sq.w).hom.app M.model ≫
        (Over.pullback g').map M.genericIso.hom :=
  (rfl)

/-- The marked fibre map after smooth base change commutes with the projections to the
original fibre and total space. -/
@[simp]
theorem baseChange_genericι_comp_fst [Smooth g] (sq : IsPullback j' g' g j)
    (M : NeronModel j A) :
    (M.baseChange sq).genericι ≫ pullback.fst M.model.hom g =
      pullback.fst A.hom g' ≫ M.genericι := by
  rw [← cancel_epi ((Over.forget _).mapIso (M.baseChange sq).genericIso).hom]
  rw [Functor.mapIso_hom, Over.forget_map]
  refine ((M.baseChange sq).genericIso_hom_left_genericι_assoc
    (pullback.fst M.model.hom g)).trans ?_
  refine (Over.pullbackPullbackIsoOfComm_hom_app_left_fst sq.w M.model).symm.trans ?_
  rw [baseChange_genericIso_hom, Over.comp_left]
  symm
  refine (Category.assoc _ _ _).trans (congrArg (fun k ↦
    ((Over.pullbackPullbackIsoOfComm sq.w).hom.app M.model).left ≫ k) ?_)
  simp [Over.pullback_map_left]

-- The generated reassociation would leave the left side nested at the base-changed total space.
/-- The marked fibre projection formula followed by a morphism out of the original total space. -/
@[simp]
theorem baseChange_genericι_comp_fst_assoc [Smooth g] (sq : IsPullback j' g' g j)
    (M : NeronModel j A) {Z : Scheme.{u}} (k : M.model.left ⟶ Z) :
    (M.baseChange sq).genericι ≫ pullback.fst M.model.hom g ≫ k =
      pullback.fst A.hom g' ≫ M.genericι ≫ k :=
  (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ k) (baseChange_genericι_comp_fst sq M)).trans (Category.assoc _ _ _)

/-- Base change commutes with extension of morphisms to Néron models: the base change of the
extension of `φ : A ⟶ B` is the extension of the base change of `φ`. -/
theorem pullback_map_extendHom [Smooth g] (sq : IsPullback j' g' g j) (M : NeronModel j A)
    (N : NeronModel j B) (φ : A ⟶ B) :
    (Over.pullback g).map (M.extendHom N φ) =
      (M.baseChange sq).extendHom (N.baseChange sq) ((Over.pullback g').map φ) := by
  refine ((M.baseChange sq).eq_extendHom_iff (N := N.baseChange sq)).2 ?_
  simp only [baseChange_genericIso_hom]
  -- The objects of the left side are `(M.baseChange sq).model` and `(N.baseChange sq).model`,
  -- which `rw` does not unfold to base changes, so naturality is applied by unification.
  refine (NatTrans.naturality_assoc (F := Over.pullback g ⋙ Over.pullback j') _
    (M.extendHom N φ) _).trans ((Category.assoc _ _ _).trans ?_).symm
  simp [← Functor.map_comp]

/-- The restriction of a Néron model of `A` along a smooth monomorphism `ι : U ⟶ S`, such as the
inclusion of an open subscheme, through which `j` factors as `jU ≫ ι = j`. It is the base change
`M.baseChange` along the cartesian square `jU ≫ ι = 𝟙 η ≫ j`, with its marking transported along
the projection `A ×_η η ≅ A`, so its total space is `M.model ×_S U`. Over a connected Dedekind
scheme, with `j` the inclusion of the generic point, this restricts the Néron model to any nonempty
open subscheme. The body is exposed so that `(M.restrict ι jU h).model` is definitionally
`(Over.pullback ι).obj M.model`. -/
@[expose]
def restrict (M : NeronModel j A) {U : Scheme.{u}} (ι : U ⟶ S) [Smooth ι] [Mono ι]
    (jU : η ⟶ U) (h : jU ≫ ι = j) : NeronModel jU A :=
  (M.baseChange (h ▸ IsPullback.of_id_snd_comp_mono jU ι)).ofIso
    (Over.isoMk (asIso (pullback.fst A.hom (𝟙 η))) (by simp [pullback.condition]))

@[simp]
theorem restrict_model (M : NeronModel j A) {U : Scheme.{u}} (ι : U ⟶ S) [Smooth ι] [Mono ι]
    (jU : η ⟶ U) (h : jU ≫ ι = j) : (M.restrict ι jU h).model = (Over.pullback ι).obj M.model :=
  (rfl)

/-- The marked fibre map of the restriction, followed by the inclusion of the restricted total
space, is the marked fibre map of `M`. -/
@[simp]
theorem restrict_genericι_comp_fst (M : NeronModel j A) {U : Scheme.{u}} (ι : U ⟶ S) [Smooth ι]
    [Mono ι] (jU : η ⟶ U) (h : jU ≫ ι = j) :
    (M.restrict ι jU h).genericι ≫ pullback.fst M.model.hom ι = M.genericι := by
  simp only [restrict, Model.ofIso_genericι, Over.isoMk_inv_left, asIso_inv]
  -- The total space of the base change is the pullback only up to unfolding `baseChange`, so the
  -- composite is reassociated explicitly before `baseChange_genericι_comp_fst` applies.
  exact (Category.assoc _ _ _).trans (by simp)

end NeronModel

end TauCeti.AlgebraicGeometry.Neron
