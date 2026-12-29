/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Inertia
public import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Restrict
public import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Basic
import TauCeti.CategoryTheory.Aut.Basic
import TauCeti.CategoryTheory.Aut.Representable
import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Yoneda

/-!
# Functoriality of representing schemes

Let `𝒫` be a relatively representable moduli problem over `Ell/B`, with representing schemes
`𝒫_{E/S} = D.rep X` for `X = (E/S)`. This file makes the representing schemes functorial, both in
the object `X` of `Ell/B` and in the problem `𝒫`.

The base change `X.baseChangeFunctor.obj (D.rep X)` of `E` to `𝒫_{E/S}` carries the universal
`𝒫`-structure. An arrow `Z ⟶ X.baseChangeFunctor.obj (D.rep X)` of `Ell/B` is the same as an arrow
`g : Z ⟶ X` together with a `𝒫`-structure `α` on `Z`
(`ModuliProblem.RelRepData.classify`, `ModuliProblem.RelRepData.hom_ext_universal`), and the
constructions below are compared through this description.

* The morphism `𝒫_{E'/S'} ⟶ 𝒫_{E/S}` induced by an arrow `f : (E'/S') ⟶ (E/S)`
  (`ModuliProblem.RelRepData.repBaseChange`) is the morphism of bases of the arrow over `f` which
  pulls the universal structure back to the universal structure
  (`ModuliProblem.RelRepData.repBaseChange_eq_universalMap_base`), and it is functorial in `f`.
* A morphism `φ : 𝒫 ⟶ 𝒫'` of relatively representable problems induces morphisms
  `𝒫_{E/S} ⟶ 𝒫'_{E/S}` over `S` (`ModuliProblem.RelRepData.mapRep`), functorially and compatibly
  with the previous ones, so that `𝒫_{E'/S'} ⟶ 𝒫'_{E'/S'}` is a base change of `𝒫_{E/S} ⟶ 𝒫'_{E/S}`
  (`ModuliProblem.RelRepData.isPullback_mapRep_left`). Every compatible family of morphisms of
  representing schemes comes from exactly one morphism of moduli problems
  (`ModuliProblem.RelRepData.homOfRep`, `ModuliProblem.RelRepData.hom_ext_mapRep`).
* An action of a monoid on `𝒫` induces actions on the schemes `𝒫_{E/S}`
  (`ModuliProblem.RelRepData.repAction`, `ModuliProblem.RelRepData.schemeAction`), with trivial
  inertia groups if the action of a group on `𝒫` is free
  (`ModuliProblem.ActsFreely.inertia_schemeAction_eq_bot`).
* The restriction of `𝒫` along a morphism `B' ⟶ B` has the same representing schemes, with the same
  induced morphisms and actions (`ModuliProblem.RelRepData.mapRep_restrict`,
  `ModuliProblem.RelRepData.schemeAction_restrict`).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.classify`: the arrow classifying a level
  structure.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.universalMap`: the arrow between the base
  changes to the representing schemes induced by an arrow of `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.mapRep`: the morphism of representing schemes
  induced by a morphism of moduli problems.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.homOfRep`: the morphism of moduli problems
  given by a compatible family of morphisms of representing schemes.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.classifyingPoint`: the point of a representing
  scheme classifying a level structure, the morphism of bases of `classify`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.schemeAction`: the action on a representing
  scheme induced by an action on the moduli problem.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry TauCeti.SchemeInertia

universe u

namespace TauCeti.AlgebraicGeometry.ModuliProblem

variable {B : Scheme.{u}} {P P' P'' : ModuliProblem B}

namespace RelRepData

variable (D : P.RelRepData) (D' : P'.RelRepData) (D'' : P''.RelRepData) {X Y Z : EllObj B}

/-! ### Arrows to the universal curve over a representing scheme -/

/-- The base change of `X` to `D.rep X` represents the pairs of a `𝒫`-structure on `Z` and an arrow
`Z ⟶ X`. This is `tensorRepresentableBy` for the problem represented by `X` itself. -/
private noncomputable def pairRepresentableBy (X : EllObj B) :
    (P ⊗ yoneda.obj X ⋙ uliftFunctor.{u + 1}).RepresentableBy (X.baseChangeFunctor.obj (D.rep X)) :=
  D.tensorRepresentableBy (.uliftYoneda X)

/-- The arrow **classifying** a `𝒫`-structure `α` on `Z` along an arrow `g : Z ⟶ X`: the arrow from
`Z` to the base change of `X` to the representing scheme `D.rep X` which lifts `g`
(`classify_comp_baseChangeFunctorHom`) and pulls the universal structure back to `α`
(`map_classify_universal`). -/
noncomputable def classify (g : Z ⟶ X) (α : P.obj (op Z)) :
    Z ⟶ X.baseChangeFunctor.obj (D.rep X) :=
  (D.pairRepresentableBy X).homEquiv.symm (α, ⟨g⟩)

private theorem pair_classify (g : Z ⟶ X) (α : P.obj (op Z)) :
    (P.map (D.classify g α).op (D.universal X),
      (⟨D.classify g α ≫ X.baseChangeFunctorHom (D.rep X)⟩ : ULift.{u + 1} (Z ⟶ X))) =
        (α, ⟨g⟩) := by
  rw [← Functor.RepresentableBy.uliftYoneda_homEquiv_apply, ← tensorRepresentableBy_homEquiv,
    classify, pairRepresentableBy, Equiv.apply_symm_apply]

/-- The arrow classifying `α` along `g` lifts `g`. -/
@[reassoc (attr := simp)]
theorem classify_comp_baseChangeFunctorHom (g : Z ⟶ X) (α : P.obj (op Z)) :
    D.classify g α ≫ X.baseChangeFunctorHom (D.rep X) = g :=
  congrArg (fun p ↦ p.2.down) (D.pair_classify g α)

/-- The arrow classifying `α` pulls the universal structure back to `α`. -/
@[simp]
theorem map_classify_universal (g : Z ⟶ X) (α : P.obj (op Z)) :
    P.map (D.classify g α).op (D.universal X) = α :=
  congrArg Prod.fst (D.pair_classify g α)

/-- Two arrows to the base change of `X` to `D.rep X` are equal when they lift the same arrow to `X`
and pull the universal structure back to the same structure. -/
theorem hom_ext_universal {a b : Z ⟶ X.baseChangeFunctor.obj (D.rep X)}
    (h : a ≫ X.baseChangeFunctorHom (D.rep X) = b ≫ X.baseChangeFunctorHom (D.rep X))
    (h' : P.map a.op (D.universal X) = P.map b.op (D.universal X)) : a = b :=
  (D.pairRepresentableBy X).homEquiv.injective <| by
    rw [pairRepresentableBy, tensorRepresentableBy_homEquiv, tensorRepresentableBy_homEquiv, h', h]

/-- Base change along a morphism `t : T ⟶ T'` over the base of `X` pulls the structure classified by
`k : T' ⟶ D.rep X` back to the structure classified by `t ≫ k`. -/
theorem map_baseChangeFunctor_map_homEquiv {T T' : Over X.base} (t : T ⟶ T') (k : T' ⟶ D.rep X) :
    P.map (X.baseChangeFunctor.map t).op ((D.representableBy X).homEquiv k) =
      (D.representableBy X).homEquiv (t ≫ k) :=
  -- `(P.fibre X).map t.op` is the left-hand map by definition of `fibre`
  ((D.representableBy X).homEquiv_comp t k).symm

include D in
/-- If `t : T ⟶ T'` is an epimorphism of schemes over the base of `X = (E/S)`, a `𝒫`-structure on
the base change of `E` to `T'` is determined by its pull-back to `T`. -/
theorem map_baseChangeFunctor_map_injective {T T' : Over X.base} (t : T ⟶ T') [Epi t] :
    Function.Injective (P.map (X.baseChangeFunctor.map t).op) := by
  intro a b h
  obtain ⟨k, rfl⟩ := (D.representableBy X).homEquiv.surjective a
  obtain ⟨l, rfl⟩ := (D.representableBy X).homEquiv.surjective b
  rw [map_baseChangeFunctor_map_homEquiv, map_baseChangeFunctor_map_homEquiv] at h
  rw [(cancel_epi t).1 ((D.representableBy X).homEquiv.injective h)]

/-! ### Functoriality in the object of `Ell/B` -/

/-- An arrow `f : X ⟶ Y` induces an arrow between the base changes to the representing schemes: the
one over `f` which pulls the universal structure over `Y` back to the universal structure over
`X`. -/
noncomputable def universalMap (f : X ⟶ Y) :
    X.baseChangeFunctor.obj (D.rep X) ⟶ Y.baseChangeFunctor.obj (D.rep Y) :=
  D.classify (X.baseChangeFunctorHom (D.rep X) ≫ f) (D.universal X)

/-- The arrow `universalMap f` lies over `f`. -/
@[reassoc (attr := simp)]
theorem universalMap_comp_baseChangeFunctorHom (f : X ⟶ Y) :
    D.universalMap f ≫ Y.baseChangeFunctorHom (D.rep Y) = X.baseChangeFunctorHom (D.rep X) ≫ f :=
  D.classify_comp_baseChangeFunctorHom _ _

/-- The arrow `universalMap f` pulls the universal structure back to the universal structure. -/
@[simp]
theorem map_universalMap_universal (f : X ⟶ Y) :
    P.map (D.universalMap f).op (D.universal Y) = D.universal X :=
  D.map_classify_universal _ _

/-- Classifying `α` along `g` and applying `universalMap f` classifies `α` along `g ≫ f`. -/
@[reassoc]
theorem classify_comp_universalMap (g : Z ⟶ X) (α : P.obj (op Z)) (f : X ⟶ Y) :
    D.classify g α ≫ D.universalMap f = D.classify (g ≫ f) α :=
  D.hom_ext_universal (by simp) (by simp)

/-- An arrow `k` followed by the arrow classifying `α` classifies the pull-back of `α` along `k`. -/
theorem comp_classify {W : EllObj B} (k : W ⟶ Z) (g : Z ⟶ X) (α : P.obj (op Z)) :
    k ≫ D.classify g α = D.classify (k ≫ g) (P.map k.op α) :=
  D.hom_ext_universal (by simp) (by simp)

/-- The identity induces the identity. -/
@[simp]
theorem universalMap_id (X : EllObj B) : D.universalMap (𝟙 X) = 𝟙 _ :=
  D.hom_ext_universal (by simp) (by simp)

/-- The arrows `universalMap` compose. -/
@[reassoc (attr := simp)]
theorem universalMap_comp_universalMap (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.universalMap f ≫ D.universalMap g = D.universalMap (f ≫ g) :=
  D.classify_comp_universalMap _ _ _ |>.trans (by simp [universalMap])

/-- The morphism of representing schemes induced by an arrow `f` of `Ell/B` is the morphism of bases
of `universalMap f`. -/
theorem repBaseChange_eq_universalMap_base (f : X ⟶ Y) :
    D.repBaseChange f = (D.universalMap f).base := by
  -- The left-hand side is the morphism of bases of the arrow `a`, which pulls the universal
  -- structure over `Y` back to the universal structure over `X`.
  let k : (Over.map f.base).obj (D.rep X) ⟶ D.rep Y :=
    ((Over.mapPullbackAdj f.base).homEquiv _ _).symm (D.repIsoPullback f).hom
  let a := (EllObj.baseChangeFunctorIso f).hom.app (D.rep X) ≫ Y.baseChangeFunctor.map k
  have h : D.universalMap f = a := by
    refine D.hom_ext_universal (by simp [a]) ?_
    rw [map_universalMap_universal, op_comp, Functor.map_comp_apply,
      map_baseChangeFunctor_map_universal,
      ← D.representableByPullback_homEquiv_repIsoPullback_hom f,
      representableByPullback_homEquiv]
  rw [repBaseChange_def, ← Over.mapPullbackAdj_homEquiv_symm_left, h, EllObj.comp_base,
    EllObj.baseChangeFunctorIso_hom_app_base, EllObj.baseChangeFunctor_map_base]
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  exact (Category.id_comp k.left).symm

/-- The identity arrow induces the identity of the representing scheme. -/
@[simp]
theorem repBaseChange_id (X : EllObj B) : D.repBaseChange (𝟙 X) = 𝟙 (D.rep X).left := by
  rw [repBaseChange_eq_universalMap_base, D.universalMap_id]
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  exact EllObj.id_base _

/-- The morphism of representing schemes induced by a composite is the composite. -/
@[simp, reassoc]
theorem repBaseChange_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    D.repBaseChange (f ≫ g) = D.repBaseChange f ≫ D.repBaseChange g := by
  simp only [repBaseChange_eq_universalMap_base, ← D.universalMap_comp_universalMap]
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  exact EllObj.comp_base _ _

variable {D D'}

/-! ### Functoriality in the moduli problem -/

/-- The morphism of bases of `universalMap f`, followed by the base change along `k`. -/
private theorem universalMap_comp_map_base (f : X ⟶ Y) {T : Over Y.base} (k : D.rep Y ⟶ T) :
    (D.universalMap f ≫ Y.baseChangeFunctor.map k).base = D.repBaseChange f ≫ k.left := by
  rw [EllObj.comp_base, EllObj.baseChangeFunctor_map_base, repBaseChange_eq_universalMap_base]
  -- both sides are now the same, since the base of `Y.baseChangeFunctor.obj T` is `T.left`
  rfl

/-- The morphism of bases of the base change along `k`, followed by `universalMap f`. -/
private theorem map_comp_universalMap_base (f : X ⟶ Y) {T : Over X.base} (k : T ⟶ D.rep X) :
    (X.baseChangeFunctor.map k ≫ D.universalMap f).base = k.left ≫ D.repBaseChange f := by
  rw [EllObj.comp_base, EllObj.baseChangeFunctor_map_base, repBaseChange_eq_universalMap_base]
  -- both sides are now the same, since the base of `X.baseChangeFunctor.obj T` is `T.left`
  rfl

/-- The morphism `𝒫_{E/S} ⟶ 𝒫'_{E/S}` of representing schemes over `S` induced by a morphism
`φ : 𝒫 ⟶ 𝒫'` of moduli problems. On points it is `φ` (`homEquiv_comp_mapRep`). -/
noncomputable def mapRep (D : P.RelRepData) (D' : P'.RelRepData) (φ : P ⟶ P') (X : EllObj B) :
    D.rep X ⟶ D'.rep X :=
  (D.representableBy X).homOfNatTrans (D'.representableBy X) (fibreMap φ X)

/-- The morphism `mapRep φ` classifies the image under `φ` of the universal structure. -/
@[simp]
theorem homEquiv_mapRep (φ : P ⟶ P') (X : EllObj B) :
    (D'.representableBy X).homEquiv (mapRep D D' φ X) = φ.app _ (D.universal X) := by
  rw [mapRep, Functor.RepresentableBy.homEquiv_homOfNatTrans, representableBy_homEquiv_id]
  -- `rw` fails here, as the values of `P.fibre X` are those of `P` only by definition of `fibre`
  exact fibreMap_app_apply φ X _ _

/-- Composing with `mapRep φ` applies `φ` to the structure classified by a point. -/
@[simp]
theorem homEquiv_comp_mapRep (φ : P ⟶ P') (X : EllObj B) {T : Over X.base} (t : T ⟶ D.rep X) :
    (D'.representableBy X).homEquiv (t ≫ mapRep D D' φ X) =
      φ.app (op (X.baseChangeFunctor.obj T)) ((D.representableBy X).homEquiv t) := by
  rw [mapRep, Functor.RepresentableBy.homEquiv_comp_homOfNatTrans]
  -- `rw` fails here, as the values of `P.fibre X` are those of `P` only by definition of `fibre`
  exact fibreMap_app_apply φ X _ _

/-- Base change along `mapRep φ` pulls the universal `𝒫'`-structure back to the image under `φ` of
the universal `𝒫`-structure. -/
theorem map_baseChangeFunctor_map_mapRep (φ : P ⟶ P') (X : EllObj B) :
    P'.map (X.baseChangeFunctor.map (mapRep D D' φ X)).op (D'.universal X) =
      φ.app _ (D.universal X) := by
  rw [map_baseChangeFunctor_map_universal, homEquiv_mapRep]

/-- The identity of `𝒫` induces the identity of the representing schemes. -/
@[simp]
theorem mapRep_id (X : EllObj B) : mapRep D D (𝟙 P) X = 𝟙 _ := by
  rw [mapRep, fibreMap_id, Functor.RepresentableBy.homOfNatTrans_id]

/-- The morphisms of representing schemes induced by `φ` and `ψ` compose to the one induced by
`φ ≫ ψ`. -/
@[reassoc (attr := simp)]
theorem mapRep_comp_mapRep (φ : P ⟶ P') (ψ : P' ⟶ P'') (X : EllObj B) :
    mapRep D D' φ X ≫ mapRep D' D'' ψ X = mapRep D D'' (φ ≫ ψ) X := by
  rw [mapRep, mapRep, mapRep, fibreMap_comp, Functor.RepresentableBy.homOfNatTrans_comp]

/-- The arrow classifying `α`, followed by the base change along `mapRep φ`, classifies `φ α`. -/
theorem classify_comp_baseChangeFunctor_map_mapRep (φ : P ⟶ P') (g : Z ⟶ X) (α : P.obj (op Z)) :
    D.classify g α ≫ X.baseChangeFunctor.map (mapRep D D' φ X) = D'.classify g (φ.app _ α) :=
  D'.hom_ext_universal (by simp) (by
    rw [op_comp, Functor.map_comp_apply, map_baseChangeFunctor_map_mapRep,
      ← NatTrans.naturality_apply, map_classify_universal, map_classify_universal])

/-- The arrows `universalMap f` between the base changes to the representing schemes are compatible
with the morphisms of representing schemes induced by a morphism of moduli problems. -/
@[reassoc]
theorem universalMap_comp_baseChangeFunctor_map_mapRep (φ : P ⟶ P') (f : X ⟶ Y) :
    D.universalMap f ≫ Y.baseChangeFunctor.map (mapRep D D' φ Y) =
      X.baseChangeFunctor.map (mapRep D D' φ X) ≫ D'.universalMap f :=
  D'.hom_ext_universal (by simp) (by
    simp only [op_comp, Functor.map_comp_apply, map_baseChangeFunctor_map_mapRep,
      map_universalMap_universal, ← NatTrans.naturality_apply])

/-- The morphisms of representing schemes induced by a morphism of moduli problems are compatible
with those induced by arrows of `Ell/B`. -/
@[reassoc (attr := simp)]
theorem repBaseChange_mapRep_left (φ : P ⟶ P') (f : X ⟶ Y) :
    D.repBaseChange f ≫ (mapRep D D' φ Y).left = (mapRep D D' φ X).left ≫ D'.repBaseChange f := by
  rw [← universalMap_comp_map_base, universalMap_comp_baseChangeFunctor_map_mapRep,
    map_comp_universalMap_base]

/-- **The morphisms of representing schemes induced by a morphism of moduli problems commute with
base change**: for an arrow `f : (E'/S') ⟶ (E/S)` of `Ell/B`, the morphism `𝒫_{E'/S'} ⟶ 𝒫'_{E'/S'}`
is the base change of `𝒫_{E/S} ⟶ 𝒫'_{E/S}` along `𝒫'_{E'/S'} ⟶ 𝒫'_{E/S}`. -/
theorem isPullback_mapRep_left (φ : P ⟶ P') (f : X ⟶ Y) :
    IsPullback (D.repBaseChange f) (mapRep D D' φ X).left (mapRep D D' φ Y).left
      (D'.repBaseChange f) :=
  .of_bot (by simpa using D.isPullback f) (repBaseChange_mapRep_left φ f) (D'.isPullback f)

/-- **Properties of the morphisms `𝒫_{E/S} ⟶ 𝒫'_{E/S}` are detected by a rigidifier.** Let `𝒬` be a
moduli problem represented by `U`, with representing morphisms `𝒬_{E/S} ⟶ S` in `W'`. A property `W`
of morphisms of schemes which is stable under base change and descends along `W'` holds for all the
morphisms induced by `φ : 𝒫 ⟶ 𝒫'` as soon as it holds for `𝒫_U ⟶ 𝒫'_U`. -/
theorem forall_mapRep_left_iff_of_representableBy {W W' : MorphismProperty Scheme.{u}}
    [W.IsStableUnderBaseChange] [W'.IsStableUnderBaseChange] [W.DescendsAlong W'] (φ : P ⟶ P')
    {U : EllObj B} (R : P''.RepresentableBy U) (hQ : D''.HasProperty W') :
    (∀ X, W (mapRep D D' φ X).left) ↔ W (mapRep D D' φ U).left := by
  refine ⟨fun h ↦ h U, fun h X ↦ ?_⟩
  have sq {Y Z : EllObj B} (f : Y ⟶ Z) := (isPullback_mapRep_left (D := D) (D' := D') φ f).flip
  -- the universal `𝒬`-structure gives an arrow to `U` from the base change of `X` to `𝒬_X`
  refine MorphismProperty.of_isPullback_of_descendsAlong (Q := W')
    (sq (X.baseChangeFunctorHom (D''.rep X))) (W'.of_isPullback (D'.isPullback _).flip ?_)
    (W.of_isPullback (sq (R.homEquiv.symm (D''.universal X))).flip h)
  rw [EllObj.baseChangeFunctorHom_base]
  exact D''.hasProperty_iff.mp hQ X

/-- An isomorphism of moduli problems induces isomorphisms of representing schemes. -/
instance isIso_mapRep (φ : P ⟶ P') [IsIso φ] (X : EllObj B) : IsIso (mapRep D D' φ X) :=
  ⟨mapRep D' D (inv φ) X, by simp, by simp⟩

/-- A morphism of relatively representable moduli problems is determined by the morphisms of
representing schemes which it induces. -/
theorem hom_ext_mapRep {φ ψ : P ⟶ P'} (h : ∀ X, mapRep D D' φ X = mapRep D D' ψ X) : φ = ψ := by
  ext X α
  obtain ⟨X⟩ := X
  have key (χ : P ⟶ P') : χ.app (op X) α = P'.map (D.classify (𝟙 X) α ≫
      X.baseChangeFunctor.map (mapRep D D' χ X)).op (D'.universal X) := by
    rw [classify_comp_baseChangeFunctor_map_mapRep, map_classify_universal]
  exact (key φ).trans ((by rw [h]) : _ = _) |>.trans (key ψ).symm

/-- A compatible family of morphisms of representing schemes is compatible with the arrows
`universalMap`. -/
private theorem universalMap_baseChangeFunctor_map (η : ∀ X, D.rep X ⟶ D'.rep X)
    (hη : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y),
      D.repBaseChange f ≫ (η Y).left = (η X).left ≫ D'.repBaseChange f) (f : X ⟶ Y) :
    D.universalMap f ≫ Y.baseChangeFunctor.map (η Y) =
      X.baseChangeFunctor.map (η X) ≫ D'.universalMap f :=
  EllObj.hom_ext_of_comp (Y.baseChangeFunctorHom _) (by simp) <| by
    rw [universalMap_comp_map_base, hη f, map_comp_universalMap_base]

/-- The **morphism of moduli problems given by morphisms of representing schemes**: a family of
morphisms `𝒫_{E/S} ⟶ 𝒫'_{E/S}` over `S`, compatible with the morphisms induced by arrows of `Ell/B`,
induces a morphism `𝒫 ⟶ 𝒫'`. It is the unique one inducing the given family (`mapRep_homOfRep`,
`hom_ext_mapRep`). -/
noncomputable def homOfRep (D : P.RelRepData) (D' : P'.RelRepData)
    (η : ∀ X, D.rep X ⟶ D'.rep X)
    (hη : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y),
      D.repBaseChange f ≫ (η Y).left = (η X).left ≫ D'.repBaseChange f) : P ⟶ P' where
  app X := TypeCat.ofHom fun α ↦ P'.map (D.classify (𝟙 X.unop) α ≫
    X.unop.baseChangeFunctor.map (η X.unop)).op (D'.universal X.unop)
  naturality X Y f := by
    ext α
    have h : f.unop ≫ D.classify (𝟙 X.unop) α ≫ X.unop.baseChangeFunctor.map (η X.unop) =
        (D.classify (𝟙 Y.unop) (P.map f α) ≫ Y.unop.baseChangeFunctor.map (η Y.unop)) ≫
          D'.universalMap f.unop := by
      rw [Category.assoc, ← universalMap_baseChangeFunctor_map η hη,
        classify_comp_universalMap_assoc,
        ← Category.assoc, comp_classify, Category.id_comp, Category.comp_id, Quiver.Hom.op_unop]
    have := congrArg (fun a ↦ P'.map a.op (D'.universal X.unop)) h
    simp only [op_comp, Functor.map_comp_apply, map_universalMap_universal, Quiver.Hom.op_unop]
      at this
    simpa using this.symm

/-- The value of `homOfRep` at a structure `α` on `X`: classify `α`, map the point of `𝒫_{E/S}` so
obtained to `𝒫'_{E/S}`, and pull back the universal `𝒫'`-structure. -/
theorem homOfRep_app (η : ∀ X, D.rep X ⟶ D'.rep X)
    (hη : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y),
      D.repBaseChange f ≫ (η Y).left = (η X).left ≫ D'.repBaseChange f) (α : P.obj (op X)) :
    (homOfRep D D' η hη).app (op X) α =
      P'.map (D.classify (𝟙 X) α ≫ X.baseChangeFunctor.map (η X)).op (D'.universal X) :=
  (rfl)

/-- The morphism of moduli problems given by a family `η` induces `η` on representing schemes. -/
@[simp]
theorem mapRep_homOfRep (η : ∀ X, D.rep X ⟶ D'.rep X)
    (hη : ∀ ⦃X Y : EllObj B⦄ (f : X ⟶ Y),
      D.repBaseChange f ≫ (η Y).left = (η X).left ≫ D'.repBaseChange f) (X : EllObj B) :
    mapRep D D' (homOfRep D D' η hη) X = η X := by
  refine (D'.representableBy X).homEquiv.injective ?_
  let p := X.baseChangeFunctorHom (D.rep X)
  have h : (D.classify (𝟙 _) (D.universal X) ≫ (EllObj.baseChangeFunctor _).map (η _)) ≫
      D'.universalMap p = X.baseChangeFunctor.map (η X) := by
    rw [Category.assoc, ← universalMap_baseChangeFunctor_map η hη, classify_comp_universalMap_assoc,
      Category.id_comp, show D.classify p (D.universal X) = 𝟙 _ from
        D.hom_ext_universal (by simp [p]) (by simp), Category.id_comp]
  rw [homEquiv_mapRep, homOfRep_app, ← map_baseChangeFunctor_map_universal, ← h]
  simp only [op_comp, Functor.map_comp_apply, map_universalMap_universal]
  -- both sides are now the same, up to the types of values of the fibre, which are those of the
  -- moduli problem by definition of `fibre`
  rfl

/-- A morphism of moduli problems is the one given by the morphisms of representing schemes which it
induces. -/
@[simp]
theorem homOfRep_mapRep (φ : P ⟶ P') :
    homOfRep D D' (mapRep D D' φ) (fun _ _ f ↦ repBaseChange_mapRep_left φ f) = φ :=
  hom_ext_mapRep (D := D) (D' := D') fun X ↦ mapRep_homOfRep _ _ X

/-! ### Classifying points -/

/-- The **classifying point** of a `𝒫`-structure `α` on `Z` along an arrow `g : Z ⟶ X`: the point of
the representing scheme `𝒫_{E/S}` over `X = (E/S)`, with values in the base of `Z`, which underlies
the arrow `classify g α`. -/
noncomputable def classifyingPoint (D : P.RelRepData) (g : Z ⟶ X) (α : P.obj (op Z)) :
    Z.base ⟶ (D.rep X).left :=
  (D.classify g α).base

variable (D)

/-- The classifying point is the morphism of bases of the classifying arrow. -/
@[simp]
theorem classify_base (g : Z ⟶ X) (α : P.obj (op Z)) :
    (D.classify g α).base = D.classifyingPoint g α :=
  (rfl)

/-- The classifying point along `g` lies over the morphism of bases of `g`. -/
@[reassoc (attr := simp)]
theorem classifyingPoint_comp_hom (g : Z ⟶ X) (α : P.obj (op Z)) :
    D.classifyingPoint g α ≫ (D.rep X).hom = g.base := by
  have h := congrArg EllObj.Hom.base (D.classify_comp_baseChangeFunctorHom g α)
  rw [EllObj.comp_base, EllObj.baseChangeFunctorHom_base] at h
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  exact h

/-- Classifying points are natural in the curve: the pull-back of `α` along `k` is classified by the
morphism of bases of `k` followed by the classifying point of `α`. -/
@[simp]
theorem classifyingPoint_comp {W : EllObj B} (k : W ⟶ Z) (g : Z ⟶ X) (α : P.obj (op Z)) :
    D.classifyingPoint (k ≫ g) (P.map k.op α) = k.base ≫ D.classifyingPoint g α := by
  rw [← classify_base, ← comp_classify, EllObj.comp_base, classify_base]
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  rfl

/-- The classifying point along `g ≫ f` is the image of the classifying point along `g` under the
morphism of representing schemes induced by `f`. -/
@[reassoc (attr := simp)]
theorem classifyingPoint_comp_repBaseChange (g : Z ⟶ X) (α : P.obj (op Z)) (f : X ⟶ Y) :
    D.classifyingPoint g α ≫ D.repBaseChange f = D.classifyingPoint (g ≫ f) α := by
  rw [← classify_base, ← classify_base, ← classify_comp_universalMap, EllObj.comp_base,
    repBaseChange_eq_universalMap_base]
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  rfl

/-- The universal structure is classified by the identity. -/
@[simp]
theorem classifyingPoint_universal (X : EllObj B) :
    D.classifyingPoint (X.baseChangeFunctorHom (D.rep X)) (D.universal X) = 𝟙 (D.rep X).left := by
  rw [← classify_base, show D.classify _ (D.universal X) = 𝟙 _ from
    D.hom_ext_universal (by simp) (by simp)]
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  exact EllObj.id_base _

/-- The point of `𝒫_{E/S}` corresponding to a structure under `representableBy` is its classifying
point. -/
@[simp]
theorem classifyingPoint_homEquiv {T : Over X.base} (t : T ⟶ D.rep X) :
    D.classifyingPoint (X.baseChangeFunctorHom T) ((D.representableBy X).homEquiv t) = t.left := by
  rw [← map_baseChangeFunctor_map_universal, ← EllObj.baseChangeFunctor_map_baseChangeFunctorHom t,
    classifyingPoint_comp, classifyingPoint_universal, EllObj.baseChangeFunctor_map_base]
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  exact Category.comp_id _

/-- A structure is determined by its classifying point along an arrow. -/
@[simp]
theorem classifyingPoint_inj (g : Z ⟶ X) {α β : P.obj (op Z)} :
    D.classifyingPoint g α = D.classifyingPoint g β ↔ α = β := by
  refine ⟨fun h ↦ ?_, congrArg _⟩
  have : D.classify g α = D.classify g β :=
    EllObj.hom_ext_of_comp (X.baseChangeFunctorHom _) (by simp)
      ((D.classify_base g α).trans (h.trans (D.classify_base g β).symm))
  rw [← D.map_classify_universal g α, this, map_classify_universal]

/-- The morphism of representing schemes induced by `φ` sends the classifying point of `α` to the
classifying point of `φ α`. -/
@[reassoc (attr := simp)]
theorem classifyingPoint_comp_mapRep_left (D' : P'.RelRepData) (φ : P ⟶ P') (g : Z ⟶ X)
    (α : P.obj (op Z)) :
    D.classifyingPoint g α ≫ (mapRep D D' φ X).left = D'.classifyingPoint g (φ.app _ α) := by
  rw [← classify_base, ← classify_base, ← classify_comp_baseChangeFunctor_map_mapRep (D := D),
    EllObj.comp_base, EllObj.baseChangeFunctor_map_base]
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  rfl

variable {D}

/-! ### Actions -/

/-- The action of `H` on the representing scheme `𝒫_{E/S}` by automorphisms over `S`, induced by an
action of `H` on the moduli problem `𝒫`. -/
noncomputable def repAction (D : P.RelRepData) {H : Type*} [Monoid H] (ρ : H →* Aut P)
    (X : EllObj B) : H →* Aut (D.rep X) :=
  (D.representableBy X).autMulEquiv.toMonoidHom.comp
    ((((Functor.whiskeringLeft _ _ _).obj X.baseChangeFunctor.op).mapAut P).comp ρ)

/-- An element acts on `𝒫_{E/S}` by the morphism induced by its action on `𝒫`. -/
@[simp]
theorem repAction_asIso_hom {H : Type*} [Monoid H] (ρ : H →* Aut P) (X : EllObj B) (h : H) :
    (D.repAction ρ X h).asIso.hom = mapRep D D (ρ h).asIso.hom X := by
  -- By definition of `repAction`, the element `h` acts by the automorphism attached to `σ`. Its
  -- components are those of `ρ h`, by definition of whiskering, and it is an automorphism of
  -- `P.fibre X` by definition of `fibre`, so that the lemmas on `mapAut` do not rewrite here.
  let σ : Aut (P.fibre X) :=
    ((Functor.whiskeringLeft _ _ _).obj X.baseChangeFunctor.op).mapAut P (ρ h)
  refine (D.representableBy X).homEquiv.injective ?_
  rw [homEquiv_mapRep, ← representableBy_homEquiv_id]
  exact (D.representableBy X).homEquiv_autMulEquiv_hom σ

/-- The inverse of an element acts on `𝒫_{E/S}` by the morphism induced by its inverse on `𝒫`. -/
@[simp]
theorem repAction_asIso_inv {H : Type*} [Monoid H] (ρ : H →* Aut P) (X : EllObj B) (h : H) :
    (D.repAction ρ X h).asIso.inv = mapRep D D (ρ h).asIso.inv X := by
  rw [← cancel_epi (D.repAction ρ X h).asIso.hom, Iso.hom_inv_id, repAction_asIso_hom,
    mapRep_comp_mapRep, Iso.hom_inv_id, mapRep_id]

/-- The action of `H` on the scheme underlying `𝒫_{E/S}` induced by an action of `H` on the moduli
problem `𝒫`: the action `repAction`, forgetting the base. -/
noncomputable def schemeAction (D : P.RelRepData) {H : Type*} [Monoid H] (ρ : H →* Aut P)
    (X : EllObj B) : H →* Aut (D.rep X).left :=
  ((Over.forget X.base).mapAut (D.rep X)).comp (D.repAction ρ X)

-- Not a `simp` lemma, so that lemmas on an action on a scheme, such as the invariance of the
-- projection to its quotient, apply to `schemeAction`.
/-- An element acts on the scheme `𝒫_{E/S}` by the morphism induced by its action on `𝒫`. -/
theorem schemeAction_asIso_hom {H : Type*} [Monoid H] (ρ : H →* Aut P) (X : EllObj B) (h : H) :
    (D.schemeAction ρ X h).asIso.hom = (mapRep D D (ρ h).asIso.hom X).left := by
  rw [schemeAction, MonoidHom.comp_apply, Functor.mapAut_apply_asIso, Functor.mapIso_hom,
    repAction_asIso_hom, Over.forget_map]

/-- The inverse of an element acts on the scheme `𝒫_{E/S}` by the morphism induced by its inverse on
`𝒫`. -/
theorem schemeAction_asIso_inv {H : Type*} [Monoid H] (ρ : H →* Aut P) (X : EllObj B) (h : H) :
    (D.schemeAction ρ X h).asIso.inv = (mapRep D D (ρ h).asIso.inv X).left := by
  rw [schemeAction, MonoidHom.comp_apply, Functor.mapAut_apply_asIso, Functor.mapIso_inv,
    repAction_asIso_inv, Over.forget_map]

variable (D) in
/-- The action on `𝒫_{E/S}` is an action over `S`. -/
@[reassoc (attr := simp)]
theorem schemeAction_asIso_hom_comp_hom {H : Type*} [Monoid H] (ρ : H →* Aut P) (X : EllObj B)
    (h : H) : (D.schemeAction ρ X h).asIso.hom ≫ (D.rep X).hom = (D.rep X).hom := by
  rw [schemeAction_asIso_hom]
  exact Over.w _

/-- If the action of `h` on `𝒫` does not change `φ : 𝒫 ⟶ 𝒫'`, then its action on `𝒫_{E/S}` does not
change the morphism `𝒫_{E/S} ⟶ 𝒫'_{E/S}` induced by `φ`. -/
@[reassoc]
theorem schemeAction_asIso_hom_comp_mapRep_left {H : Type*} [Monoid H] {ρ : H →* Aut P} {h : H}
    {φ : P ⟶ P'} (hφ : (ρ h).asIso.hom ≫ φ = φ) (X : EllObj B) :
    (D.schemeAction ρ X h).asIso.hom ≫ (mapRep D D' φ X).left = (mapRep D D' φ X).left := by
  rw [schemeAction_asIso_hom, ← Over.comp_left, mapRep_comp_mapRep, hφ]

variable (D) in
/-- The morphism `𝒫_{E'/S'} ⟶ 𝒫_{E/S}` induced by an arrow of `Ell/B` is equivariant. -/
@[reassoc]
theorem schemeAction_asIso_hom_comp_repBaseChange {H : Type*} [Monoid H] (ρ : H →* Aut P)
    (h : H) (f : X ⟶ Y) :
    (D.schemeAction ρ X h).asIso.hom ≫ D.repBaseChange f =
      D.repBaseChange f ≫ (D.schemeAction ρ Y h).asIso.hom := by
  rw [schemeAction_asIso_hom, schemeAction_asIso_hom]
  exact (repBaseChange_mapRep_left _ f).symm

section Restrict

variable {B' : Scheme.{u}} (p : B' ⟶ B)

variable (D) in
/-- The universal level structure of the restriction over `X` is the universal level structure of
`𝒫` over the image of `X` in `Ell/B`, transported along `restrictFibreIso`. -/
theorem restrict_universal (X : EllObj B') :
    (D.restrict p).universal X =
      (P.restrictFibreIso p X).inv.app (op _) (D.universal ((EllObj.map p).obj X)) := by
  rw [← representableBy_homEquiv_id, ← representableBy_homEquiv_id, restrict_representableBy]
  exact Functor.RepresentableBy.ofIso_homEquiv_apply _ _ _

/-- The restriction to `Ell/B'` of a morphism `φ` of moduli problems over `Ell/B` induces the same
morphisms of representing schemes as `φ`. -/
@[simp]
theorem mapRep_restrict (φ : P ⟶ P') (X : EllObj B') :
    mapRep (D.restrict p) (D'.restrict p) (Functor.whiskerLeft (EllObj.map p).op φ) X =
      mapRep D D' φ ((EllObj.map p).obj X) := by
  let Y := (EllObj.map p).obj X
  -- The fibres of the restriction of `𝒫` and those of `𝒫` have the values of `𝒫` only by definition
  -- of `restrict` and `fibre`, so the next three equalities are composed, and not rewritten.
  have h₁ : ((D'.restrict p).representableBy X).homEquiv
      (mapRep (D.restrict p) (D'.restrict p) (Functor.whiskerLeft (EllObj.map p).op φ) X) =
        φ.app _ ((D.restrict p).universal X) :=
    homEquiv_mapRep _ X
  have h₂ : φ.app _ ((D.restrict p).universal X) =
      (P'.restrictFibreIso p X).inv.app (op _) (φ.app _ (D.universal Y)) := by
    rw [restrict_universal, restrictFibreIso_inv_app, restrictFibreIso_inv_app]
    exact NatTrans.naturality_apply φ _ _
  have h₃ : (P'.restrictFibreIso p X).inv.app (op _) (φ.app _ (D.universal Y)) =
      ((D'.restrict p).representableBy X).homEquiv (mapRep D D' φ Y) := by
    rw [restrict_representableBy]
    exact ((Functor.RepresentableBy.ofIso_homEquiv_apply (D'.representableBy Y)
      (P'.restrictFibreIso p X).symm _).trans (congrArg _ (homEquiv_mapRep φ Y))).symm
  exact ((D'.restrict p).representableBy X).homEquiv.injective (h₁.trans (h₂.trans h₃))

/-- The action on the restriction of `𝒫` to `Ell/B'` induced by an action on `𝒫` induces the same
action on representing schemes. -/
@[simp]
theorem schemeAction_restrict {H : Type*} [Monoid H] (ρ : H →* Aut P) (X : EllObj B') :
    (D.restrict p).schemeAction (restrictAction p ρ) X =
      D.schemeAction ρ ((EllObj.map p).obj X) := by
  ext1 h
  refine Aut.ext_asIso_hom ?_
  rw [schemeAction_asIso_hom, restrictAction_asIso_hom, mapRep_restrict]
  -- `(D.restrict p).rep X` is `D.rep ((EllObj.map p).obj X)` by definition (`restrict_rep`)
  exact (schemeAction_asIso_hom ρ _ h).symm

end Restrict

end RelRepData

/-- A free action on a moduli problem induces actions with **trivial inertia groups** on its
representing schemes: an element of the inertia group of a point `x` of `𝒫_{E/S}` fixes the
`𝒫`-structure over the residue field of `x` which `x` classifies. -/
theorem ActsFreely.inertia_schemeAction_eq_bot {H : Type*} [Group H] {ρ : H →* Aut P}
    (hρ : ActsFreely ρ) (D : P.RelRepData) (X : EllObj B) (x : (D.rep X).left) :
    inertia (D.schemeAction ρ X) x = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun h hh ↦ ?_
  rw [mem_inertia, RelRepData.schemeAction_asIso_hom] at hh
  let t : Over.mk ((D.rep X).left.fromSpecResidueField x ≫ (D.rep X).hom) ⟶ D.rep X :=
    Over.homMk ((D.rep X).left.fromSpecResidueField x)
  have ht : t ≫ D.mapRep D (ρ h).asIso.hom X = t := Over.OverMorphism.ext hh
  refine actsFreely_iff.mp hρ (X := X.baseChangeFunctor.obj (Over.mk _)) ?_ h
    ((D.representableBy X).homEquiv t) ?_
  · simp only [EllObj.baseChangeFunctor_obj_base, Over.mk_left]
    infer_instance
  · rw [← RelRepData.homEquiv_comp_mapRep, ht]

end TauCeti.AlgebraicGeometry.ModuliProblem
