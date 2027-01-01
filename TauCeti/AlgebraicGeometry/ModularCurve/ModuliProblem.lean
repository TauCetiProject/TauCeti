/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import TauCeti.AlgebraicGeometry.ModularCurve.Ell
import Mathlib.CategoryTheory.RepresentedBy
import TauCeti.CategoryTheory.Yoneda

/-!
# Moduli problems over `Ell/B`

Following Katz and Mazur, a **moduli problem** over the category `Ell/B` of elliptic curves over
`B`-schemes is a contravariant functor `𝒫` from `Ell/B` to types: it assigns to an elliptic curve
`E` over a `B`-scheme `S` a type `𝒫(E/S)` of "level structures" on `E`, and to every cartesian
arrow `(E'/S') ⟶ (E/S)` a pull-back map `𝒫(E/S) ⟶ 𝒫(E'/S')`.

For an object `X = (E/S)` of `Ell/B`, the **fibre** `𝒫.fibre X` is the functor `T ↦ 𝒫(E_T/T)` on
schemes over `S`. The problem `𝒫` is **relatively representable** when every fibre is
representable by a scheme `𝒫_{E/S}` over `S`; `ModuliProblem.RelRepData` packages a choice of these
representing schemes. This is the notion all later constructions of moduli schemes are phrased in:
a relatively representable problem is *affine*, *finite*, *flat*, *étale*, … over `Ell/B` when
every representing morphism `𝒫_{E/S} ⟶ S` is (`RelRepData.HasProperty`).

Relative representability is a condition on each elliptic curve separately: unlike Mathlib's
`CategoryTheory.Functor.relativelyRepresentable`, whose representing objects lie in the source
category of a fixed functor, the representing objects here are schemes over the varying bases `S`.
Because every arrow of `Ell/B` is cartesian, these representing schemes are automatically
compatible with base change (`RelRepData.isPullback`), so any base-change-stable property of the
representing morphisms propagates along arrows of `Ell/B` (`RelRepData.rep_mem_of_hom`), and
`RelRepData.HasProperty` does not depend on the choice of representing schemes
(`RelRepData.hasProperty_congr`).

The trivial problem `[Γ(1)]` is the terminal presheaf `𝟙_`, relatively represented by the
identities of the bases (`RelRepData.tensorUnit`); every problem with exactly one level structure
on each object is isomorphic to it (`ModuliProblem.isoTensorUnitOfUnique`). The simultaneous
problem `(𝒫, 𝒬)` is the product presheaf `𝒫 ⊗ 𝒬`, relatively represented by the fibre products
`𝒫_{E/S} ×_S 𝒬_{E/S}` (`RelRepData.tensor`).

A moduli problem is **rigid** when no automorphism of an elliptic curve `E/S` other than the
identity fixes a level structure on `E/S` (`ModuliProblem.IsRigid`). Rigidity passes to every
problem with a morphism to a rigid one (`IsRigid.of_hom`), in particular to simultaneous problems,
and every problem representable by an object of `Ell/B` is rigid (`isRigid_of_representableBy`).

An action of a group `H` on `𝒫` is **free** (`ModuliProblem.ActsFreely`) when a `𝒫`-structure on an
elliptic curve over a nonempty base is fixed only by the identity of `H`. The restriction to
nonempty bases is necessary: over the empty base a moduli problem such as the full level problem
`[Γ(N)]` has exactly one structure, which every element fixes. Freeness passes to the restriction
along an injective homomorphism (`ActsFreely.comp`), and to every problem with an equivariant
morphism to one on which `H` acts freely (`ActsFreely.of_hom`). The action is **transitive on
geometric points** (`ModuliProblem.ActsTransitivelyOnGeometricPoints`) when any two `𝒫`-structures
on an elliptic curve over an algebraically closed field are related by an element of `H`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem B`: moduli problems over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.fibre`: the functor `T ↦ 𝒫(E_T/T)` on schemes over the
  base of `E`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData`: relative-representability data.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.universal`: the universal level structure
  over the representing scheme `𝒫_{E/S}`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.repBaseChange`: the morphism of representing
  schemes `𝒫_{E'/S'} ⟶ 𝒫_{E/S}` induced by an arrow `(E'/S') ⟶ (E/S)` of `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.HasProperty`: a property of morphisms of
  schemes holds for every representing morphism.
* `TauCeti.AlgebraicGeometry.ModuliProblem.representableByBaseChange`: a criterion for a problem
  with a morphism to a representable problem to be represented by a base change of the representing
  object.
* `TauCeti.AlgebraicGeometry.ModuliProblem.IsRigid`: rigidity.
* `TauCeti.AlgebraicGeometry.ModuliProblem.ActsFreely ρ`: the action `ρ` of a group on a moduli
  problem is free.
* `TauCeti.AlgebraicGeometry.ModuliProblem.ActsTransitivelyOnGeometricPoints ρ`: the action `ρ` is
  transitive on the level structures on every elliptic curve over an algebraically closed field.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isoTensorUnitOfUnique`: a moduli problem with exactly
  one level structure on every object is the trivial problem `[Γ(1)]`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.isPullback`: for an arrow `(E'/S') ⟶ (E/S)`
  of `Ell/B`, `𝒫_{E'/S'}` is the base change of `𝒫_{E/S}` along `S' ⟶ S`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.hasProperty_iff_of_representableBy`: a
  property which descends along the representing morphisms of a representable problem holds over
  `Ell/B` as soon as it holds over the representing object.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.hasProperty_surjective_iff`: a relatively
  representable problem is surjective over `Ell/B` exactly when every point of the base of every
  object lies under a scheme over which the base-changed curve carries a level structure.
* `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.tensor` and
  `TauCeti.AlgebraicGeometry.ModuliProblem.RelRepData.HasProperty.tensor`: the simultaneous
  problem of two relatively representable problems is relatively representable, and inherits every
  property stable under base change and composition.
* `TauCeti.AlgebraicGeometry.ModuliProblem.isRigid_of_representableBy`: a representable moduli
  problem is rigid.
* `TauCeti.AlgebraicGeometry.ModuliProblem.homEquiv_symm_base_eq_iff`: morphisms to the base of a
  representing object classify level structures up to isomorphism.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Chapter 4, and Appendix A.4.1.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- A **moduli problem** over `Ell/B`: a contravariant functor from the category `Ell/B` of
elliptic curves over `B`-schemes to types. Its values lie in `Type (u + 1)`, one universe above the
schemes, so that level structures may carry scheme-valued data such as subgroup schemes. -/
abbrev ModuliProblem (B : Scheme.{u}) := (EllObj B)ᵒᵖ ⥤ Type (u + 1)

namespace ModuliProblem

variable {B : Scheme.{u}} (P Q : ModuliProblem B) {X Y : EllObj B}

/-- The **fibre** of a moduli problem `𝒫` over an object `X = (E/S)` of `Ell/B`: the functor
`T ↦ 𝒫(E_T/T)` on schemes over `S`, where `E_T` is the base change of `E` along `T ⟶ S`. -/
@[expose, simps!]
noncomputable def fibre (X : EllObj B) : (Over X.base)ᵒᵖ ⥤ Type (u + 1) :=
  X.baseChangeFunctor.op ⋙ P

section FibreMap

variable {P Q} {R : ModuliProblem B}

/-- The morphism of fibres over `X = (E/S)` induced by a morphism `φ : 𝒫 ⟶ 𝒬` of moduli problems. On
`𝒫(E_T/T)` it is `φ`. -/
-- This is `Functor.whiskerLeft`, but with the fibres as source and target. The two agree only by
-- unfolding `fibre`, so lemmas on representations of the fibres do not rewrite with the latter.
noncomputable def fibreMap (φ : P ⟶ Q) (X : EllObj B) : P.fibre X ⟶ Q.fibre X :=
  Functor.whiskerLeft X.baseChangeFunctor.op φ

@[simp]
theorem fibreMap_app (φ : P ⟶ Q) (X : EllObj B) (T : Over X.base) :
    (fibreMap φ X).app (op T) = φ.app (op (X.baseChangeFunctor.obj T)) :=
  (rfl)

/-- On a structure `α ∈ 𝒫(E_T/T)`, the morphism of fibres induced by `φ` is `φ`. -/
theorem fibreMap_app_apply (φ : P ⟶ Q) (X : EllObj B) (T : Over X.base)
    (α : P.obj (op (X.baseChangeFunctor.obj T))) :
    (fibreMap φ X).app (op T) α = φ.app (op (X.baseChangeFunctor.obj T)) α :=
  (rfl)

/-- The identity induces the identity of the fibres. -/
@[simp]
theorem fibreMap_id (X : EllObj B) : fibreMap (𝟙 P) X = 𝟙 (P.fibre X) :=
  (rfl)

/-- The morphism of fibres induced by a composite is the composite. -/
@[simp, reassoc]
theorem fibreMap_comp (φ : P ⟶ Q) (ψ : Q ⟶ R) (X : EllObj B) :
    fibreMap (φ ≫ ψ) X = fibreMap φ X ≫ fibreMap ψ X :=
  (rfl)

end FibreMap

/-- **Base change of fibres along an arrow of `Ell/B`.** For an arrow `f : X ⟶ Y` of `Ell/B`
over `f.base : S' ⟶ S`, the fibre of `𝒫` over `X` is the fibre of `𝒫` over `Y` restricted to
schemes over `S'`, through `EllObj.baseChangeFunctorIso`. -/
noncomputable def fibreIso (f : X ⟶ Y) : P.fibre X ≅ (Over.map f.base).op ⋙ P.fibre Y :=
  Functor.isoWhiskerRight (NatIso.op (EllObj.baseChangeFunctorIso f)).symm P

@[simp]
theorem fibreIso_hom_app (f : X ⟶ Y) (T : (Over X.base)ᵒᵖ) :
    (P.fibreIso f).hom.app T = P.map ((EllObj.baseChangeFunctorIso f).inv.app T.unop).op :=
  (rfl)

/-- **A moduli problem with exactly one level structure on every object is trivial**: if `𝒫(E/S)`
has exactly one element for every object `(E/S)` of `Ell/B`, then `𝒫` is the trivial moduli
problem `[Γ(1)]`, the terminal presheaf `𝟙_`. -/
noncomputable def isoTensorUnitOfUnique [∀ X, Unique (P.obj X)] : P ≅ 𝟙_ (ModuliProblem B) where
  hom := toUnit _
  inv :=
    { app X := TypeCat.ofHom fun _ ↦ default
      naturality _ _ _ := by ext; exact Subsingleton.elim _ _ }
  hom_inv_id := by ext; exact Subsingleton.elim _ _
  inv_hom_id := toUnit_unique _ _

/-- **Relative-representability data** for a moduli problem `𝒫` (Katz–Mazur 4.2): for every
object `X = (E/S)` of `Ell/B`, a scheme `rep X = 𝒫_{E/S}` over `S` representing the fibre
`T ↦ 𝒫(E_T/T)`. -/
structure RelRepData where
  /-- The representing scheme `𝒫_{E/S}` over the base `S` of `X = (E/S)`. -/
  rep (X : EllObj B) : Over X.base
  /-- The scheme `rep X` represents the fibre of the problem over `X`. -/
  representableBy (X : EllObj B) : (P.fibre X).RepresentableBy (rep X)

namespace RelRepData

variable {P Q} (D : P.RelRepData)

/-- The **universal level structure** of a relatively representable moduli problem `𝒫` over an
object `X = (E/S)` of `Ell/B`: the `𝒫`-structure on the base change of `E` to the representing
scheme `𝒫_{E/S}` which corresponds to the identity of `𝒫_{E/S}`. Every level structure on a base
change of `E` is pulled back from it (`Functor.RepresentableBy.homEquiv_eq` together with
`RelRepData.representableBy_homEquiv_id`). -/
noncomputable def universal (X : EllObj B) : P.obj (op (X.baseChangeFunctor.obj (D.rep X))) :=
  (D.representableBy X).homEquiv (𝟙 (D.rep X))

/-- The universal level structure corresponds to the identity of the representing scheme. -/
theorem representableBy_homEquiv_id (X : EllObj B) :
    (D.representableBy X).homEquiv (𝟙 (D.rep X)) = D.universal X :=
  (rfl)

/-- Base change along `t : T ⟶ D.rep X` pulls the universal structure back to the structure
classified by `t`. -/
theorem map_baseChangeFunctor_map_universal {T : Over X.base} (t : T ⟶ D.rep X) :
    P.map (X.baseChangeFunctor.map t).op (D.universal X) = (D.representableBy X).homEquiv t := by
  rw [(D.representableBy X).homEquiv_eq, representableBy_homEquiv_id, fibre_map]
  -- both sides are now the same, up to the types of values of the fibre, which are those of the
  -- moduli problem by definition of `fibre`
  rfl

/-- Along an arrow `f : X ⟶ Y` of `Ell/B`, the base change of the representing scheme over `Y`
along `f.base` represents the fibre of the problem over `X`. -/
noncomputable def representableByPullback (f : X ⟶ Y) :
    (P.fibre X).RepresentableBy ((Over.pullback f.base).obj (D.rep Y)) :=
  Functor.RepresentableBy.ofIso
    { homEquiv := ((Over.mapPullbackAdj f.base).homEquiv _ _).symm.trans
        (D.representableBy Y).homEquiv
      homEquiv_comp g h := by
        simp [Adjunction.homEquiv_naturality_left_symm, (D.representableBy Y).homEquiv_comp] }
    (P.fibreIso f).symm

/-- The level structure classified by a morphism `t` to the base change of the representing scheme
over `Y` along `f.base`: it is the level structure classified by the morphism to the representing
scheme over `Y` adjoint to `t`, transported along `EllObj.baseChangeFunctorIso f`. -/
theorem representableByPullback_homEquiv (f : X ⟶ Y) {T : Over X.base}
    (t : T ⟶ (Over.pullback f.base).obj (D.rep Y)) :
    (D.representableByPullback f).homEquiv t =
      P.map ((EllObj.baseChangeFunctorIso f).hom.app T).op
        ((D.representableBy Y).homEquiv (((Over.mapPullbackAdj f.base).homEquiv _ _).symm t)) :=
  (rfl)

/-- **Representing schemes commute with base change.** For an arrow `f : X ⟶ Y` of `Ell/B`, the
representing scheme over `X` is the base change of the representing scheme over `Y` along
`f.base`. -/
noncomputable def repIsoPullback (f : X ⟶ Y) : D.rep X ≅ (Over.pullback f.base).obj (D.rep Y) :=
  (D.representableBy X).uniqueUpToIso (D.representableByPullback f)

/-- The identification of the representing scheme over `X` with the base change of the one over `Y`
classifies the universal level structure over `X`. -/
theorem representableByPullback_homEquiv_repIsoPullback_hom (f : X ⟶ Y) :
    (D.representableByPullback f).homEquiv (D.repIsoPullback f).hom = D.universal X :=
  (D.representableBy X).homEquiv_uniqueUpToIso_hom (D.representableByPullback f)

/-- The morphism of representing schemes `𝒫_{E'/S'} ⟶ 𝒫_{E/S}` induced by an arrow
`f : (E'/S') ⟶ (E/S)` of `Ell/B`: the projection of the base change of `𝒫_{E/S}` along `f.base`. -/
noncomputable def repBaseChange (f : X ⟶ Y) : (D.rep X).left ⟶ (D.rep Y).left :=
  (D.repIsoPullback f).hom.left ≫ pullback.fst (D.rep Y).hom f.base

/-- The morphism `repBaseChange f` is the identification `repIsoPullback f` with the base change
along `f.base`, followed by the projection. -/
theorem repBaseChange_def (f : X ⟶ Y) :
    D.repBaseChange f = (D.repIsoPullback f).hom.left ≫ pullback.fst (D.rep Y).hom f.base :=
  (rfl)

/-- **Representing schemes commute with base change**, as a pullback square: for an arrow
`f : (E'/S') ⟶ (E/S)` of `Ell/B`, the square formed by `𝒫_{E'/S'} ⟶ 𝒫_{E/S}`, the two representing
morphisms and `f.base : S' ⟶ S` is cartesian. -/
theorem isPullback (f : X ⟶ Y) :
    IsPullback (D.repBaseChange f) (D.rep X).hom (D.rep Y).hom f.base := by
  have h : (D.repIsoPullback f).hom.left ≫ pullback.snd (D.rep Y).hom f.base = (D.rep X).hom :=
    Over.w (D.repIsoPullback f).hom
  refine .of_iso_pullback ⟨?_⟩ ((Over.forget _).mapIso (D.repIsoPullback f)) rfl h
  rw [repBaseChange_def, Category.assoc, pullback.condition, ← h, Category.assoc]

/-- The morphism of representing schemes induced by an arrow `f` of `Ell/B` lies over the morphism
of bases of `f`. -/
@[reassoc (attr := simp)]
theorem repBaseChange_comp_hom (f : X ⟶ Y) :
    D.repBaseChange f ≫ (D.rep Y).hom = (D.rep X).hom ≫ f.base :=
  (D.isPullback f).w

/-- A property of morphisms of schemes which is stable under base change propagates from the
representing morphism over `Y` to the representing morphism over `X`, along any arrow
`X ⟶ Y` of `Ell/B`. -/
theorem rep_mem_of_hom {W : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
    (f : X ⟶ Y) (h : W (D.rep Y).hom) : W (D.rep X).hom :=
  W.of_isPullback (D.isPullback f) h

/-- A relatively representable moduli problem **has the property** `W` of morphisms of schemes
over `Ell/B` (for instance is affine, finite, flat or étale over `Ell/B`) when every representing
morphism `𝒫_{E/S} ⟶ S` has `W`. -/
def HasProperty (W : MorphismProperty Scheme.{u}) : Prop :=
  ∀ X : EllObj B, W (D.rep X).hom

/-- The defining condition of `RelRepData.HasProperty`: every representing morphism has `W`. -/
theorem hasProperty_iff {W : MorphismProperty Scheme.{u}} :
    D.HasProperty W ↔ ∀ X : EllObj B, W (D.rep X).hom :=
  Iff.rfl

variable {D} in
/-- A property of morphisms implied by one which `𝒫` has over `Ell/B` is also one which `𝒫` has. -/
theorem HasProperty.mono {W W' : MorphismProperty Scheme.{u}} (h : D.HasProperty W) (hW : W ≤ W') :
    D.HasProperty W' :=
  fun X ↦ hW _ (h X)

variable {D} in
/-- If `𝒫` has two properties of morphisms over `Ell/B`, it has their conjunction. -/
theorem HasProperty.inf {W W' : MorphismProperty Scheme.{u}} (h : D.HasProperty W)
    (h' : D.HasProperty W') : D.HasProperty (W ⊓ W') :=
  fun X ↦ ⟨h X, h' X⟩

/-- **Properties over `Ell/B` are detected by a rigidifier.** Let `𝒬` be a moduli problem
represented by `U`, with representing morphisms `𝒬_{E/S} ⟶ S` in `W'`. A property `W` of morphisms
of schemes which is stable under base change and descends along `W'` holds for `𝒫` over `Ell/B` as
soon as it holds for the one representing morphism `𝒫_U ⟶ U`. -/
theorem hasProperty_iff_of_representableBy {W W' : MorphismProperty Scheme.{u}}
    [W.IsStableUnderBaseChange] [W.DescendsAlong W'] {U : EllObj B} (R : Q.RepresentableBy U)
    (DQ : Q.RelRepData) (hQ : DQ.HasProperty W') : D.HasProperty W ↔ W (D.rep U).hom := by
  refine ⟨fun h ↦ h U, fun h X ↦ ?_⟩
  -- the universal `𝒬`-structure gives an arrow to `U` from the base change of `X` to `𝒬_X`
  refine MorphismProperty.of_isPullback_of_descendsAlong (Q := W')
    (D.isPullback (X.baseChangeFunctorHom (DQ.rep X))).flip ?_
    (D.rep_mem_of_hom (R.homEquiv.symm (DQ.universal X)) h)
  rw [EllObj.baseChangeFunctorHom_base]
  exact hQ X

/-- For a property `W` respecting isomorphisms, `HasProperty W` does not depend on the choice of
representing schemes. -/
theorem hasProperty_congr (D' : P.RelRepData) (W : MorphismProperty Scheme.{u}) [W.RespectsIso] :
    D.HasProperty W ↔ D'.HasProperty W := by
  refine forall_congr' fun X ↦ ?_
  let e := (D.representableBy X).uniqueUpToIso (D'.representableBy X)
  rw [← Over.w e.hom, W.cancel_left_of_respectsIso]

/-- Transport relative-representability data along an isomorphism of moduli problems. -/
noncomputable def ofIso (D : P.RelRepData) (e : P ≅ Q) : Q.RelRepData where
  rep X := D.rep X
  representableBy X :=
    (D.representableBy X).ofIso (Functor.isoWhiskerLeft X.baseChangeFunctor.op e)

@[simp]
theorem ofIso_rep (D : P.RelRepData) (e : P ≅ Q) (X : EllObj B) :
    (D.ofIso e).rep X = D.rep X :=
  (rfl)

/-- Isomorphic moduli problems have the same isomorphism-invariant properties of representing
morphisms. -/
theorem hasProperty_iff_of_iso (D : P.RelRepData) (D' : Q.RelRepData) (e : P ≅ Q)
    (W : MorphismProperty Scheme.{u}) [W.RespectsIso] :
    D.HasProperty W ↔ D'.HasProperty W :=
  (D.ofIso e).hasProperty_congr D' W

/-- Let `𝒫` be affine over `Ell/B`, and let `U` be an elliptic curve over an affine `B`-scheme.
Then the representing scheme `𝒫_U`, regarded as the base of an elliptic curve, is affine over `B`.
If `U` represents `𝒬`, this is the simultaneous moduli scheme `𝕄(𝒫, 𝒬)`. -/
theorem isAffineHom_baseChangeFunctor_obj_rep_structureMap (hD : D.HasProperty @IsAffineHom)
    (U : EllObj B) [IsAffineHom U.structureMap] :
    IsAffineHom (U.baseChangeFunctor.obj (D.rep U)).structureMap := by
  rw [EllObj.baseChangeFunctor_obj_structureMap]
  let f : (D.rep U).left ⟶ U.base := (D.rep U).hom
  have : IsAffineHom f := D.hasProperty_iff.mp hD U
  -- the base of `U.baseChangeFunctor.obj T` is `T.left`, by definition of `baseChangeFunctor`
  exact inferInstanceAs (IsAffineHom (f ≫ U.structureMap))

/-- If the base change of `X = (E/S)` to a scheme `T` over `S` carries a `𝒫`-structure, the image of
`T` in `S` is contained in the image of the representing scheme `𝒫_{E/S}`. -/
theorem mem_range_rep_hom {X : EllObj B} {T : Over X.base}
    (α : P.obj (op (X.baseChangeFunctor.obj T))) (p : T.left) :
    T.hom p ∈ Set.range (D.rep X).hom := by
  let u := (D.representableBy X).homEquiv.symm α
  exact ⟨u.left p, by rw [← Scheme.Hom.comp_apply, Over.w u]⟩

/-- **Surjectivity over `Ell/B`.** A relatively representable moduli problem `𝒫` is surjective
over `Ell/B`, that is, every representing morphism `𝒫_{E/S} ⟶ S` is surjective, exactly when every
point `s` of the base of every object `(E/S)` lies in the image of a scheme `T` over `S` such that
the base change `E_T` carries a `𝒫`-structure. -/
theorem hasProperty_surjective_iff :
    D.HasProperty @Surjective ↔ ∀ (X : EllObj B) (s : X.base), ∃ T : Over X.base,
      s ∈ Set.range T.hom ∧ Nonempty (P.obj (op (X.baseChangeFunctor.obj T))) := by
  refine ⟨fun h X s ↦ ⟨D.rep X, (h X).surj s, ⟨D.universal X⟩⟩, fun h X ↦ ⟨fun s ↦ ?_⟩⟩
  obtain ⟨T, ⟨p, rfl⟩, ⟨α⟩⟩ := h X s
  exact D.mem_range_rep_hom α p

variable (B) in
/-- The trivial moduli problem `[Γ(1)]`, the terminal presheaf `𝟙_` on `Ell/B`, is relatively
representable: its fibre over `(E/S)` is represented by `S` itself. -/
noncomputable def tensorUnit : (𝟙_ (ModuliProblem B)).RelRepData where
  rep X := 𝟙_ (Over X.base)
  representableBy _ :=
    { homEquiv :=
        { toFun _ := PUnit.unit
          invFun _ := toUnit _
          left_inv _ := toUnit_unique _ _
          right_inv _ := rfl }
      homEquiv_comp _ _ := rfl }

@[simp]
theorem tensorUnit_rep (X : EllObj B) : (tensorUnit B).rep X = 𝟙_ (Over X.base) :=
  (rfl)

/-- The trivial moduli problem has every property of morphisms of schemes which holds for
identities. -/
theorem hasProperty_tensorUnit (W : MorphismProperty Scheme.{u}) [W.ContainsIdentities] :
    (tensorUnit B).HasProperty W :=
  fun X ↦ W.id_mem X.base

/-- **The simultaneous problem `(𝒫, 𝒬)`**, the product presheaf `𝒫 ⊗ 𝒬`, of two relatively
representable moduli problems is relatively representable: its fibre over `(E/S)` is represented
by the fibre product `𝒫_{E/S} ×_S 𝒬_{E/S}` of the two representing schemes. -/
noncomputable def tensor (D : P.RelRepData) (D' : Q.RelRepData) : (P ⊗ Q).RelRepData where
  rep X := D.rep X ⊗ D'.rep X
  representableBy X :=
    Functor.Monoidal.RepresentableBy.tensorObj (D.representableBy X) (D'.representableBy X)

@[simp]
theorem tensor_rep (D : P.RelRepData) (D' : Q.RelRepData) (X : EllObj B) :
    (D.tensor D').rep X = D.rep X ⊗ D'.rep X :=
  (rfl)

/-- The simultaneous problem of two relatively representable moduli problems with a property of
morphisms of schemes stable under base change and composition has that property. -/
theorem HasProperty.tensor {D : P.RelRepData} {D' : Q.RelRepData} {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderBaseChange] [W.IsStableUnderComposition] (h : D.HasProperty W)
    (h' : D'.HasProperty W) : (D.tensor D').HasProperty W :=
  fun X ↦ W.comp_mem _ _ (W.pullback_fst _ _ (h' X)) (h X)

end RelRepData

/-! ### Representability by a base change of a representing object -/

section BaseChange

variable {P Q} {U : EllObj B} {Z : Over U.base}

private theorem isRepresentedBy_of_existsUnique (φ : P ⟶ Q) (R : Q.RepresentableBy U)
    (ξ : P.obj (op (U.baseChangeFunctor.obj Z)))
    (hξ : φ.app _ ξ = R.homEquiv (U.baseChangeFunctorHom Z))
    (h : ∀ (T : Over U.base) (α : P.obj (op (U.baseChangeFunctor.obj T))),
      φ.app _ α = R.homEquiv (U.baseChangeFunctorHom T) →
        ∃! k : T ⟶ Z, P.map (U.baseChangeFunctor.map k).op ξ = α) :
    P.IsRepresentedBy ξ := by
  have hφ {Y : EllObj B} (f : Y ⟶ U.baseChangeFunctor.obj Z) :
      φ.app _ (P.map f.op ξ) = R.homEquiv (f ≫ U.baseChangeFunctorHom Z) := by
    rw [NatTrans.naturality_apply, hξ, R.homEquiv_comp]
  refine ⟨fun {X} ↦ ⟨fun f f' hf ↦ ?_, fun α ↦ ?_⟩⟩
  · -- `f` and `f'` lie over the same arrow to `U`, so they are given by morphisms `k` and `k'` over
    -- the base of `U`, which pull `ξ` back to the same structure
    have hg : f' ≫ U.baseChangeFunctorHom Z = f ≫ U.baseChangeFunctorHom Z :=
      R.homEquiv.injective <| (hφ f').symm.trans <| (congrArg (φ.app _) hf.symm).trans (hφ f)
    rw [← EllObj.isoBaseChange_hom_comp_baseChangeFunctor_map f rfl,
      ← EllObj.isoBaseChange_hom_comp_baseChangeFunctor_map f' hg] at hf ⊢
    simp only [op_comp, Functor.map_comp_apply] at hf
    rw [(h _ _ (by rw [hφ, EllObj.baseChangeFunctor_map_baseChangeFunctorHom])).unique rfl
      ((P.mapIso (EllObj.isoBaseChange _).op).toEquiv.injective hf).symm]
  · let g := R.homEquiv.symm (φ.app _ α)
    obtain ⟨k, hk, -⟩ := h (Over.mk g.base) (P.map (EllObj.isoBaseChange g).inv.op α) (by
      rw [NatTrans.naturality_apply, ← EllObj.isoBaseChange_inv_comp, R.homEquiv_comp,
        Equiv.apply_symm_apply])
    refine ⟨(EllObj.isoBaseChange g).hom ≫ U.baseChangeFunctor.map k, ?_⟩
    dsimp only
    rw [op_comp, Functor.map_comp_apply, hk, ← Functor.map_comp_apply, ← op_comp,
      Iso.hom_inv_id, op_id, Functor.map_id_apply]

/-- **Representability by a base change of a representing object.** Let `φ : 𝒫 ⟶ 𝒬` be a morphism
of moduli problems, let `𝒬` be represented by an object `U` of `Ell/B`, and let `Z` be a scheme over
the base of `U`. A `𝒫`-structure `ξ` on the base change `U_Z`, lying over the pull-back of the
universal `𝒬`-structure, exhibits `U_Z` as an object representing `𝒫` as soon as it is universal on
the base changes of `U`: every `𝒫`-structure on some `U_T` lying over the pull-back of the universal
`𝒬`-structure is the pull-back of `ξ` along a unique morphism `T ⟶ Z` over the base of `U`. This
suffices because every arrow to `U` exhibits its source as a base change of `U`. -/
noncomputable def representableByBaseChange (φ : P ⟶ Q) (R : Q.RepresentableBy U)
    (ξ : P.obj (op (U.baseChangeFunctor.obj Z)))
    (hξ : φ.app _ ξ = R.homEquiv (U.baseChangeFunctorHom Z))
    (h : ∀ (T : Over U.base) (α : P.obj (op (U.baseChangeFunctor.obj T))),
      φ.app _ α = R.homEquiv (U.baseChangeFunctorHom T) →
        ∃! k : T ⟶ Z, P.map (U.baseChangeFunctor.map k).op ξ = α) :
    P.RepresentableBy (U.baseChangeFunctor.obj Z) :=
  (isRepresentedBy_of_existsUnique φ R ξ hξ h).representableBy

/-- The bijection of `representableByBaseChange` sends an arrow to the pull-back of `ξ` along
it. -/
@[simp]
theorem representableByBaseChange_homEquiv (φ : P ⟶ Q) (R : Q.RepresentableBy U)
    (ξ : P.obj (op (U.baseChangeFunctor.obj Z)))
    (hξ : φ.app _ ξ = R.homEquiv (U.baseChangeFunctorHom Z))
    (h : ∀ (T : Over U.base) (α : P.obj (op (U.baseChangeFunctor.obj T))),
      φ.app _ α = R.homEquiv (U.baseChangeFunctorHom T) →
        ∃! k : T ⟶ Z, P.map (U.baseChangeFunctor.map k).op ξ = α)
    {X : EllObj B} (f : X ⟶ U.baseChangeFunctor.obj Z) :
    (representableByBaseChange φ R ξ hξ h).homEquiv f = P.map f.op ξ :=
  Functor.IsRepresentedBy.representableBy_homEquiv_apply _ f

end BaseChange

/-- A moduli problem `𝒫` is **rigid** when, for every elliptic curve `E/S`, the automorphism group
of `E/S` acts freely on `𝒫(E/S)`: an arrow `σ : X ⟶ X` of `Ell/B` over the identity of the base
(such an arrow is an automorphism, by `EllObj.isIso_iff_isIso_base`) which fixes some level
structure `α ∈ 𝒫(X)` is the identity. -/
def IsRigid : Prop :=
  ∀ ⦃X : EllObj B⦄ (σ : X ⟶ X), σ.base = 𝟙 X.base →
    ∀ α : P.obj (op X), P.map σ.op α = α → σ = 𝟙 X

/-- The defining condition of `IsRigid`: an arrow over the identity of the base fixing some level
structure is the identity. -/
theorem isRigid_iff : P.IsRigid ↔ ∀ ⦃X : EllObj B⦄ (σ : X ⟶ X), σ.base = 𝟙 X.base →
    ∀ α : P.obj (op X), P.map σ.op α = α → σ = 𝟙 X :=
  Iff.rfl

variable {P Q}

section ActsFreely

variable {H : Type*} [Monoid H]

/-- An action of a group `H` on a moduli problem `𝒫` is **free** when a `𝒫`-structure on an object
of `Ell/B` with nonempty base is fixed only by the identity of `H`. -/
def ActsFreely (ρ : H →* Aut P) : Prop :=
  ∀ ⦃X : EllObj B⦄, Nonempty X.base → ∀ (h : H) (α : P.obj (op X)),
    (ρ h).asIso.hom.app (op X) α = α → h = 1

/-- The defining condition of `ActsFreely`. -/
theorem actsFreely_iff {ρ : H →* Aut P} : ActsFreely ρ ↔ ∀ ⦃X : EllObj B⦄, Nonempty X.base →
    ∀ (h : H) (α : P.obj (op X)), (ρ h).asIso.hom.app (op X) α = α → h = 1 :=
  Iff.rfl

/-- The restriction of a free action along an injective homomorphism, for instance to a subgroup, is
free. -/
theorem ActsFreely.comp {ρ : H →* Aut P} (hρ : ActsFreely ρ) {K : Type*} [Monoid K]
    {f : K →* H} (hf : Function.Injective f) : ActsFreely (ρ.comp f) :=
  fun _ hX k α hk ↦ hf ((hρ hX (f k) α hk).trans (map_one f).symm)

/-- An action on a moduli problem with an equivariant morphism to a problem on which the group acts
freely is free. -/
theorem ActsFreely.of_hom {ρ : H →* Aut P} {τ : H →* Aut Q} (φ : P ⟶ Q)
    (hφ : ∀ h, (ρ h).asIso.hom ≫ φ = φ ≫ (τ h).asIso.hom) (hτ : ActsFreely τ) : ActsFreely ρ :=
  fun X hX h α hα ↦ hτ hX h (φ.app _ α) (by
    rw [← NatTrans.comp_app_apply, ← hφ, NatTrans.comp_app_apply, hα])

end ActsFreely

section ActsTransitivelyOnGeometricPoints

variable {H : Type*} [Monoid H]

/-- An action `ρ` of `H` on a moduli problem `𝒫` is **transitive on geometric points** if `H`
permutes transitively the `𝒫`-structures on every elliptic curve over an algebraically closed field.
There may be no such structure at all. -/
def ActsTransitivelyOnGeometricPoints (ρ : H →* Aut P) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B)
    (E : EllipticCurveGeom (Spec (.of K))) (α α' : P.obj (op ⟨_, s, E⟩)),
    ∃ h : H, (ρ h).asIso.hom.app (op ⟨_, s, E⟩) α = α'

/-- The defining condition of `ActsTransitivelyOnGeometricPoints`. -/
theorem actsTransitivelyOnGeometricPoints_iff {ρ : H →* Aut P} :
    ActsTransitivelyOnGeometricPoints ρ ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ B) (E : EllipticCurveGeom (Spec (.of K)))
      (α α' : P.obj (op ⟨_, s, E⟩)), ∃ h : H, (ρ h).asIso.hom.app (op ⟨_, s, E⟩) α = α' :=
  Iff.rfl

end ActsTransitivelyOnGeometricPoints

/-- A moduli problem with a morphism to a rigid moduli problem is rigid. -/
theorem IsRigid.of_hom (φ : P ⟶ Q) (hQ : Q.IsRigid) : P.IsRigid :=
  fun _ σ hσ α hα ↦ hQ σ hσ (φ.app _ α) (by rw [← NatTrans.naturality_apply, hα])

/-- For a rigid `𝒫`, two arrows `σ τ : X ⟶ Y` of `Ell/B` with the same morphism of bases which pull
back some level structure `α ∈ 𝒫(Y)` to the same element are equal: the endomorphism of `X` over the
identity whose composite with `τ` is `σ` fixes `τ^* α`. -/
theorem IsRigid.eq_of_base_eq_of_map_eq (hP : P.IsRigid) (σ τ : X ⟶ Y) (hb : σ.base = τ.base)
    (α : P.obj (op Y)) (h : P.map σ.op α = P.map τ.op α) : σ = τ := by
  have hρ := EllObj.Hom.lift_comp τ σ (𝟙 X.base) (by simp [hb])
  rw [← hρ, hP _ (EllObj.Hom.lift_base _ _ _ _) (P.map τ.op α) (by
    rw [← Functor.map_comp_apply, ← op_comp, hρ, h]), Category.id_comp]

/-- The simultaneous problem `(𝒫, 𝒬)` is rigid when `𝒫` is. -/
theorem IsRigid.tensor_left (hP : P.IsRigid) : (P ⊗ Q).IsRigid :=
  hP.of_hom (fst P Q)

/-- The simultaneous problem `(𝒫, 𝒬)` is rigid when `𝒬` is. -/
theorem IsRigid.tensor_right (hQ : Q.IsRigid) : (P ⊗ Q).IsRigid :=
  hQ.of_hom (snd P Q)

/-- **A representable moduli problem is rigid** (Katz–Mazur A.4.1.2): if `𝒫` is represented by an
object `U` of `Ell/B`, in the sense that arrows `X ⟶ U` of `Ell/B` correspond naturally to
elements of `𝒫(X)`, then `𝒫` is rigid. -/
theorem isRigid_of_representableBy {U : EllObj B} (R : P.RepresentableBy U) : P.IsRigid := by
  intro X σ hσ α hα
  refine EllObj.hom_ext_of_comp (R.homEquiv.symm α) ?_ (hσ.trans (EllObj.id_base X).symm)
  rw [R.comp_homEquiv_symm, Category.id_comp]
  exact congrArg R.homEquiv.symm hα

/-- **Morphisms to a fine moduli scheme classify level structures up to isomorphism.** Let the
object `U` of `Ell/B` represent `𝒫`. Two elliptic curves with level structure over a `B`-scheme `T`
define the same morphism from `T` to the base of `U` if and only if they are isomorphic over
`T`. -/
theorem homEquiv_symm_base_eq_iff {U : EllObj B} (R : P.RepresentableBy U) {T : Scheme.{u}}
    (s : T ⟶ B) (E E' : EllipticCurveGeom T) (α : P.obj (op ⟨_, s, E⟩))
    (α' : P.obj (op ⟨_, s, E'⟩)) :
    (R.homEquiv.symm α).base = (R.homEquiv.symm α').base ↔
      ∃ σ : (⟨_, s, E⟩ : EllObj B) ≅ ⟨_, s, E'⟩, σ.hom.base = 𝟙 _ ∧ P.map σ.hom.op α' = α := by
  constructor
  · intro h
    let σ := EllObj.Hom.lift (R.homEquiv.symm α') (R.homEquiv.symm α) (𝟙 _)
      ((Category.id_comp _).trans h.symm)
    have hσ : σ.base = 𝟙 T := EllObj.Hom.lift_base _ _ _ _
    have : IsIso σ := (EllObj.isIso_iff_isIso_base _ σ).mpr (hσ ▸ inferInstance)
    refine ⟨asIso σ, hσ, R.homEquiv.symm.injective ?_⟩
    rw [asIso_hom, ← R.comp_homEquiv_symm]
    exact EllObj.Hom.lift_comp _ _ _ _
  · rintro ⟨σ, hσ, rfl⟩
    rw [← R.comp_homEquiv_symm, EllObj.comp_base, hσ, Category.id_comp]

end ModuliProblem

end TauCeti.AlgebraicGeometry
