/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.IdentityComponent.Fiber
public import TauCeti.AlgebraicGeometry.Neron.AbelianScheme
public import TauCeti.AlgebraicGeometry.Neron.GroupLaw

/-!
# The identity component of a Néron model

Let `M` be a Néron model of a group object `A` of `Over η` relative to `j : η ⟶ S`, such as the
Néron model of an abelian variety over the fraction field of a discrete valuation ring `R`, and let
`s` be a closed point of `S` not in the image of `j`, such as the closed point of `Spec R`. With
the group law of `M`, removing from `M` the points of its fibre over `s` outside the identity
component of that fibre leaves an open subgroup scheme `M.identityComponentAt hs`
(`CategoryTheory.Grp.identityComponentAt`). It is smooth, separated and, over a locally Noetherian
base, quasi-compact over `S`. Its fibre over `s` is the identity component of the fibre of `M`, and
since its base change along `j` is that of `M`, it carries the marking of `M`.

Over a discrete valuation ring, the generic fibre `A` of an abelian variety is connected, so
`M.identityComponentAt hs` is the identity component `M⁰` of the Néron model: the open subgroup
scheme whose fibres are the identity components of the fibres of `M`. If the fibre of `M` over `s`
is connected, as for an abelian scheme, then `M⁰ = M`.

The extension to Néron models of a homomorphism `A ⟶ B` maps `M⁰` into the identity component of
the Néron model of `B`, compatibly with identities, composition and the markings.

## Main declarations

* `TauCeti.AlgebraicGeometry.Neron.NeronModel.identityComponentAt`: the identity component at the
  closed point `s`, with its inclusion `NeronModel.identityComponentAtι`.
* `NeronModel.identityComponentAtGenericIso`: the marking of the identity component at `s`, a
  homomorphism by `NeronModel.isMonHom_identityComponentAtGenericIso_hom`.
* `CategoryTheory.Grp.identityComponentAtFiberIso`: the fibre over `s` of the identity component at
  `s` is the identity component of the fibre of the model.
* `NeronModel.identityComponentAtMap`: the extension of a homomorphism, restricted to the identity
  components at `s`, with `identityComponentAtMap_id` and `identityComponentAtMap_comp`.
* `AbelianScheme.isIso_neronModel_identityComponentAtι`: the identity component at `s` of the Néron
  model of an abelian scheme is the whole model.

## References

* A. Grothendieck, *Modèles de Néron et monodromie*, Exposé IX in *Groupes de monodromie en
  géométrie algébrique* (SGA 7 I), Lecture Notes in Math. 288, Springer, 1972, §1.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj Obj

namespace TauCeti.AlgebraicGeometry

universe u

variable {T S : Scheme.{u}}

namespace Neron

namespace NeronModel

variable {j : T ⟶ S} {A B C : Over T} [GrpObj A] [GrpObj B] [GrpObj C] (M : NeronModel j A)
  {s : S} (hs : IsClosed ({s} : Set S))

/-- The identity component of a Néron model at the closed point `s`: the open subgroup scheme of
the model obtained by removing the points of its fibre over `s` outside the identity component of
that fibre. -/
abbrev identityComponentAt : Grp (Over S) :=
  (Grp.mk M.model).identityComponentAt hs

/-- The inclusion of the identity component at the closed point `s` into the Néron model. -/
abbrev identityComponentAtι : M.identityComponentAt hs ⟶ Grp.mk M.model :=
  (Grp.mk M.model).identityComponentAtι hs

/-- Over a locally Noetherian base, the identity component of a Néron model at the closed point `s`
is quasi-compact. -/
instance quasiCompact_identityComponentAt [IsLocallyNoetherian S] :
    QuasiCompact (M.identityComponentAt hs).X.hom :=
  haveI := LocallyOfFiniteType.isLocallyNoetherian M.model.hom
  inferInstance

/-- The marking of the identity component at the closed point `s`: if `s` is not in the image of
`j`, its base change along `j` is identified with `A` through the inclusion into the model and the
marking of the model. -/
def identityComponentAtGenericIso (hj : s ∉ Set.range j) :
    (Over.pullback j).obj (M.identityComponentAt hs).X ≅ A :=
  haveI := (Grp.mk M.model).isIso_pullback_map_identityComponentAtι hs j hj
  -- `Functor.mapGrp` acts on underlying morphisms by the functor itself, so the image of the base
  -- change of the inclusion under `Grp.forget` is by definition `(Over.pullback j).map` of its
  -- underlying morphism; the objects agree only up to this unfolding, so `simp` cannot bridge them.
  haveI : IsIso ((Over.pullback j).map (M.identityComponentAtι hs).hom.hom) :=
    inferInstanceAs (IsIso ((Grp.forget _).map ((Over.pullback j).mapGrp.map
      (M.identityComponentAtι hs))))
  asIso ((Over.pullback j).map (M.identityComponentAtι hs).hom.hom) ≪≫ M.genericIso

/-- The marking of the identity component at `s` is the base change of its inclusion followed by the
marking of the model. -/
@[simp]
theorem identityComponentAtGenericIso_hom (hj : s ∉ Set.range j) :
    (M.identityComponentAtGenericIso hs hj).hom =
      (Over.pullback j).map (M.identityComponentAtι hs).hom.hom ≫ M.genericIso.hom :=
  (rfl)

/-- The marking of the identity component at the closed point `s` is a homomorphism from the base
change of its group law to the group law of `A`. -/
instance isMonHom_identityComponentAtGenericIso_hom (hj : s ∉ Set.range j) :
    IsMonHom (M.identityComponentAtGenericIso hs hj).hom := by
  rw [identityComponentAtGenericIso_hom]
  infer_instance

/-- The restriction to the identity components at the closed point `s` of the extension to Néron
models of a homomorphism `φ : A ⟶ B`. -/
def identityComponentAtMap (N : NeronModel j B) (φ : A ⟶ B) [IsMonHom φ] :
    M.identityComponentAt hs ⟶ N.identityComponentAt hs :=
  Grp.identityComponentAtMap hs (Grp.homMk (M.extendHom N φ))

/-- The restriction to identity components of the extension of `φ` is the restriction of the
extension of `φ`. -/
@[reassoc (attr := simp)]
theorem identityComponentAtMap_identityComponentAtι (N : NeronModel j B) (φ : A ⟶ B)
    [IsMonHom φ] :
    M.identityComponentAtMap hs N φ ≫ N.identityComponentAtι hs =
      M.identityComponentAtι hs ≫ Grp.homMk (M.extendHom N φ) :=
  Grp.identityComponentAtMap_identityComponentAtι hs _

/-- The restriction to identity components of the extension of `φ` restricts to `φ` along the
markings. -/
@[reassoc]
theorem map_identityComponentAtMap_comp_identityComponentAtGenericIso_hom (N : NeronModel j B)
    (φ : A ⟶ B) [IsMonHom φ] (hj : s ∉ Set.range j) :
    (Over.pullback j).map (M.identityComponentAtMap hs N φ).hom.hom ≫
        (N.identityComponentAtGenericIso hs hj).hom =
      (M.identityComponentAtGenericIso hs hj).hom ≫ φ := by
  have h := congrArg (fun f ↦ ((Over.pullback j).map f.hom.hom))
    (M.identityComponentAtMap_identityComponentAtι hs N φ)
  simp only [Grp.comp_hom_hom, Functor.map_comp] at h
  simp only [identityComponentAtGenericIso_hom, ← Category.assoc, h]
  simp

/-- The restriction to identity components of the extension of the identity is the identity. -/
@[simp]
theorem identityComponentAtMap_id : M.identityComponentAtMap hs M (𝟙 A) = 𝟙 _ := by
  have h : Grp.homMk (M.extendHom M (𝟙 A)) = 𝟙 (Grp.mk M.model) :=
    Grp.hom_ext _ _ M.extendHom_id
  rw [← cancel_mono (M.identityComponentAtι hs), identityComponentAtMap_identityComponentAtι, h,
    Category.id_comp, Category.comp_id]

/-- The restriction to identity components of extensions is compatible with composition. -/
@[reassoc (attr := simp)]
theorem identityComponentAtMap_comp (N : NeronModel j B) (P : NeronModel j C) (φ : A ⟶ B)
    (ψ : B ⟶ C) [IsMonHom φ] [IsMonHom ψ] :
    M.identityComponentAtMap hs N φ ≫ N.identityComponentAtMap hs P ψ =
      M.identityComponentAtMap hs P (φ ≫ ψ) := by
  have h : Grp.homMk (M.extendHom P (φ ≫ ψ)) =
      (Grp.homMk (M.extendHom N φ) : Grp.mk M.model ⟶ Grp.mk N.model) ≫
        (Grp.homMk (N.extendHom P ψ) : Grp.mk N.model ⟶ Grp.mk P.model) :=
    Grp.hom_ext _ _ (M.extendHom_comp N P φ ψ).symm
  rw [← cancel_mono (P.identityComponentAtι hs)]
  simp only [Category.assoc, identityComponentAtMap_identityComponentAtι,
    identityComponentAtMap_identityComponentAtι_assoc, h]

end NeronModel

end Neron

/-- The identity component at a closed point `s` of the Néron model of an abelian scheme is the
whole model: the fibres of an abelian scheme are connected. -/
theorem AbelianScheme.isIso_neronModel_identityComponentAtι [IsIntegral S]
    [IsLocallyNoetherian S] [IsNormalScheme S] (hdim : topologicalKrullDim S ≤ 1)
    (A : AbelianScheme S) {s : S} (hs : IsClosed ({s} : Set S)) :
    IsIso ((A.neronModel hdim).identityComponentAtι hs) :=
  -- The model of `A.neronModel hdim` is `A.toOver` by definition, so its fibre over `s` is the
  -- fibre of the abelian scheme `A`, which is connected.
  haveI : PreconnectedSpace ((A.neronModel hdim).model.hom.fiber s) :=
    inferInstanceAs (PreconnectedSpace (A.toOver.hom.fiber s))
  (Grp.mk (A.neronModel hdim).model).isIso_identityComponentAtι hs

end TauCeti.AlgebraicGeometry
