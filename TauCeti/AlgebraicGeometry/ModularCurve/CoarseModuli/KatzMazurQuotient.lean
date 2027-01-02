/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.BaseChange
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Basic
public import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Smooth
import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.BaseChange
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.InvariantDescent
import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.UniversalProperty
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.BaseChange

/-!
# Coarse moduli schemes of quotient problems

Let `𝒫` be a moduli problem over `Ell/B` with an action of a group `H`, and let `𝒫/H` be a quotient
in the sense of Katz and Mazur (7.1.2). This file proves that the coarse moduli scheme of the
quotient is the quotient of the coarse moduli scheme (Katz–Mazur 8.1.5): the morphism
`M(𝒫) ⟶ M(𝒫/H)` is the categorical quotient by `H`. The base `B` is an arbitrary scheme, and nothing
is assumed about the order of `H` or its action. If `H` is finite and `M(𝒫)` is covered by invariant
affine opens, for instance if `𝒫` is affine over `Ell/B`, this gives an isomorphism

  `M(𝒫)/H ≅ M(𝒫/H)`.

A morphism from `M(𝒫)` to a scheme `Z` is a natural family of morphisms to `Z` from the bases of the
elliptic curves with a `𝒫`-structure, that is, a morphism from `𝒫` to the moduli problem of
morphisms to `Z` (`TauCeti.AlgebraicGeometry.ModuliProblem.baseHom`). This moduli problem is
relatively representable, so the theorem is an instance of the universal property of `𝒫/H`
(`TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.existsUnique_desc`).

Suppose that `H` is finite and that `𝒫` is affine over `Ell/B`. If the order of `H` is invertible on
`B'`, then the quotient by `H` commutes with a base change `B' ⟶ B`. So the formation of `M(𝒫/H)`
commutes with this base change if that of `M(𝒫)` does, for instance if `𝒫` is representable
(Katz–Mazur 8.1.6, case 4).

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.coarseQuotientIso`: the isomorphism
  `M(𝒫)/H ≅ M(𝒫/H)`, for a finite group `H` for which `M(𝒫)` is covered by invariant affine opens.
* `ModuliProblem.KatzMazurQuotientData.coarseModuliDataOfIsCategoricalQuotient`:
  a categorical quotient of `M(𝒫)` by `H`, as a coarse moduli scheme of `𝒫/H`.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isCategoricalQuotient_map`: the
  morphism `M(𝒫) ⟶ M(𝒫/H)` is the categorical quotient by `H` in schemes.
* `TauCeti.AlgebraicGeometry.ModuliProblem.coarseModuli_quotient`: it is also the categorical
  quotient in schemes over `B`.
* `ModuliProblem.KatzMazurQuotientData.smoothOfRelativeDimension_one_structureMap`:
  if `H` is finite and `M(𝒫)` is a smooth relative curve over a locally Noetherian base with regular
  local rings, covered by invariant affine opens, then `M(𝒫/H)` is a smooth relative curve.
* `ModuliProblem.KatzMazurQuotientData.isPullback_baseChangeMap_of_isInvertibleOn`: if `H` is
  finite, `𝒫` is affine over `Ell/B`, the order of `H` is invertible on `B'` and the formation of
  `M(𝒫)` commutes with the base change `B' ⟶ B`, so does that of `M(𝒫/H)`.
* `ModuliProblem.KatzMazurQuotientData.isPullback_baseChangeMap_of_representableBy`: if `H` is
  finite, `𝒫` is representable and affine over `Ell/B`, and the order of `H` is invertible on `B'`,
  then the formation of `M(𝒫/H)` commutes with the base change `B' ⟶ B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 7.1.2, 8.1.5 and 8.1.6.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u v w

namespace TauCeti.AlgebraicGeometry.ModuliProblem

open RelRepData

variable {B : Scheme.{u}} {P P' : ModuliProblem B}

namespace KatzMazurQuotientData

/-- **The coarse moduli scheme of a quotient problem is the quotient of the coarse moduli scheme**
(Katz–Mazur 8.1.5): if `K` exhibits `𝒫'` as the quotient `𝒫/H`, then the morphism `M(𝒫) ⟶ M(𝒫')` of
coarse moduli schemes induced by `𝒫 ⟶ 𝒫'` is the categorical quotient by the induced action of
`H`. -/
theorem isCategoricalQuotient_map {H : Type w} [Monoid H] (K : KatzMazurQuotientData P P' H)
    (C : CoarseModuliData P) (C' : CoarseModuliData P') :
    CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) (C.map C' K.q) := by
  refine .of_existsUnique_comp_eq (by simp) fun Z f hf ↦ ?_
  -- a morphism from a coarse moduli scheme to `Z` is a morphism of moduli problems to `baseHom B Z`
  obtain ⟨ψ, hψ, huniq⟩ := K.existsUnique_desc (baseHomRelRepData B Z)
    (toBaseHom (fun X α ↦ C.classify X α ≫ f) fun a α ↦ by simp) fun h ↦
      baseHom_hom_ext fun X α ↦ by
        rw [NatTrans.comp_app_apply, baseHomEquiv_toBaseHom_app, baseHomEquiv_toBaseHom_app]
        conv_rhs => rw [← hf h]
        simp
  have hψ' {X : EllObj B} (α : P.obj (op X)) :
      baseHomEquiv (ψ.app _ (K.q.app _ α)) = C.classify X α ≫ f := by
    rw [← NatTrans.comp_app_apply, hψ, baseHomEquiv_toBaseHom_app]
  refine ⟨C'.desc (fun X α ↦ baseHomEquiv (ψ.app _ α)) fun a α ↦ by
    rw [NatTrans.naturality_apply, baseHomEquiv_map], C.hom_ext fun X α ↦ by simp [hψ'],
    fun φ hφ ↦ C'.hom_ext fun X α ↦ ?_⟩
  rw [C'.classify_desc, ← huniq (toBaseHom (fun X α ↦ C'.classify X α ≫ φ) fun a α ↦ by simp)
    (baseHom_hom_ext fun X α ↦ by simp [← hφ]), baseHomEquiv_toBaseHom_app]

/-- The morphism `M(𝒫) ⟶ M(𝒫')` of `isCategoricalQuotient_map` is also the categorical quotient by
`H` in schemes over `B`. -/
theorem isCategoricalQuotient_overHomMk_map {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P') :
    CategoryTheory.IsCategoricalQuotient (C.mapAutOver.comp K.act)
      (Over.homMk (C.map C' K.q) : Over.mk C.structureMap ⟶ Over.mk C'.structureMap) :=
  .of_map (Over.forget B) (fun h ↦ by ext1; simp) <| by
    rw [← MonoidHom.comp_assoc, C.forget_mapAut_comp_mapAutOver]
    exact K.isCategoricalQuotient_map C C'

/-- **A quotient of `M(𝒫)` by `H` is a coarse moduli scheme of `𝒫/H`** (Katz–Mazur 8.1.5): if
`q : M(𝒫) ⟶ M` is a categorical quotient by `H`, then `M` underlies coarse moduli data for `𝒫'`, for
which `q` is the morphism induced by `𝒫 ⟶ 𝒫'` (`map_coarseModuliDataOfIsCategoricalQuotient`). They
are transported from given coarse moduli data `C'` for `𝒫'`. -/
@[expose]
noncomputable def coarseModuliDataOfIsCategoricalQuotient {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    {M : Scheme.{u}} {q : C.M ⟶ M}
    (hq : CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) q) : CoarseModuliData P' :=
  C'.ofIso <| (K.isCategoricalQuotient_map C C').nonempty_isColimit.some
    |>.coconePointUniqueUpToIso hq.nonempty_isColimit.some

/-- The morphism of coarse moduli schemes induced by `𝒫 ⟶ 𝒫/H` is the given quotient morphism. -/
@[simp]
theorem map_coarseModuliDataOfIsCategoricalQuotient {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    {M : Scheme.{u}} {q : C.M ⟶ M}
    (hq : CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) q) :
    C.map (K.coarseModuliDataOfIsCategoricalQuotient C C' hq) K.q = q :=
  (C.map_ofIso C' _ K.q).trans <| (K.isCategoricalQuotient_map C C').nonempty_isColimit.some
    |>.comp_coconePointUniqueUpToIso_hom hq.nonempty_isColimit.some (SingleObj.star H)

/-- The given quotient morphism is a morphism over `B`. -/
@[simp]
theorem comp_coarseModuliDataOfIsCategoricalQuotient_structureMap {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    {M : Scheme.{u}} {q : C.M ⟶ M}
    (hq : CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) q) :
    q ≫ (K.coarseModuliDataOfIsCategoricalQuotient C C' hq).structureMap = C.structureMap :=
  (congrArg (· ≫ (K.coarseModuliDataOfIsCategoricalQuotient C C' hq).structureMap)
    (K.map_coarseModuliDataOfIsCategoricalQuotient C C' hq)).symm.trans (C.map_structureMap _ K.q)

/-- The classifying morphism of the `𝒫/H`-structure given by a `𝒫`-structure `α` is that of `α`
followed by the given quotient morphism. -/
@[simp]
theorem coarseModuliDataOfIsCategoricalQuotient_classify {H : Type w} [Monoid H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    {M : Scheme.{u}} {q : C.M ⟶ M}
    (hq : CategoryTheory.IsCategoricalQuotient (C.mapAut.comp K.act) q) (X : EllObj B)
    (α : P.obj (op X)) :
    (K.coarseModuliDataOfIsCategoricalQuotient C C' hq).classify X (K.q.app _ α) =
      C.classify X α ≫ q :=
  (C.classify_map _ K.q X α).symm.trans
    (congrArg (C.classify X α ≫ ·) (K.map_coarseModuliDataOfIsCategoricalQuotient C C' hq))

/-- **Smoothness of the coarse moduli scheme of a quotient problem.** Let `B` be locally Noetherian
with regular local rings, let `H` be finite, and let `M(𝒫)` be a smooth relative curve over `B`
which is covered by invariant affine opens, for instance an affine one. Then `M(𝒫/H)` is a smooth
relative curve over `B`. The order of `H` need not be invertible on `B`. -/
theorem smoothOfRelativeDimension_one_structureMap {H : Type w} [Group H] [Finite H]
    (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P) (C' : CoarseModuliData P')
    [IsLocallyNoetherian B] [∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)]
    [SmoothOfRelativeDimension 1 C.structureMap]
    (hC : InvariantQuotient.HasInvariantAffineCover (C.mapAut.comp K.act)) :
    SmoothOfRelativeDimension 1 C'.structureMap :=
  InvariantQuotient.smoothOfRelativeDimension_one_of_isCategoricalQuotient C.structureMap
    C'.structureMap (C.mapAutOver.comp K.act)
    (by rwa [← MonoidHom.comp_assoc, C.forget_mapAut_comp_mapAutOver]) _
    (K.isCategoricalQuotient_overHomMk_map C C')

section Finite

variable {H : Type v} [Group H] (K : KatzMazurQuotientData P P' H) (C : CoarseModuliData P)
  (C' : CoarseModuliData P')

variable [Finite H] (hC : InvariantQuotient.HasInvariantAffineCover (C.mapAut.comp K.act))

/-- **The isomorphism `M(𝒫)/H ≅ M(𝒫/H)`** (Katz–Mazur 8.1.5), for a finite group `H` such that the
coarse moduli scheme `M(𝒫)` is covered by invariant affine opens, for instance if `𝒫` is affine over
`Ell/B` (`CoarseModuliData.hasInvariantAffineCover`). It identifies the projection
`M(𝒫) ⟶ M(𝒫)/H` with the morphism induced by `𝒫 ⟶ 𝒫/H`
(`projection_comp_coarseQuotientIso_hom`). -/
noncomputable def coarseQuotientIso :
    InvariantQuotient.quotient (C.mapAut.comp K.act) ≅ C'.M :=
  (InvariantQuotient.isCategoricalQuotient_projection hC).nonempty_isColimit.some
    |>.coconePointUniqueUpToIso (K.isCategoricalQuotient_map C C').nonempty_isColimit.some

/-- The projection `M(𝒫) ⟶ M(𝒫)/H` followed by `coarseQuotientIso` is the morphism induced by
`𝒫 ⟶ 𝒫/H`. -/
@[reassoc (attr := simp)]
theorem projection_comp_coarseQuotientIso_hom :
    InvariantQuotient.projection _ hC ≫ (K.coarseQuotientIso C C' hC).hom = C.map C' K.q :=
  (InvariantQuotient.isCategoricalQuotient_projection hC).nonempty_isColimit.some
    |>.comp_coconePointUniqueUpToIso_hom
      (K.isCategoricalQuotient_map C C').nonempty_isColimit.some (SingleObj.star H)

/-- The morphism induced by `𝒫 ⟶ 𝒫/H` followed by the inverse of `coarseQuotientIso` is the
projection `M(𝒫) ⟶ M(𝒫)/H`. -/
@[reassoc (attr := simp)]
theorem map_comp_coarseQuotientIso_inv :
    C.map C' K.q ≫ (K.coarseQuotientIso C C' hC).inv = InvariantQuotient.projection _ hC := by
  rw [Iso.comp_inv_eq, projection_comp_coarseQuotientIso_hom]

include hC in
/-- For a finite group `H` such that `M(𝒫)` is covered by invariant affine opens, the morphism
`M(𝒫) ⟶ M(𝒫/H)` is integral. -/
theorem isIntegralHom_map : IsIntegralHom (C.map C' K.q) := by
  rw [← K.projection_comp_coarseQuotientIso_hom C C' hC]
  infer_instance

end Finite

/-! ### Base change -/

section BaseChange

variable {H : Type w} [Group H] (K : KatzMazurQuotientData P P' H) {B' : Scheme.{u}} {p : B' ⟶ B}
  (C : CoarseModuliData P) (C' : CoarseModuliData P')

/-- **A criterion for the base change of the coarse moduli scheme of a quotient problem.** Let `K₁`
be the restriction of the quotient `𝒫/H` along `p : B' ⟶ B`, and suppose that the formation of
`M(𝒫)` commutes with the base change `p`. Then `M(𝒫|_{B'})` is the base change of `M(𝒫)` along
`M(𝒫/H) ×_B B' ⟶ M(𝒫/H)`. If the projection `q : M(𝒫|_{B'}) ⟶ M(𝒫/H) ×_B B'` of this fibre product
is the categorical quotient by `H` (hypothesis `h`), then the formation of `M(𝒫/H)` commutes with
the base change `p`. -/
theorem isPullback_baseChangeMap_of_isCategoricalQuotient
    (K₁ : KatzMazurQuotientData (P.restrict p) (P'.restrict p) H)
    (hq₁ : K₁.q = Functor.whiskerLeft (EllObj.map p).op K.q)
    (hact : K₁.act = restrictAction p K.act) (C₁ : CoarseModuliData (P.restrict p))
    (C₁' : CoarseModuliData (P'.restrict p))
    (hC : IsPullback (C₁.baseChangeMap C (𝟙 _)) C₁.structureMap C.structureMap p)
    (h : ∀ q : C₁.M ⟶ pullback C'.structureMap p,
      IsPullback (C₁.baseChangeMap C (𝟙 _)) q (C.map C' K.q) (pullback.fst _ _) →
      (∀ g, ((C₁.mapAut.comp K₁.act) g).asIso.hom ≫ C₁.baseChangeMap C (𝟙 _) =
        C₁.baseChangeMap C (𝟙 _) ≫ ((C.mapAut.comp K.act) g).asIso.hom) →
      (∀ g, ((C₁.mapAut.comp K₁.act) g).asIso.hom ≫ q = q) →
        CategoryTheory.IsCategoricalQuotient (C₁.mapAut.comp K₁.act) q) :
    IsPullback (C₁'.baseChangeMap C' (𝟙 _)) C₁'.structureMap C'.structureMap p := by
  have hO := IsPullback.of_hasPullback C'.structureMap p
  let q : C₁.M ⟶ pullback C'.structureMap p := C₁.map C₁' K₁.q ≫ C₁'.toPullback C' (𝟙 _)
  have hqt : q ≫ pullback.snd _ _ = C₁.structureMap := by
    rw [Category.assoc, C₁'.toPullback_snd, C₁.map_structureMap]
  have hq : IsPullback (C₁.baseChangeMap C (𝟙 _)) q (C.map C' K.q) (pullback.fst _ _) :=
    .of_bot (by rwa [hqt, C.map_structureMap]) (by simp [q, hq₁]) hO
  have hK₁ := K₁.isCategoricalQuotient_map C₁ C₁'
  rw [← C₁'.isIso_toPullback_iff]
  exact hK₁.isIso_of_comp
    (h q hq (fun g ↦ by simp [hact]) fun g ↦ by rw [← Category.assoc, hK₁.asIso_hom_comp])

/-- **Base change of the coarse moduli scheme of a quotient problem.** Let the finite group `H` act
on a moduli problem `𝒫` which is affine over `Ell/B`, and let `p : B' ⟶ B` be a morphism such that
the order of `H` is invertible on `B'`. If the formation of the coarse moduli scheme of `𝒫` commutes
with the base change `p`, so does that of `𝒫/H`. -/
theorem isPullback_baseChangeMap_of_isInvertibleOn [Finite H]
    [Scheme.IsInvertibleOn (Nat.card H) B'] (hP : K.relRep.HasProperty @IsAffineHom)
    {P₁ P₁' : ModuliProblem B'} {C₁ : CoarseModuliData P₁} {e : P₁ ≅ P.restrict p}
    {C : CoarseModuliData P}
    (hC : IsPullback (C₁.baseChangeMap C e.hom) C₁.structureMap C.structureMap p)
    (C₁' : CoarseModuliData P₁') (e' : P₁' ≅ P'.restrict p) :
    IsPullback (C₁'.baseChangeMap C' e'.hom) C₁'.structureMap C'.structureMap p := by
  let K₁ := K.restrict p fun _ _ R D he _ ↦
    K.isCategoricalQuotient_mapRep_q_left_map_of_flat_or_isInvertibleOn hP p (.inr inferInstance)
      R D (he.mono fun _ _ f (_ : Etale f) ↦ inferInstance)
  obtain ⟨D, _⟩ := exists_coarseModuliData (K.relRep.restrict p) (hP.restrict p)
  obtain ⟨D', _⟩ := exists_coarseModuliData K₁.relRep' (K₁.hasProperty_isAffineHom_relRep' (by
    rw [restrict_relRep]; exact hP.restrict p))
  have hcov := C.hasInvariantAffineCover K.act K.relRep hP
  let κ := K.coarseQuotientIso C C' hcov
  refine CoarseModuliData.isPullback_baseChangeMap_congr (e₁ := Iso.refl _)
    (K.isPullback_baseChangeMap_of_isCategoricalQuotient C C' K₁ (by simp [K₁]) (by simp [K₁]) D D'
      (CoarseModuliData.isPullback_baseChangeMap_congr hC D C (Iso.refl _)) fun q hq h₁ h₂ ↦ ?_)
    C₁' C' e'
  -- replace `M(𝒫/H)` by the quotient of `M(𝒫)` by `H`
  exact InvariantQuotient.isCategoricalQuotient_of_isPullback_projection hcov
    (i := pullback.fst _ _ ≫ κ.inv) (.inr (.of_hom (pullback.snd C'.structureMap p)))
    (hq.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) κ.symm (by simp) (by simp) (by simp [κ])
      (by simp)) h₁ h₂

/-- **Base change of the coarse moduli scheme of a quotient of a representable problem**
(Katz–Mazur 8.1.6, case 4). Let the finite group `H` act on a representable moduli problem `𝒫` which
is affine over `Ell/B`. Then the formation of the coarse moduli scheme of `𝒫/H` commutes with every
base change `p : B' ⟶ B` such that the order of `H` is invertible on `B'`. -/
theorem isPullback_baseChangeMap_of_representableBy [Finite H]
    [Scheme.IsInvertibleOn (Nat.card H) B'] (hP : K.relRep.HasProperty @IsAffineHom)
    {U : EllObj B} (R : P.RepresentableBy U) {P₁' : ModuliProblem B'}
    (C₁' : CoarseModuliData P₁') (e' : P₁' ≅ P'.restrict p) :
    IsPullback (C₁'.baseChangeMap C' e'.hom) C₁'.structureMap C'.structureMap p := by
  obtain ⟨C, _⟩ := exists_coarseModuliData K.relRep hP
  obtain ⟨C₁, _⟩ := exists_coarseModuliData (K.relRep.restrict p) (hP.restrict p)
  exact K.isPullback_baseChangeMap_of_isInvertibleOn C' hP
    (CoarseModuliData.isPullback_baseChangeMap_of_representableBy R C₁ C (Iso.refl _)) C₁' e'

end BaseChange

end KatzMazurQuotientData

/-- **The coarse moduli scheme of a quotient problem is the quotient over `B`** (Katz–Mazur 8.1.5),
in terms of classifying morphisms: there are an action `ρ` of `H` on `M(𝒫)` over `B` and a morphism
`q : M(𝒫) ⟶ M(𝒫/H)` over `B`, compatible with the action on `𝒫`, with `𝒫 ⟶ 𝒫/H` and with the
classifying morphisms, such that `q` is the categorical quotient by `ρ` in schemes over `B`. They
are the morphisms of `KatzMazurQuotientData.isCategoricalQuotient_overHomMk_map`. -/
theorem coarseModuli_quotient {H : Type w} [Monoid H] (K : KatzMazurQuotientData P P' H)
    (C : CoarseModuliData P) (C' : CoarseModuliData P') :
    ∃ (ρ : H →* Aut (Over.mk C.structureMap))
      (q : Over.mk C.structureMap ⟶ Over.mk C'.structureMap),
      (∀ (h : H) X α, C.classify X α ≫ (ρ h).asIso.hom.left =
        C.classify X ((K.act h).asIso.hom.app _ α)) ∧
      (∀ X α, C.classify X α ≫ q.left = C'.classify X (K.q.app _ α)) ∧
        CategoryTheory.IsCategoricalQuotient ρ q :=
  ⟨_, _, by simp, by simp, K.isCategoricalQuotient_overHomMk_map C C'⟩

end TauCeti.AlgebraicGeometry.ModuliProblem
