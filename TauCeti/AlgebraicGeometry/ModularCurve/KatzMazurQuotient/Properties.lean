/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.UniversalProperty
public import TauCeti.AlgebraicGeometry.ModularCurve.Normal
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.InvariantDescent
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Sheaf
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Smooth
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Existence
import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.Normal

/-!
# Properties of Katz–Mazur quotients by finite groups

Let a finite group `H` act on a relatively representable moduli problem `𝒫`, affine over `Ell/B`,
and let `q : 𝒫 ⟶ 𝒫/H` be a quotient in the sense of Katz and Mazur
(`ModuliProblem.KatzMazurQuotientData`). By definition, the morphism `𝒫_U ⟶ (𝒫/H)_U` is the
categorical quotient of the scheme `𝒫_U` by `H` when `U` represents a moduli problem which is étale
and surjective over `Ell/B`. This file proves some of the properties stated in Katz–Mazur 7.1.3 over
an arbitrary elliptic curve `E/S`: `(𝒫/H)_{E/S}` is affine over `S`, the morphism
`𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is integral and surjective, and finite if `𝒫` is locally of finite type, its
fibres over fields are the orbits of `H`, and it is an étale `H`-torsor if `H` acts freely. Moreover
`𝒫/H` is normal if `𝒫` is, and finite over `Ell/B` if `𝒫` is and `B` is locally Noetherian.

The properties hold over `U`, as `𝒫_U` is affine over the base of `U` and its categorical quotient
is the quotient constructed from the invariant affine opens. They descend from `U` to `E/S`, since
the formation of `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` commutes with base change and `E/S` and `U` have a common
base change which is an étale covering of `S`.

For an arbitrary `E/S`, the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` need not be the categorical quotient by
`H`, because the formation of invariants does not commute with base change. It is if `H` acts
freely. In general it factors through a morphism `𝒫_{E/S}/H ⟶ (𝒫/H)_{E/S}`, which is studied in
`TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.BaseChange`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.quotientToRep`: the morphism
  `𝒫_{E/S}/H ⟶ (𝒫/H)_{E/S}`.

## Main results

* `ModuliProblem.KatzMazurQuotientData.hasProperty_relRep'_of_quotientToBase`: a property of
  morphisms which descends along fpqc coverings holds for `𝒫/H` over `Ell/B` if it holds for the
  quotients `𝒫_U/H` when `U` represents a rigidifier.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.hasProperty_isAffineHom_relRep'`:
  the quotient `𝒫/H` is affine over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isNormal_relRep'`: if `𝒫` is
  normal, so is `𝒫/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.hasProperty_isFinite_relRep'`:
  if `B` is locally Noetherian and `𝒫` is finite over `Ell/B`, so is `𝒫/H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isIntegralHom_mapRep_q_left`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.surjective_mapRep_q_left`: the
  morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is integral and surjective.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isFinite_mapRep_q_left`: it is
  finite if `𝒫` is locally of finite type over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.q_app_eq_iff_exists_act_app_eq`:
  two `𝒫`-structures on an elliptic curve over a field have the same image in `𝒫/H` exactly when
  they are in the same orbit of `H`.
* `ModuliProblem.KatzMazurQuotientData.exists_comp_schemeAction_eq`: two points of `𝒫_{E/S}` with
  values in a field and the same image in `(𝒫/H)_{E/S}` are in the same orbit of `H`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.q_app_surjective_of_isAlgClosed`:
  over an algebraically closed field, every `𝒫/H`-structure comes from a `𝒫`-structure.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isoFreeQuotient`: if `H` acts
  freely, `𝒫/H` is the moduli problem `ModuliProblem.freeQuotient`. Consequently
  `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is an étale `H`-torsor
  (`KatzMazurQuotientData.etale_mapRep_q_left_of_actsFreely`,
  `KatzMazurQuotientData.isPullback_mapRep_q_left_of_actsFreely`) and the categorical quotient by
  `H`, for every `E/S`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 7.1.3.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u w

namespace TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData

open RelRepData

variable {B : Scheme.{u}} {P P' : ModuliProblem B} {H : Type w} [Group H] [Finite H]
  (K : KatzMazurQuotientData P P' H)

/-! ### The quotients of the representing schemes -/

/-- The morphism `𝒫_{E/S}/H ⟶ (𝒫/H)_{E/S}` from the quotient of the scheme representing `𝒫` to the
scheme representing `𝒫/H`, induced by the quotient morphism `𝒫 ⟶ 𝒫/H`. -/
noncomputable def quotientToRep (X : EllObj B) :
    InvariantQuotient.quotient (K.relRep.schemeAction K.act X) ⟶ (K.relRep'.rep X).left :=
  InvariantQuotient.desc _ (K.relRep.mapRep K.relRep' K.q X).left
    fun h ↦ schemeAction_asIso_hom_comp_mapRep_left (K.act_asIso_hom_comp_q h) X

/-- The morphism `quotientToRep` is induced by `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}`. -/
theorem quotientToRep_def (X : EllObj B) :
    K.quotientToRep X = InvariantQuotient.desc _ (K.relRep.mapRep K.relRep' K.q X).left
      fun h ↦ schemeAction_asIso_hom_comp_mapRep_left (K.act_asIso_hom_comp_q h) X :=
  (rfl)

/-- The projection `𝒫_{E/S} ⟶ 𝒫_{E/S}/H` followed by `quotientToRep` is the morphism
`𝒫_{E/S} ⟶ (𝒫/H)_{E/S}`. -/
@[reassoc (attr := simp)]
theorem projection_quotientToRep (X : EllObj B)
    (h : InvariantQuotient.HasInvariantAffineCover (K.relRep.schemeAction K.act X)) :
    InvariantQuotient.projection _ h ≫ K.quotientToRep X =
      (K.relRep.mapRep K.relRep' K.q X).left :=
  InvariantQuotient.projection_desc _ _ _

variable (hP : K.relRep.HasProperty @IsAffineHom)

include hP

/-- The morphism `quotientToRep` is a morphism over the base of `X`. -/
@[reassoc (attr := simp)]
theorem quotientToRep_hom (X : EllObj B) :
    K.quotientToRep X ≫ (K.relRep'.rep X).hom = K.relRep.quotientToBase K.act X :=
  InvariantQuotient.hom_ext (hP.hasInvariantAffineCover_of_isAffineHom K.act X) (by simp)

/-- The morphisms `quotientToRep` are natural in `X`: they are compatible with the morphisms of
quotients and of representing schemes induced by an arrow of `Ell/B`. -/
@[reassoc (attr := simp)]
theorem quotientFunctor_map_quotientToRep {X Y : EllObj B} (f : X ⟶ Y) :
    (quotientFunctor K.act hP).map f ≫ K.quotientToRep Y =
      K.quotientToRep X ≫ K.relRep'.repBaseChange f :=
  InvariantQuotient.hom_ext (hP.hasInvariantAffineCover_of_isAffineHom K.act X) (by simp)

/-- The morphism `𝒫_{E/S}/H ⟶ (𝒫/H)_{E/S}` is an isomorphism exactly when `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}`
is a categorical quotient by `H`. -/
theorem isIso_quotientToRep_iff (X : EllObj B) : IsIso (K.quotientToRep X) ↔
    CategoryTheory.IsCategoricalQuotient (K.relRep.schemeAction K.act X)
      (K.relRep.mapRep K.relRep' K.q X).left := by
  have hσ := hP.hasInvariantAffineCover_of_isAffineHom K.act X
  have h := InvariantQuotient.isCategoricalQuotient_projection hσ
  rw [← K.projection_quotientToRep X hσ]
  exact ⟨fun _ ↦ h.comp_isIso _, h.isIso_of_comp⟩

/-! ### Properties which descend from a rigidifier -/

/-- There is a rigidifier `U` over which the representing scheme of `𝒫/H` is the quotient of the one
of `𝒫`, that is, over which `quotientToRep` is an isomorphism. -/
private theorem exists_representableBy_isIso_quotientToRep :
    ∃ (Q : ModuliProblem B) (U : EllObj B) (D : Q.RelRepData), Nonempty (Q.RepresentableBy U) ∧
      D.HasProperty @Etale ∧ D.HasProperty @Surjective ∧
        D.HasProperty (@Surjective ⊓ @Flat ⊓ @QuasiCompact) ∧ IsIso (K.quotientToRep U) := by
  obtain ⟨Q, U, D, ⟨R⟩, he, hs, hq⟩ := exists_representableBy_etale_surjective_quasiCompact B
  exact ⟨Q, U, D, ⟨R⟩, he, hs,
    (hs.inf (he.mono fun _ _ f (_ : Etale f) ↦ (inferInstance : Flat f))).inf hq,
    (K.isIso_quotientToRep_iff hP U).mpr (K.isCategoricalQuotient_of_representableBy R D he hs)⟩

/-- **Properties of the quotients `𝒫_U/H` pass to `𝒫/H`.** Let `W` be a property of morphisms of
schemes which is stable under base change and descends along surjective, flat, quasi-compact
morphisms. If `𝒫_U/H` has the property `W` over the base of `U` whenever `U` represents a moduli
problem which is étale and surjective over `Ell/B`, then `𝒫/H` has the property `W` over
`Ell/B`. -/
theorem hasProperty_relRep'_of_quotientToBase {W : MorphismProperty Scheme.{u}}
    [W.IsStableUnderBaseChange] [W.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (hW : ∀ ⦃Q : ModuliProblem B⦄ ⦃U : EllObj B⦄ (_ : Q.RepresentableBy U) (D : Q.RelRepData),
      D.HasProperty @Etale → D.HasProperty @Surjective → W (K.relRep.quotientToBase K.act U)) :
    K.relRep'.HasProperty W := by
  obtain ⟨Q, U, D, ⟨R⟩, he, hs, hc, _⟩ := K.exists_representableBy_isIso_quotientToRep hP
  refine (K.relRep'.hasProperty_iff_of_representableBy R D hc).mpr ?_
  rw [← W.cancel_left_of_respectsIso (K.quotientToRep U), K.quotientToRep_hom hP]
  exact hW R D he hs

/-- **The quotient of an affine moduli problem is affine** (Katz–Mazur 7.1.3): if `𝒫` is affine over
`Ell/B`, so is `𝒫/H`. -/
theorem hasProperty_isAffineHom_relRep' : K.relRep'.HasProperty @IsAffineHom :=
  K.hasProperty_relRep'_of_quotientToBase hP fun _ U _ _ _ _ ↦ isAffineHom_quotientToBase K.act hP U

/-- **The quotient of a normal moduli problem is normal** (Katz–Mazur 7.1.3): if `𝒫` is normal and
affine over `Ell/B`, then `𝒫/H` is normal. -/
theorem isNormal_relRep' (hn : K.relRep.IsNormal) : K.relRep'.IsNormal := by
  obtain ⟨Q, U, D, ⟨R⟩, he, hs, -, _⟩ := K.exists_representableBy_isIso_quotientToRep hP
  have := K.relRep.isNormal_def.mp hn R D he
  exact (K.relRep'.isNormal_iff_of_representableBy R D he hs).mpr
    (.of_isOpenImmersion (inv (K.quotientToRep U)))

omit hP in
/-- **The quotient of a finite moduli problem over a locally Noetherian base is finite** (Katz–Mazur
7.1.3): if `B` is locally Noetherian and `𝒫` is finite over `Ell/B`, then `𝒫/H` is finite over
`Ell/B`. -/
theorem hasProperty_isFinite_relRep' [IsLocallyNoetherian B]
    (hfin : K.relRep.HasProperty @IsFinite) : K.relRep'.HasProperty @IsFinite := by
  refine K.hasProperty_relRep'_of_quotientToBase
    (hfin.mono fun _ _ f (_ : IsFinite f) ↦ inferInstance) fun _ U R D he _ ↦ ?_
  have := D.smoothOfRelativeDimension_one_structureMap he R
  have : Smooth U.structureMap := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian U.base := LocallyOfFiniteType.isLocallyNoetherian U.structureMap
  exact hfin.isFinite_quotientToBase K.act U

/-- **Properties of quotient projections pass to `𝒫 ⟶ 𝒫/H`.** Let `W` be a property of morphisms of
schemes which is stable under base change and descends along surjective, flat, quasi-compact
morphisms. If the projections `𝒫_{E/S} ⟶ 𝒫_{E/S}/H` to the quotients of the representing schemes
have the property `W`, so do the morphisms `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}`. -/
theorem mapRep_q_left_mem {W : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
    [W.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (hW : ∀ X : EllObj B, W (InvariantQuotient.projection (K.relRep.schemeAction K.act X)
      (hP.hasInvariantAffineCover_of_isAffineHom K.act X))) (X : EllObj B) :
    W (K.relRep.mapRep K.relRep' K.q X).left := by
  obtain ⟨Q, U, D, ⟨R⟩, -, -, hc, _⟩ := K.exists_representableBy_isIso_quotientToRep hP
  have : MorphismProperty.IsStableUnderBaseChange (@Surjective.{u} ⊓ @Flat) := .inf
  have : MorphismProperty.IsStableUnderBaseChange (@Surjective.{u} ⊓ @Flat ⊓ @QuasiCompact) := .inf
  refine (forall_mapRep_left_iff_of_representableBy D K.q R hc).mpr ?_ X
  rw [← K.projection_quotientToRep U (hP.hasInvariantAffineCover_of_isAffineHom K.act U),
    W.cancel_right_of_respectsIso]
  exact hW U

/-- The morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is integral. -/
theorem isIntegralHom_mapRep_q_left (X : EllObj B) :
    IsIntegralHom (K.relRep.mapRep K.relRep' K.q X).left :=
  K.mapRep_q_left_mem hP (W := @IsIntegralHom) (fun _ ↦ inferInstance) X

/-- The morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is surjective. -/
theorem surjective_mapRep_q_left (X : EllObj B) :
    Surjective (K.relRep.mapRep K.relRep' K.q X).left :=
  K.mapRep_q_left_mem hP (W := @Surjective) (fun _ ↦ inferInstance) X

/-- **The projection to `𝒫/H` is finite** (Katz–Mazur 7.1.3) if `𝒫` is affine and locally of finite
type over `Ell/B`: for every `E/S`, the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is finite. -/
theorem isFinite_mapRep_q_left (hft : K.relRep.HasProperty @LocallyOfFiniteType) (X : EllObj B) :
    IsFinite (K.relRep.mapRep K.relRep' K.q X).left :=
  K.mapRep_q_left_mem hP (W := @IsFinite) (fun Y ↦
    have := K.relRep.hasProperty_iff.mp hft Y
    InvariantQuotient.isFinite_projection_of_locallyOfFiniteType _ (K.relRep.rep Y).hom
      (K.relRep.schemeAction_asIso_hom_comp_hom K.act Y)) X

/-! ### Structures over fields -/

section Field

variable {k : Type u} [Field k] {b : Spec (.of k) ⟶ B}
  {E : EllipticCurveGeom (Spec (.of k))}

/-- Over an algebraically closed field, every `𝒫/H`-structure comes from a `𝒫`-structure. -/
theorem q_app_surjective_of_isAlgClosed [IsAlgClosed k] :
    Function.Surjective (K.q.app (op (⟨_, b, E⟩ : EllObj B))) := by
  intro γ
  let X : EllObj B := ⟨_, b, E⟩
  -- the section of `(𝒫/H)_{E/k}` given by `γ` lifts to a section of `𝒫_{E/k}`
  let c := K.relRep'.classify (𝟙 X) γ
  have := K.isIntegralHom_mapRep_q_left hP X
  have := K.surjective_mapRep_q_left hP X
  obtain ⟨x, hx⟩ := (K.relRep.mapRep K.relRep' K.q X).left.exists_comp_eq_of_isIntegralHom c.base
  -- the base of `X.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`, so
  -- `x` is a morphism to the base of the base change of `X` to `𝒫_{E/k}`
  obtain ⟨r, hr⟩ : ∃ r, r ≫ X.baseChangeFunctor.map (K.relRep.mapRep K.relRep' K.q X) = c :=
    ⟨EllObj.Hom.lift _ c x ((congrArg (x ≫ ·) (EllObj.baseChangeFunctor_map_base _ _)).trans hx),
      EllObj.Hom.lift_comp _ _ _ _⟩
  refine ⟨P.map r.op (K.relRep.universal X), ?_⟩
  rw [NatTrans.naturality_apply, ← map_baseChangeFunctor_map_mapRep (D' := K.relRep'),
    ← Functor.map_comp_apply, ← op_comp, hr, map_classify_universal]

/-- `q_app_eq_iff_exists_act_app_eq` over an algebraically closed field, where the elliptic curve is
a fibre of a representing object of a moduli problem which is étale and surjective over `Ell/B`. -/
private theorem exists_act_app_eq_of_isAlgClosed [IsAlgClosed k]
    {α β : P.obj (op (⟨_, b, E⟩ : EllObj B))} (hαβ : K.q.app _ α = K.q.app _ β) :
    ∃ h : H, (K.act h).asIso.hom.app _ α = β := by
  obtain ⟨Q, U, D, ⟨R⟩, he, hs, -, _⟩ := K.exists_representableBy_isIso_quotientToRep hP
  have hf : D.HasProperty @Flat := he.mono fun _ _ f (_ : Etale f) ↦ inferInstance
  have hl : D.HasProperty @LocallyOfFinitePresentation :=
    he.mono fun _ _ f (_ : Etale f) ↦ inferInstance
  -- the elliptic curve is a fibre of `U`, by a morphism `g`
  obtain ⟨r, -⟩ := (D.isFppfLocallyPullback_universal R hf hl hs K.relRep α)
    |>.exists_map_eq_of_isAlgClosed
  let g := r ≫ U.baseChangeFunctorHom (K.relRep.rep U)
  -- the points of `𝒫_U` classifying `α` and `β` have the same image in the quotient
  have hq := congr($(congrArg (K.relRep'.classify g) hαβ).base)
  rw [← classify_comp_baseChangeFunctor_map_mapRep (D := K.relRep),
    ← classify_comp_baseChangeFunctor_map_mapRep (D := K.relRep), EllObj.comp_base,
    EllObj.comp_base, EllObj.baseChangeFunctor_map_base] at hq
  have hσ := hP.hasInvariantAffineCover_of_isAffineHom K.act U
  have horbit (x₁ x₂ : Spec (.of k) ⟶ (K.relRep.rep U).left)
      (hx : x₁ ≫ (K.relRep.mapRep K.relRep' K.q U).left =
        x₂ ≫ (K.relRep.mapRep K.relRep' K.q U).left) :=
    InvariantQuotient.exists_comp_eq_of_comp_projection_eq hσ (x₁ := x₁) (x₂ := x₂) <| by
      rw [← cancel_mono (K.quotientToRep U), Category.assoc, Category.assoc,
        projection_quotientToRep, hx]
  -- the base of `U.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
  obtain ⟨h, hh⟩ := horbit (K.relRep.classify g α).base (K.relRep.classify g β).base hq
  refine ⟨h, ?_⟩
  have : K.relRep.classify g ((K.act h).asIso.hom.app _ α) = K.relRep.classify g β := by
    refine EllObj.hom_ext_of_comp (U.baseChangeFunctorHom (K.relRep.rep U)) (by
      rw [classify_comp_baseChangeFunctorHom, classify_comp_baseChangeFunctorHom]) ?_
    rw [← hh, ← classify_comp_baseChangeFunctor_map_mapRep (D := K.relRep), EllObj.comp_base,
      schemeAction_asIso_hom, EllObj.baseChangeFunctor_map_base]
    -- the base of `U.baseChangeFunctor.obj T` is `T.left` by definition of `baseChangeFunctor`
    rfl
  rw [← K.relRep.map_classify_universal g ((K.act h).asIso.hom.app _ α), this,
    map_classify_universal]

/-- **The fibres of `𝒫 ⟶ 𝒫/H` over fields are the orbits of `H`** (Katz–Mazur 7.1.3): two
`𝒫`-structures on an elliptic curve over a field have the same image in `𝒫/H` exactly when an
element of `H` carries one to the other. -/
theorem q_app_eq_iff_exists_act_app_eq {α β : P.obj (op (⟨_, b, E⟩ : EllObj B))} :
    K.q.app _ α = K.q.app _ β ↔ ∃ h : H, (K.act h).asIso.hom.app _ α = β := by
  refine ⟨fun hαβ ↦ ?_, ?_⟩
  · -- the element of `H` which exists over an algebraic closure works over `k`, as `𝒫`-structures
    -- are determined by their pull-backs to the algebraic closure
    let X : EllObj B := ⟨_, b, E⟩
    let t := Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
    let X' : EllObj B := ⟨_, t ≫ b, E.baseChange t⟩
    -- `X'` is the base change of `X` along `t` by definition of `baseChangeFunctor`
    let f : X' ⟶ X := X.baseChangeFunctorHom (Over.mk t)
    have hf : f.base = t := EllObj.baseChangeFunctorHom_base _
    have : IsFpqcCover f.base := hf ▸ inferInstanceAs (IsFpqcCover t)
    have hαβ' : K.q.app (op X') (P.map f.op α) = K.q.app (op X') (P.map f.op β) := by
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hαβ]
    obtain ⟨h, hh⟩ := K.exists_act_app_eq_of_isAlgClosed hP hαβ'
    refine ⟨h, (K.relRep.isSheafFor_singleton f).isSeparatedFor.ext ?_⟩
    rintro _ _ ⟨⟩
    exact (NatTrans.naturality_apply _ _ _).symm.trans hh
  · rintro ⟨h, rfl⟩
    rw [← NatTrans.comp_app_apply, K.act_asIso_hom_comp_q]

/-- **The geometric fibres of `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` are the orbits of `H`** (Katz–Mazur 7.1.3):
two points of `𝒫_{E/S}` with values in a field which have the same image in `(𝒫/H)_{E/S}` differ by
the action of an element of `H`. -/
theorem exists_comp_schemeAction_eq {X : EllObj B} {x₁ x₂ : Spec (.of k) ⟶ (K.relRep.rep X).left}
    (hx : x₁ ≫ (K.relRep.mapRep K.relRep' K.q X).left =
      x₂ ≫ (K.relRep.mapRep K.relRep' K.q X).left) :
    ∃ h : H, x₁ ≫ (K.relRep.schemeAction K.act X h).asIso.hom = x₂ := by
  -- the two points correspond to `𝒫`-structures on an elliptic curve over `k`
  let T : Over X.base := Over.mk (x₁ ≫ (K.relRep.rep X).hom)
  let t₁ : T ⟶ K.relRep.rep X := Over.homMk x₁
  let t₂ : T ⟶ K.relRep.rep X := Over.homMk x₂ (by
    rw [← Over.w (K.relRep.mapRep K.relRep' K.q X), ← reassoc_of% hx, Over.w]
    exact (Over.mk_hom _).symm)
  have hq := congrArg (K.relRep'.representableBy X).homEquiv
    (Over.OverMorphism.ext hx : t₁ ≫ K.relRep.mapRep K.relRep' K.q X = t₂ ≫ _)
  rw [homEquiv_comp_mapRep, homEquiv_comp_mapRep] at hq
  -- `X.baseChangeFunctor.obj T` is the elliptic curve `X.curve.baseChange T.hom` over `T.left`, by
  -- definition of `baseChangeFunctor`, so `hq` and `hh` are about structures on this curve
  obtain ⟨h, hh⟩ := (K.q_app_eq_iff_exists_act_app_eq hP (b := T.hom ≫ X.structureMap)
    (E := X.curve.baseChange T.hom)).mp hq
  have key : t₁ ≫ K.relRep.mapRep K.relRep (K.act h).asIso.hom X = t₂ :=
    (K.relRep.representableBy X).homEquiv.injective ((homEquiv_comp_mapRep _ _ _).trans hh)
  exact ⟨h, by simpa [t₁, t₂, schemeAction_asIso_hom] using congr(($key).left)⟩

end Field

/-! ### Free actions -/

section Free

variable (hfree : ActsFreely K.act)

/-- **The quotient by a free action.** If `H` acts freely on `𝒫`, every Katz–Mazur quotient `𝒫/H` is
isomorphic to the moduli problem `ModuliProblem.freeQuotient`, whose representing schemes are the
quotients `𝒫_{E/S}/H`, by the isomorphism compatible with the projections
(`q_comp_isoFreeQuotient_hom`). -/
noncomputable def isoFreeQuotient : P' ≅ freeQuotient hP hfree :=
  K.iso (katzMazurQuotientDataOfFree hP hfree) (by simp)

/-- The quotient morphism followed by `isoFreeQuotient` is the projection. -/
@[reassoc (attr := simp)]
theorem q_comp_isoFreeQuotient_hom :
    K.q ≫ (K.isoFreeQuotient hP hfree).hom = freeQuotientπ hP hfree := by
  rw [isoFreeQuotient, q_comp_iso_hom, katzMazurQuotientDataOfFree_q]

/-- The projection followed by the inverse of `isoFreeQuotient` is the quotient morphism. -/
@[reassoc (attr := simp)]
theorem freeQuotientπ_comp_isoFreeQuotient_inv :
    freeQuotientπ hP hfree ≫ (K.isoFreeQuotient hP hfree).inv = K.q := by
  rw [Iso.comp_inv_eq, q_comp_isoFreeQuotient_hom]

include hfree

/-- If `H` acts freely on `𝒫`, the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is the projection to the
quotient `𝒫_{E/S}/H` followed by an isomorphism. -/
private theorem mapRep_q_left_eq (X : EllObj B) :
    (K.relRep.mapRep K.relRep' K.q X).left =
      (K.relRep.mapRep (freeQuotientRelRepData hP hfree) (freeQuotientπ hP hfree) X).left ≫
        ((freeQuotientRelRepData hP hfree).mapRep K.relRep'
          (K.isoFreeQuotient hP hfree).inv X).left := by
  rw [← Over.comp_left, mapRep_comp_mapRep, freeQuotientπ_comp_isoFreeQuotient_inv]

/-- **The quotient by a free action is computed on every representing scheme** (Katz–Mazur 7.1.3):
if `H` acts freely on `𝒫`, then for every `E/S` the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is the
categorical quotient by `H` in schemes. -/
theorem isCategoricalQuotient_mapRep_q_left_of_actsFreely (X : EllObj B) :
    CategoryTheory.IsCategoricalQuotient (K.relRep.schemeAction K.act X)
      (K.relRep.mapRep K.relRep' K.q X).left := by
  rw [K.mapRep_q_left_eq hP hfree]
  exact (isCategoricalQuotient_mapRep_freeQuotientπ hP hfree X).comp_isIso _

/-- **The projection to the quotient by a free action is étale** (Katz–Mazur 7.1.3): if `H` acts
freely on `𝒫`, then for every `E/S` the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is étale. -/
theorem etale_mapRep_q_left_of_actsFreely (X : EllObj B) :
    Etale (K.relRep.mapRep K.relRep' K.q X).left := by
  have := etale_mapRep_freeQuotientπ_left hP hfree X
  rw [K.mapRep_q_left_eq hP hfree]
  infer_instance

/-- If `H` acts freely on `𝒫`, the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is finite. In contrast to
`isFinite_mapRep_q_left`, no finiteness condition on `𝒫` is needed. -/
theorem isFinite_mapRep_q_left_of_actsFreely (X : EllObj B) :
    IsFinite (K.relRep.mapRep K.relRep' K.q X).left := by
  have := isFinite_mapRep_freeQuotientπ_left hP hfree X
  rw [K.mapRep_q_left_eq hP hfree]
  infer_instance

/-- **The projection to the quotient by a free action is an `H`-torsor** (Katz–Mazur 7.1.3): the
identity and the action of `h` on the component of `h` exhibit `∐_h 𝒫_{E/S}` as the kernel pair of
`𝒫_{E/S} ⟶ (𝒫/H)_{E/S}`. -/
theorem isPullback_mapRep_q_left_of_actsFreely (X : EllObj B) :
    IsPullback (Sigma.desc fun _ : H ↦ 𝟙 (K.relRep.rep X).left)
      (Sigma.desc fun h : H ↦ (K.relRep.schemeAction K.act X h).asIso.hom)
      (K.relRep.mapRep K.relRep' K.q X).left (K.relRep.mapRep K.relRep' K.q X).left :=
  (isPullback_mapRep_freeQuotientπ_left hP hfree X).of_iso (.refl _) (.refl _) (.refl _)
    (asIso ((freeQuotientRelRepData hP hfree).mapRep K.relRep'
      (K.isoFreeQuotient hP hfree).inv X).left) (by simp) (by simp)
    (by simp [K.mapRep_q_left_eq hP hfree]) (by simp [K.mapRep_q_left_eq hP hfree])

end Free

end TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData
