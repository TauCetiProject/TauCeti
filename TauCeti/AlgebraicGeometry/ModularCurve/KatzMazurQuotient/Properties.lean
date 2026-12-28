/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Free
public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.UniversalProperty
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.InvariantDescent
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Sheaf
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Existence
import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover
import TauCeti.AlgebraicGeometry.Morphisms.Integral.FieldPoints

/-!
# Properties of Katz–Mazur quotients by finite groups

Let a finite group `H` act on a relatively representable moduli problem `𝒫`, affine over `Ell/B`,
and let `q : 𝒫 ⟶ 𝒫/H` be a quotient in the sense of Katz and Mazur
(`ModuliProblem.KatzMazurQuotientData`). By definition, the morphism `𝒫_U ⟶ (𝒫/H)_U` is the
categorical quotient of the scheme `𝒫_U` by `H` when `U` represents a moduli problem which is étale
and surjective over `Ell/B`. This file proves some of the properties stated in Katz–Mazur 7.1.3 over
an arbitrary elliptic curve `E/S`: `(𝒫/H)_{E/S}` is affine over `S`, the morphism
`𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is integral and surjective, and finite if `𝒫` is locally of finite type, its
fibres over fields are the orbits of `H`, and it is an étale `H`-torsor if `H` acts freely. The
existence of `𝒫/H` when `H` does not act freely, the case where the order of `H` is invertible, the
finiteness of `𝒫/H` over a noetherian base and its normality are not treated here.

The properties hold over `U`, as `𝒫_U` is affine over the base of `U` and its categorical quotient
is the quotient constructed from the invariant affine opens. They descend from `U` to `E/S`, since
the formation of `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` commutes with base change and `E/S` and `U` have a common
base change which is an étale covering of `S`.

For an arbitrary `E/S`, the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` need not be the categorical quotient by
`H`, because the formation of invariants does not commute with base change. It is if `H` acts
freely.

## Main results

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.hasProperty_isAffineHom_relRep'`:
  the quotient `𝒫/H` is affine over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isIntegralHom_mapRep_q_left`,
  `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.surjective_mapRep_q_left`: the
  morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is integral and surjective.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isFinite_mapRep_q_left`: it is
  finite if `𝒫` is locally of finite type over `Ell/B`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.q_app_eq_iff_exists_act_app_eq`:
  two `𝒫`-structures on an elliptic curve over a field have the same image in `𝒫/H` exactly when
  they are in the same orbit of `H`.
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
  (K : KatzMazurQuotientData P P' H) (hP : K.relRep.HasProperty @IsAffineHom)

/-! ### Properties which descend from a rigidifier -/

variable (B) in
/-- There is a rigidifier whose representing morphisms are surjective, flat and quasi-compact, so
that properties of morphisms which satisfy fpqc descent descend along them. -/
private theorem exists_representableBy_surjective_inf_flat_inf_quasiCompact :
    ∃ (Q : ModuliProblem B) (U : EllObj B) (D : Q.RelRepData), Nonempty (Q.RepresentableBy U) ∧
      D.HasProperty @Etale ∧ D.HasProperty @Surjective ∧
        D.HasProperty (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  obtain ⟨Q, U, D, hR, he, hs, hq⟩ := exists_representableBy_etale_surjective_quasiCompact B
  exact ⟨Q, U, D, hR, he, hs, D.hasProperty_iff.mpr fun X ↦
    have := D.hasProperty_iff.mp he X
    ⟨⟨D.hasProperty_iff.mp hs X, inferInstance⟩, D.hasProperty_iff.mp hq X⟩⟩

/-- If `𝒫_U ⟶ (𝒫/H)_U` is a categorical quotient by `H`, it is the projection to the quotient
`𝒫_U/H` followed by an isomorphism. -/
private theorem exists_projection_comp_iso_hom_eq {U : EllObj B}
    (hU : CategoryTheory.IsCategoricalQuotient (K.relRep.schemeAction K.act U)
      (K.relRep.mapRep K.relRep' K.q U).left) :
    ∃ e : InvariantQuotient.quotient (K.relRep.schemeAction K.act U) ≅ (K.relRep'.rep U).left,
      InvariantQuotient.projection _ (hP.hasInvariantAffineCover_of_isAffineHom K.act U) ≫ e.hom =
        (K.relRep.mapRep K.relRep' K.q U).left :=
  have hc := (InvariantQuotient.isCategoricalQuotient_projection
    (hP.hasInvariantAffineCover_of_isAffineHom K.act U)).nonempty_isColimit.some
  ⟨hc.coconePointUniqueUpToIso hU.nonempty_isColimit.some,
    hc.comp_coconePointUniqueUpToIso_hom hU.nonempty_isColimit.some (SingleObj.star H)⟩

include hP

/-- **The quotient of an affine moduli problem is affine** (Katz–Mazur 7.1.3): if `𝒫` is affine over
`Ell/B`, so is `𝒫/H`. -/
theorem hasProperty_isAffineHom_relRep' : K.relRep'.HasProperty @IsAffineHom := by
  obtain ⟨Q, U, D, ⟨R⟩, he, hs, hc⟩ :=
    exists_representableBy_surjective_inf_flat_inf_quasiCompact B
  refine (K.relRep'.hasProperty_iff_of_representableBy R D hc).mpr ?_
  -- over `U`, the representing scheme of `𝒫/H` is the quotient of the one of `𝒫`
  obtain ⟨e, hπ⟩ := K.exists_projection_comp_iso_hom_eq hP
    (K.isCategoricalQuotient_of_representableBy R D he hs)
  have hhom : (K.relRep'.rep U).hom = e.inv ≫ K.relRep.quotientToBase K.act U := by
    rw [Iso.eq_inv_comp]
    refine InvariantQuotient.hom_ext (hP.hasInvariantAffineCover_of_isAffineHom K.act U) ?_
    rw [reassoc_of% hπ, Over.w, projection_quotientToBase]
  have := isAffineHom_quotientToBase K.act hP U
  rw [hhom]
  infer_instance

/-- **Properties of quotient projections pass to `𝒫 ⟶ 𝒫/H`.** Let `W` be a property of morphisms of
schemes which is stable under base change and descends along surjective, flat, quasi-compact
morphisms. If the projections `𝒫_{E/S} ⟶ 𝒫_{E/S}/H` to the quotients of the representing schemes
have the property `W`, so do the morphisms `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}`. -/
theorem mapRep_q_left_mem {W : MorphismProperty Scheme.{u}} [W.IsStableUnderBaseChange]
    [W.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact)]
    (hW : ∀ X : EllObj B, W (InvariantQuotient.projection (K.relRep.schemeAction K.act X)
      (hP.hasInvariantAffineCover_of_isAffineHom K.act X))) (X : EllObj B) :
    W (K.relRep.mapRep K.relRep' K.q X).left := by
  obtain ⟨Q, U, D, ⟨R⟩, he, hs, hc⟩ :=
    exists_representableBy_surjective_inf_flat_inf_quasiCompact B
  have : MorphismProperty.IsStableUnderBaseChange (@Surjective.{u} ⊓ @Flat) := .inf
  have : MorphismProperty.IsStableUnderBaseChange (@Surjective.{u} ⊓ @Flat ⊓ @QuasiCompact) := .inf
  refine (forall_mapRep_left_iff_of_representableBy D K.q R hc).mpr ?_ X
  obtain ⟨e, hπ⟩ := K.exists_projection_comp_iso_hom_eq hP
    (K.isCategoricalQuotient_of_representableBy R D he hs)
  rw [← hπ, W.cancel_right_of_respectsIso]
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
  obtain ⟨r, hr⟩ : ∃ r, r ≫ X.baseChangeFunctor.map (K.relRep.mapRep K.relRep' K.q X) = c :=
    ⟨EllObj.Hom.lift _ c x hx, EllObj.Hom.lift_comp _ _ _ _⟩
  refine ⟨P.map r.op (K.relRep.universal X), ?_⟩
  rw [NatTrans.naturality_apply, ← map_baseChangeFunctor_map_mapRep (D' := K.relRep'),
    ← Functor.map_comp_apply, ← op_comp, hr, map_classify_universal]

/-- `q_app_eq_iff_exists_act_app_eq` over an algebraically closed field, where the elliptic curve is
a fibre of a representing object of a moduli problem which is étale and surjective over `Ell/B`. -/
private theorem exists_act_app_eq_of_isAlgClosed [IsAlgClosed k]
    {α β : P.obj (op (⟨_, b, E⟩ : EllObj B))} (hαβ : K.q.app _ α = K.q.app _ β) :
    ∃ h : H, (K.act h).asIso.hom.app _ α = β := by
  obtain ⟨Q, U, D, ⟨R⟩, he, hs, -⟩ := exists_representableBy_etale_surjective_quasiCompact B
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
    EllObj.comp_base] at hq
  have hσ := hP.hasInvariantAffineCover_of_isAffineHom K.act U
  obtain ⟨e, hπ⟩ := K.exists_projection_comp_iso_hom_eq hP
    (K.isCategoricalQuotient_of_representableBy R D he hs)
  obtain ⟨h, hh⟩ := InvariantQuotient.exists_comp_eq_of_comp_projection_eq hσ
    (x₁ := (K.relRep.classify g α).base) (x₂ := (K.relRep.classify g β).base) <| by
      rw [e.eq_comp_inv.mpr hπ]
      exact congr($hq ≫ _)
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
