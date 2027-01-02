/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Properties
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
import TauCeti.AlgebraicGeometry.ModularCurve.KatzMazurQuotient.Affine
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.Existence
import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Projections
import TauCeti.AlgebraicGeometry.Quotient.FiniteGroup.Glued.BaseChange

/-!
# Base change of Katz–Mazur quotients

Let a finite group `H` act on a relatively representable moduli problem `𝒫`, affine over `Ell/B`,
and let `𝒫/H` be a quotient in the sense of Katz and Mazur (`ModuliProblem.KatzMazurQuotientData`).
Its formation is compared with two kinds of base change.

For an elliptic curve `E/S`, there is a morphism `𝒫_{E/S}/H ⟶ (𝒫/H)_{E/S}` from the quotient of the
representing scheme (`KatzMazurQuotientData.quotientToRep`). It is always a universal homeomorphism,
and it is an isomorphism if the order of `H` is invertible on `S` (Katz–Mazur 7.1.3).

For a morphism `p : B' ⟶ B`, there is a comparison morphism `(𝒫|_{B'})/H ⟶ (𝒫/H)|_{B'}` of moduli
problems over `Ell/B'` (`KatzMazurQuotientData.restrictComparison`). On representing schemes it is
always a universal homeomorphism, so it is surjective and radicial. It is an isomorphism if `p` is
flat, if the order of `H` is invertible on `B'`, or if `H` acts freely (Katz–Mazur 7.1.4).

The isomorphisms come from base change of rings of invariants along an explicit morphism. Let `U`
represent a rigidifying moduli problem, so that `(𝒫/H)_U` is the quotient `𝒫_U/H` by definition.
Then `E/S` and `U` have a common base change `Y`, which is an étale covering of `S`. Over `Y`, the
morphism `𝒫_Y ⟶ (𝒫/H)_Y` is the base change of the projection `𝒫_U ⟶ 𝒫_U/H` along
`(𝒫/H)_Y ⟶ (𝒫/H)_U`. It is a categorical quotient if this last morphism is flat or the order of `H`
is invertible, and the assertion descends from `Y` to `S`. Flatness of `𝒫_{E/S}` over `S` would not
suffice. The universal homeomorphisms come from the description of the fibres of
`𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` over fields as the orbits of `H`.

## Main definitions

* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.restrictComparison`: the morphism
  `(𝒫|_{B'})/H ⟶ (𝒫/H)|_{B'}`.

## Main results

* `ModuliProblem.KatzMazurQuotientData.isUniversalHomeomorphism_quotientToRep`:
  the morphism `𝒫_{E/S}/H ⟶ (𝒫/H)_{E/S}` is a universal homeomorphism.
* `ModuliProblem.KatzMazurQuotientData.isCategoricalQuotient_mapRep_q_left_of_isInvertibleOn`: if
  the order of `H` is invertible on `S`, then `(𝒫/H)_{E/S}` is the quotient of `𝒫_{E/S}` by `H`.
* `ModuliProblem.KatzMazurQuotientData.isCategoricalQuotient_mapRep_q_left_map`: if `p` is flat or
  the order of `H` is invertible on `B'`, the restriction of `𝒫/H` along `p` is the quotient of the
  restriction of `𝒫`.
* `TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData.isIso_restrictComparison`: in these
  cases, and if `H` acts freely, the comparison morphism is an isomorphism.
* `ModuliProblem.KatzMazurQuotientData.isUniversalHomeomorphism_mapRep_restrictComparison`: in
  general, it is a universal homeomorphism on representing schemes.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 7.1.3 and 7.1.4.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry

universe u w

namespace TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData

open RelRepData

variable {B : Scheme.{u}} {P P' : ModuliProblem B} {H : Type w} [Group H] [Finite H]
  (K : KatzMazurQuotientData P P' H)

/-! ### The quotients of the representing schemes -/

variable (hP : K.relRep.HasProperty @IsAffineHom)

include hP

/-- The morphisms `quotientToRep` are compatible with flat base change: for an arrow `f` of `Ell/B`
with flat morphism of bases, the morphism for the source is the base change of that for the
target. -/
theorem isPullback_quotientToRep_of_flat {X Y : EllObj B} (f : X ⟶ Y) [Flat f.base] :
    IsPullback ((quotientFunctor K.act hP).map f) (K.quotientToRep X) (K.quotientToRep Y)
      (K.relRep'.repBaseChange f) :=
  .of_bot
    (by simpa [K.quotientToRep_hom hP] using isPullback_quotientFunctor_map_of_flat K.act hP f)
    (InvariantQuotient.hom_ext (hP.hasInvariantAffineCover_of_isAffineHom K.act X) (by simp))
    (K.relRep'.isPullback f)

/-- **The geometric fibres of `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` are the orbits of `H`** (Katz–Mazur 7.1.3):
two points of `𝒫_{E/S}` with values in a field which have the same image in `(𝒫/H)_{E/S}` differ by
the action of an element of `H`. -/
theorem exists_comp_schemeAction_eq {X : EllObj B} {k : Type u} [Field k]
    {x₁ x₂ : Spec (.of k) ⟶ (K.relRep.rep X).left}
    (hx : x₁ ≫ (K.relRep.mapRep K.relRep' K.q X).left =
      x₂ ≫ (K.relRep.mapRep K.relRep' K.q X).left) :
    ∃ h : H, x₁ ≫ (K.relRep.schemeAction K.act X h).asIso.hom = x₂ := by
  -- the two points correspond to `𝒫`-structures on an elliptic curve over `k`
  let T : Over X.base := Over.mk (x₁ ≫ (K.relRep.rep X).hom)
  let t₁ : T ⟶ K.relRep.rep X := Over.homMk x₁
  let t₂ : T ⟶ K.relRep.rep X := Over.homMk x₂ (by
    rw [← Over.w (K.relRep.mapRep K.relRep' K.q X), ← reassoc_of% hx, Over.w]; rfl)
  have hq := congrArg (K.relRep'.representableBy X).homEquiv
    (Over.OverMorphism.ext hx : t₁ ≫ K.relRep.mapRep K.relRep' K.q X = t₂ ≫ _)
  rw [homEquiv_comp_mapRep, homEquiv_comp_mapRep] at hq
  obtain ⟨h, hh⟩ := (K.q_app_eq_iff_exists_act_app_eq hP (b := T.hom ≫ X.structureMap)
    (E := X.curve.baseChange T.hom)).mp hq
  have key : t₁ ≫ K.relRep.mapRep K.relRep (K.act h).asIso.hom X = t₂ :=
    (K.relRep.representableBy X).homEquiv.injective ((homEquiv_comp_mapRep _ _ _).trans hh)
  exact ⟨h, by rw [schemeAction_asIso_hom]; exact congrArg CommaMorphism.left key⟩

/-- **The morphism `𝒫_{E/S}/H ⟶ (𝒫/H)_{E/S}` is a universal homeomorphism** (Katz–Mazur 7.1.3), for
every elliptic curve `E/S`. In particular it is integral, and bijective on points with values in an
algebraically closed field. -/
theorem isUniversalHomeomorphism_quotientToRep (X : EllObj B) :
    IsUniversalHomeomorphism (K.quotientToRep X) := by
  have := K.isIntegralHom_mapRep_q_left hP X
  have := K.surjective_mapRep_q_left hP X
  rw [quotientToRep_def]
  exact InvariantQuotient.isUniversalHomeomorphism_desc _ _ fun _ _ _ _ _ ↦
    K.exists_comp_schemeAction_eq hP

/-- **A criterion for `(𝒫/H)_{E/S}` to be the quotient of `𝒫_{E/S}`.** Suppose that `U` is an object
of `Ell/B` over which `𝒫 ⟶ 𝒫/H` is the categorical quotient by `H` on representing schemes, and
that an fpqc covering `Y` of `X = (E/S)` has an arrow `a` to `U`. If `a` is flat on bases, or if the
order of `H` is invertible on `S`, then `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is the categorical quotient by
`H`. -/
theorem isCategoricalQuotient_mapRep_q_left_of_hom {X Y U : EllObj B} (f : Y ⟶ X)
    [Surjective f.base] [Flat f.base] [QuasiCompact f.base] (a : Y ⟶ U)
    (hU : CategoryTheory.IsCategoricalQuotient (K.relRep.schemeAction K.act U)
      (K.relRep.mapRep K.relRep' K.q U).left)
    (h : Flat a.base ∨ Scheme.IsInvertibleOn (Nat.card H) X.base) :
    CategoryTheory.IsCategoricalQuotient (K.relRep.schemeAction K.act X)
      (K.relRep.mapRep K.relRep' K.q X).left := by
  have := (K.isIso_quotientToRep_iff hP U).mpr hU
  have hσ := hP.hasInvariantAffineCover_of_isAffineHom K.act U
  -- over `Y`, the morphism is the base change of the projection `𝒫_U ⟶ 𝒫_U/H`
  have hsq : IsPullback (K.relRep.repBaseChange a) (K.relRep.mapRep K.relRep' K.q Y).left
      (InvariantQuotient.projection _ hσ) (K.relRep'.repBaseChange a ≫ inv (K.quotientToRep U)) :=
    (isPullback_mapRep_left K.q a).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (asIso (K.quotientToRep U)).symm (by simp) (by simp)
      (by rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq,
        projection_quotientToRep])
      (by rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv])
  have hY := InvariantQuotient.isCategoricalQuotient_of_isPullback_projection hσ (h.imp
      (fun _ ↦ have : Flat (K.relRep'.repBaseChange a) :=
          MorphismProperty.of_isPullback (K.relRep'.isPullback a).flip ‹_›
        inferInstance)
      fun (_ : Scheme.IsInvertibleOn (Nat.card H) X.base) ↦
        .of_hom ((K.relRep'.rep Y).hom ≫ f.base)) hsq
    (K.relRep.schemeAction_asIso_hom_comp_repBaseChange K.act · a)
    fun h ↦ schemeAction_asIso_hom_comp_mapRep_left (K.act_asIso_hom_comp_q h) Y
  -- being an isomorphism descends along the covering `𝒫'_Y ⟶ 𝒫'_X`
  rw [← K.isIso_quotientToRep_iff hP] at hY ⊢
  have hcov : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{u})
      (K.relRep'.repBaseChange f) :=
    have h := (K.relRep'.isPullback f).flip
    ⟨⟨MorphismProperty.of_isPullback h ‹_›, MorphismProperty.of_isPullback h ‹_›⟩,
      MorphismProperty.of_isPullback h ‹_›⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := .isomorphisms Scheme.{u})
    (K.isPullback_quotientToRep_of_flat hP f).flip hcov hY

/-- **The quotient is computed on every representing scheme if the order of `H` is invertible**
(Katz–Mazur 7.1.3): if the order of `H` is invertible on `S`, then `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` is the
categorical quotient by `H` in schemes. -/
theorem isCategoricalQuotient_mapRep_q_left_of_isInvertibleOn (X : EllObj B)
    [Scheme.IsInvertibleOn (Nat.card H) X.base] :
    CategoryTheory.IsCategoricalQuotient (K.relRep.schemeAction K.act X)
      (K.relRep.mapRep K.relRep' K.q X).left := by
  obtain ⟨Q, U, D, ⟨R⟩, he, hs, hq⟩ := exists_representableBy_etale_surjective_quasiCompact B
  let f := X.baseChangeFunctorHom (D.rep X)
  have hf : f.base = (D.rep X).hom := EllObj.baseChangeFunctorHom_base _
  have : Surjective f.base := hf ▸ D.hasProperty_iff.mp hs X
  have : Etale f.base := hf ▸ D.hasProperty_iff.mp he X
  have : QuasiCompact f.base := hf ▸ D.hasProperty_iff.mp hq X
  exact K.isCategoricalQuotient_mapRep_q_left_of_hom hP f (R.homEquiv.symm (D.universal X))
    (K.isCategoricalQuotient_of_representableBy R D he hs) (.inr ‹_›)

/-! ### Change of the base scheme -/

section Restrict

variable {B' : Scheme.{u}} (p : B' ⟶ B)

/-- Let `p : B' ⟶ B` be a morphism which is flat, or such that the order of `H` is invertible on
`B'`. If `U` is an object of `Ell/B'` representing a moduli problem which is étale and surjective
over `Ell/B'`, then `𝒫_U ⟶ (𝒫/H)_U` is the categorical quotient by `H`. This is the hypothesis of
`KatzMazurQuotientData.restrict`. -/
theorem isCategoricalQuotient_mapRep_q_left_map
    (h : Flat p ∨ Scheme.IsInvertibleOn (Nat.card H) B') ⦃Q : ModuliProblem B'⦄ ⦃U : EllObj B'⦄
    (R : Q.RepresentableBy U) (DQ : Q.RelRepData) (he : DQ.HasProperty @Etale)
    (_ : DQ.HasProperty @Surjective) :
    CategoryTheory.IsCategoricalQuotient
      (K.relRep.schemeAction K.act ((EllObj.map p).obj U))
      (K.relRep.mapRep K.relRep' K.q ((EllObj.map p).obj U)).left := by
  rcases h with _ | _
  · -- a rigidifier `V` over `B` and `U` have a common covering `W` in `Ell/B'`
    obtain ⟨Q₀, V, D, ⟨R₀⟩, he₀, hs₀, hq₀⟩ := exists_representableBy_etale_surjective_quasiCompact B
    obtain ⟨W, a₁, a₂, hW⟩ := exists_span_of_representableBy R (restrictRepresentableBy p R₀) DQ
      (D.restrict p)
    -- instance search does not find isomorphism invariance of these properties by itself
    have : MorphismProperty.RespectsIso @Flat.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : MorphismProperty.RespectsIso @QuasiCompact.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have hf₀ : D.HasProperty @Flat := he₀.mono fun _ _ f (_ : Etale f) ↦ inferInstance
    have hf : DQ.HasProperty @Flat := he.mono fun _ _ f (_ : Etale f) ↦ inferInstance
    have : Surjective ((EllObj.map p).map a₁).base := (hW @Surjective).1 (hs₀.restrict p)
    have : Flat ((EllObj.map p).map a₁).base := (hW @Flat).1 (hf₀.restrict p)
    have : QuasiCompact ((EllObj.map p).map a₁).base := (hW @QuasiCompact).1 (hq₀.restrict p)
    have : Flat ((EllObj.map p).map a₂).base := (hW @Flat).2 hf
    refine K.isCategoricalQuotient_mapRep_q_left_of_hom hP ((EllObj.map p).map a₁)
      ((EllObj.map p).map a₂ ≫ V.pullbackHom p)
      (K.isCategoricalQuotient_of_representableBy R₀ D he₀ hs₀) (.inl ?_)
    rw [EllObj.comp_base]
    infer_instance
  · have : Scheme.IsInvertibleOn (Nat.card H) ((EllObj.map p).obj U).base := .of_hom U.structureMap
    exact K.isCategoricalQuotient_mapRep_q_left_of_isInvertibleOn hP _

omit hP

variable {P₁ : ModuliProblem B'} (K₁ : KatzMazurQuotientData (P.restrict p) P₁ H)
  (hK₁ : K₁.act = restrictAction p K.act)

/-- The **comparison morphism** `(𝒫|_{B'})/H ⟶ (𝒫/H)|_{B'}` from the quotient of the restriction of
`𝒫` along `p : B' ⟶ B` to the restriction of the quotient. It is the unique morphism compatible with
the quotient morphisms (`q_comp_restrictComparison`). -/
noncomputable def restrictComparison : P₁ ⟶ P'.restrict p :=
  K₁.desc (K.relRep'.restrict p) (Functor.whiskerLeft (EllObj.map p).op K.q) fun h ↦ by
    rw [hK₁, restrictAction_asIso_hom, ← Functor.whiskerLeft_comp, act_asIso_hom_comp_q]

omit [Finite H] in
/-- The quotient morphism of the restriction of `𝒫` followed by the comparison morphism is the
restriction of the quotient morphism of `𝒫`. -/
@[reassoc (attr := simp)]
theorem q_comp_restrictComparison :
    K₁.q ≫ K.restrictComparison p K₁ hK₁ = Functor.whiskerLeft (EllObj.map p).op K.q :=
  K₁.q_comp_desc _ _ _

omit [Finite H] in
/-- **The comparison morphism is an isomorphism if the restriction of `𝒫/H` is a quotient of the
restriction of `𝒫`** (Katz–Mazur 7.1.4). The hypothesis holds if `p` is flat or if the order of `H`
is invertible on `B'` (`isCategoricalQuotient_mapRep_q_left_map`), and if the action is free
(`isCategoricalQuotient_mapRep_q_left_of_actsFreely`). -/
theorem isIso_restrictComparison
    (h : ∀ ⦃Q : ModuliProblem B'⦄ ⦃U : EllObj B'⦄ (_ : Q.RepresentableBy U) (DQ : Q.RelRepData),
      DQ.HasProperty @Etale → DQ.HasProperty @Surjective →
        CategoryTheory.IsCategoricalQuotient (K.relRep.schemeAction K.act ((EllObj.map p).obj U))
          (K.relRep.mapRep K.relRep' K.q ((EllObj.map p).obj U)).left) :
    IsIso (K.restrictComparison p K₁ hK₁) := by
  have he : K₁.act = (K.restrict p h).act := by rw [hK₁, restrict_act]
  have : K.restrictComparison p K₁ hK₁ = (K₁.iso (K.restrict p h) he).hom :=
    K₁.hom_ext (K.relRep'.restrict p) (by simp)
  rw [this]
  infer_instance

include hP in
/-- **The comparison morphism is a universal homeomorphism on representing schemes** (Katz–Mazur
7.1.4), for every `p : B' ⟶ B`: for every elliptic curve `E/S` over a `B'`-scheme, the morphism
`((𝒫|_{B'})/H)_{E/S} ⟶ (𝒫/H)_{E/S}` is a universal homeomorphism. In particular it is surjective and
universally injective. -/
theorem isUniversalHomeomorphism_mapRep_restrictComparison (X : EllObj B') :
    IsUniversalHomeomorphism
      (K₁.relRep'.mapRep (K.relRep'.restrict p) (K.restrictComparison p K₁ hK₁) X).left := by
  have : MorphismProperty.RespectsIso @IsAffineHom :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let D := K.relRep.restrict p
  have hP₁ : K₁.relRep.HasProperty @IsAffineHom := (hasProperty_congr D _ _).mp (hP.restrict p)
  -- `q` is the morphism `𝒫_{E/S} ⟶ (𝒫/H)_{E/S}` of `K`, so it is integral and surjective, and its
  -- fibres over fields are the orbits of `H`
  let q := (D.mapRep (K.relRep'.restrict p) (Functor.whiskerLeft (EllObj.map p).op K.q) X).left
  have hq : q = (K.relRep.mapRep K.relRep' K.q ((EllObj.map p).obj X)).left :=
    congrArg CommaMorphism.left (mapRep_restrict p K.q X)
  have : IsIntegralHom q := hq ▸ K.isIntegralHom_mapRep_q_left hP ((EllObj.map p).obj X)
  have : Surjective q := hq ▸ K.surjective_mapRep_q_left hP ((EllObj.map p).obj X)
  have horbit {k : Type u} [Field k] (x₁ x₂ : Spec (.of k) ⟶ (D.rep X).left)
      (hx : x₁ ≫ q = x₂ ≫ q) :
      ∃ h, x₁ ≫ (D.schemeAction (restrictAction p K.act) X h).asIso.hom = x₂ := by
    rw [schemeAction_restrict]
    exact K.exists_comp_schemeAction_eq hP (hq ▸ hx)
  -- `i` identifies the representing schemes of `𝒫` in `K₁` with those in `K`, equivariantly
  let i := (K₁.relRep.mapRep D (𝟙 _) X).left
  let r := (K₁.relRep.mapRep (K.relRep'.restrict p)
    (Functor.whiskerLeft (EllObj.map p).op K.q) X).left
  have hi (h : H) : (K₁.relRep.schemeAction K₁.act X h).asIso.hom ≫ i =
      i ≫ (D.schemeAction (restrictAction p K.act) X h).asIso.hom := by
    rw [schemeAction_asIso_hom, schemeAction_asIso_hom, ← Over.comp_left, ← Over.comp_left,
      mapRep_comp_mapRep, mapRep_comp_mapRep, hK₁, Category.comp_id, Category.id_comp]
  have hr : i ≫ q = r := by
    rw [← Over.comp_left, mapRep_comp_mapRep, Category.id_comp]
  have hinv (h : H) : (K₁.relRep.schemeAction K₁.act X h).asIso.hom ≫ r = r :=
    schemeAction_asIso_hom_comp_mapRep_left (by
      rw [hK₁, restrictAction_asIso_hom, ← Functor.whiskerLeft_comp, act_asIso_hom_comp_q]) X
  have : IsIntegralHom r := hr ▸ inferInstance
  have : Surjective r := hr ▸ inferInstance
  have hdesc := InvariantQuotient.isUniversalHomeomorphism_desc r hinv fun k _ _ x₁ x₂ hx ↦ by
    obtain ⟨h, hh⟩ := horbit (x₁ ≫ i) (x₂ ≫ i) (by rw [Category.assoc, Category.assoc, hr, hx])
    exact ⟨h, by rw [← cancel_mono i, Category.assoc, hi, ← hh, Category.assoc]⟩
  -- the quotient of the representing scheme maps to both quotients by universal homeomorphisms
  have hc : K₁.quotientToRep X ≫
      (K₁.relRep'.mapRep (K.relRep'.restrict p) (K.restrictComparison p K₁ hK₁) X).left =
        InvariantQuotient.desc _ r hinv := by
    refine InvariantQuotient.hom_ext (hP₁.hasInvariantAffineCover_of_isAffineHom K₁.act X) ?_
    rw [projection_quotientToRep_assoc, InvariantQuotient.projection_desc, ← Over.comp_left,
      mapRep_comp_mapRep, q_comp_restrictComparison]
  have := K₁.isUniversalHomeomorphism_quotientToRep hP₁ X
  rw [← hc] at hdesc
  exact .of_comp_surjective (K₁.quotientToRep X) _

end Restrict

end TauCeti.AlgebraicGeometry.ModuliProblem.KatzMazurQuotientData
