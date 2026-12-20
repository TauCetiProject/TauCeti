/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Tower.Principalization
public import TauCeti.AlgebraicGeometry.Blowup.Tower.RegularPoint
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.RegularLocalRing.Defs
import TauCeti.AlgebraicGeometry.Birational.Irreducible
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.Cohomology
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Blowup.Point.ExceptionalCurve
import TauCeti.AlgebraicGeometry.Blowup.Pullback
import TauCeti.AlgebraicGeometry.Blowup.Regular
import TauCeti.AlgebraicGeometry.Descent.Contraction
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.Fibers.Composition
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Modification.IsoLocus
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.RingTheory.Ideal.AffineBlowup.RegularPair
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.Topology.KrullDimension.Basic

/-!
# Factoring surface modifications through a centre point blowup

Let `f : X ⟶ Y` be a modification (proper birational morphism) between regular Noetherian integral
schemes of dimension at most two. For every point `y` in the centre `f.centre`, `f` factors through
the blowup of `Y` at `y` (`AlgebraicGeometry.Scheme.Hom.exists_blowupLift_of_mem_centre`).

The proof follows Hartshorne V.5.3 / Stacks 0C5R: principalization yields a minimal-length regular
point tower over `X` mapping to the blowup of `Y` at `y`. If the tower is nonempty, its last
exceptional curve maps either to a closed point (allowing descent through the last blowup,
contradicting minimality) or onto the generic point of the exceptional curve over `y` (yielding a
transcendental ratio in the stalk there, which by Nakayama makes the composite morphism quasi-finite
at the blown-up point, contradicting that `y` lies in the centre).

As a consequence, every surface modification factors into a finite tower of closed regular point
blowups in a follow-up step.

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_blowupLift_of_mem_centre`

## References

* [The Stacks Project, Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R).
* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 5.3.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Order TopologicalSpace
open TauCeti.AlgebraicGeometry
open TauCeti.Localization (divBy)

attribute [local instance] specializationOrder

universe u

private noncomputable abbrev ptIdeal {Y : Scheme.{u}} (p : Y) : Y.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (X := Y) ⟨closure {p}, isClosed_closure⟩
private noncomputable abbrev blowupRing {R : Type u} [CommRing R] (a g : R) :=
  (Ideal.span {a, g}).affineBlowup a (Localization.Away a)
private noncomputable abbrev blowupPrime {R : Type u} [CommRing R] (a g : R) :
    Ideal (blowupRing a g) := Ideal.span {algebraMap R (blowupRing a g) a}

/-! ### Shared helpers -/
private lemma genericPoint_mem_isoLocus {X Y : Scheme.{u}} [IrreducibleSpace Y]
    (f : X ⟶ Y) [IsModification f] : genericPoint Y ∈ f.isoLocus :=
  let ⟨y, hy⟩ := (IsModification.dense_isoLocus f).nonempty
  (genericPoint_specializes y).mem_open f.isoLocus.isOpen hy
private lemma isIntegral_of_isModification_of_isRegular {X Y : Scheme.{u}} [IrreducibleSpace Y]
    [IsRegular X] (f : X ⟶ Y) [IsModification f] : IsIntegral X := by
  have := (IsModification.birational f).irreducibleSpace
  exact isIntegral_of_irreducibleSpace_of_isReduced X
private lemma coheight_eq_of_isIso_stalkMap {X Y : Scheme.{u}}
    (f : X ⟶ Y) {x : X} [IsIso (f.stalkMap x)] :
    coheight x = coheight (f x) := by
  have h := ringKrullDim_eq_of_ringEquiv (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight] at h
  exact_mod_cast h.symm
private lemma ringKrullDim_stalk_of_mem_centre {X Y : Scheme.{u}} [IsReduced X]
    [IsIntegral Y] [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (hY : topologicalKrullDim Y ≤ 2) (f : X ⟶ Y) [IsModification f] {y : Y} (hy : y ∈ f.centre) :
    ringKrullDim (Y.presheaf.stalk y) = 2 := by
  rw [ringKrullDim_stalk_eq_coheight]
  have h2 : coheight y = 2 := le_antisymm
    (WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim y).trans hY))
    (f.two_le_coheight_of_mem_centre hy)
  rw [h2]; rfl
private lemma support_ptIdeal_ne_top {Y : Scheme.{u}} {p : Y}
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) : (ptIdeal p).support ≠ ⊤ :=
  Scheme.IdealSheafData.support_vanishingIdeal_closure_singleton_ne_top (by rw [hdim]; norm_num)
private lemma maximalIdeal_eq_span_of_not_mem_sq {D : Type*} [CommRing D] [IsDomain D]
    [IsDiscreteValuationRing D] {x : D} (hx : x ∈ maximalIdeal D) (h2 : x ∉ maximalIdeal D ^ 2) :
    Ideal.span {x} = maximalIdeal D := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible D
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (hϖ.maximalIdeal_eq ▸ hx)
  have hu_unit : IsUnit u := by
    by_contra hnu
    exact h2 (hu ▸ sq (maximalIdeal D) ▸ Ideal.mul_mem_mul ((mem_maximalIdeal u).mpr hnu)
      (hϖ.maximalIdeal_eq ▸ Ideal.subset_span rfl))
  rw [hϖ.maximalIdeal_eq, ← hu, Ideal.span_singleton_mul_left_unit hu_unit]
private lemma centre_blowupToBase_ptIdeal {Y : Scheme.{u}} {p : Y}
    (hp : IsClosed ({p} : Set Y)) [IsRegularLocalRing (Y.presheaf.stalk p)]
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) : (ptIdeal p).blowupToBase.centre = {p} := by
  have := Scheme.IdealSheafData.centre_blowupToBase_ker_fromSpecResidueField hp hdim
  rwa [Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p] at this

private lemma stalkMap_comp_congr {A B C D : Scheme.{u}}
    (f₁ : A ⟶ B) (g₁ : B ⟶ D) (f₂ : A ⟶ C) (g₂ : C ⟶ D) (hcomm : f₁ ≫ g₁ = f₂ ≫ g₂)
    {a : A} {b : B} {c : C} {d : D}
    (hb : f₁ a = b) (hc : f₂ a = c) (hd₁ : g₁ b = d) (hd₂ : g₂ c = d) :
    (D.presheaf.stalkCongr (.of_eq hd₁.symm)).hom ≫ g₁.stalkMap b ≫
      (B.presheaf.stalkCongr (.of_eq hb.symm)).hom ≫ f₁.stalkMap a =
    (D.presheaf.stalkCongr (.of_eq hd₂.symm)).hom ≫ g₂.stalkMap c ≫
      (C.presheaf.stalkCongr (.of_eq hc.symm)).hom ≫ f₂.stalkMap a := by
  subst hb hc hd₁
  simp only [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    Category.id_comp]
  rw [← Scheme.Hom.stalkMap_comp f₁ g₁ a, Scheme.Hom.stalkMap_congr_hom _ _ hcomm a,
    Scheme.Hom.stalkMap_comp f₂ g₂ a, TopCat.Presheaf.stalkCongr_hom]; rfl

/-! ### Exceptional generic points and affine blowup charts -/
namespace AlgebraicGeometry.Scheme.IdealSheafData
variable {Y : Scheme.{u}}

private theorem isContraction_blowupToBase_vanishingIdeal [IsLocallyNoetherian Y] {p : Y}
    (hp : IsClosed ({p} : Set Y)) [IsRegularLocalRing (Y.presheaf.stalk p)]
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) :
    IsContraction (ptIdeal p).blowupToBase := by
  have := isContraction_blowupToBase_ker_fromSpecResidueField hp hdim
  rwa [Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p] at this

/-- The generic point of the exceptional projective line over a closed regular surface point `p`. -/
private theorem exists_exceptionalGenericPoint [IsLocallyNoetherian Y] {p : Y}
    (hp : IsClosed ({p} : Set Y)) [IsRegularLocalRing (Y.presheaf.stalk p)]
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) :
    ∃ η : (ptIdeal p).blowup, (ptIdeal p).blowupToBase η = p ∧ coheight η = 1 ∧
      closure {η} = (ptIdeal p).blowupToBase ⁻¹' {p} ∧
      ∀ q : (ptIdeal p).blowup, (ptIdeal p).blowupToBase q = p →
        ¬ IsClosed ({q} : Set (ptIdeal p).blowup) → q = η := by
  suffices hker : let P := (Y.fromSpecResidueField p).ker
      ∃ η : P.blowup, P.blowupToBase η = p ∧ coheight η = 1 ∧
        closure {η} = P.blowupToBase ⁻¹' {p} ∧
        ∀ q : P.blowup, P.blowupToBase q = p → ¬ IsClosed ({q} : Set P.blowup) → q = η by
    change ∃ η : (ptIdeal p).blowup, _
    rw [ptIdeal, ← Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p]; exact hker
  let P := (Y.fromSpecResidueField p).ker; let E := P.comap P.blowupToBase
  have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian P.blowupToBase
  obtain ⟨e, -, -⟩ := exists_blowupExceptionalIsoProjectiveLine_of_closedPoint p hp hdim
  have : IsIntegral E.subscheme := .of_isIso e.hom
  have hEdim : topologicalKrullDim E.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm.trans
      (projectiveLine.isCurveOver (Y.residueField p)).topologicalKrullDim_eq_one
  let η₀ := genericPoint E.subscheme; let η := E.subschemeι η₀
  have hrange : Set.range E.subschemeι = P.blowupToBase ⁻¹' {p} :=
    E.range_subschemeι.trans (P.blowupToBase.coe_support_comap_ker_fromSpecResidueField hp)
  have hηp : P.blowupToBase η = p := by
    change η ∈ P.blowupToBase ⁻¹' {p}; exact hrange ▸ Set.mem_range_self η₀
  have hcl : closure {η} = P.blowupToBase ⁻¹' {p} := by
    rw [← hrange, ← Set.image_univ, ← genericPoint_spec E.subscheme,
      ← E.subschemeι.isClosedEmbedding.closure_image_eq, Set.image_singleton]
  have hco : coheight η = 1 := by
    have hd := P.isEffectiveCartier_comap_blowupToBase.ringKrullDim_stalk_subscheme_add_one η₀
    have h0 : ringKrullDim (E.subscheme.presheaf.stalk η₀) = 0 := by
      rw [ringKrullDim_stalk_eq_coheight,
        (show IsMax η₀ from fun x _ ↦ genericPoint_specializes x).coheight_eq_zero]; rfl
    rw [h0, zero_add, ringKrullDim_stalk_eq_coheight] at hd
    exact WithBot.coe_injective (by simpa using hd)
  refine ⟨η, hηp, hco, hcl, fun q hqp hqncl ↦ ?_⟩
  obtain ⟨w, rfl⟩ : q ∈ Set.range E.subschemeι := hrange.symm ▸ hqp
  have hwncl : ¬ IsClosed ({w} : Set E.subscheme) := fun hw ↦
    hqncl (by simpa only [Set.image_singleton] using
      E.subschemeι.isClosedEmbedding.isClosedMap _ hw)
  refine congrArg E.subschemeι (by_contra fun hne ↦ hwncl ?_)
  have hge : 1 ≤ coheight w := Order.one_le_iff_pos.mpr
    (coheight_pos.mpr (not_isMax_iff.mpr ⟨η₀, lt_of_le_of_ne (genericPoint_specializes w) hne⟩))
  exact TauCeti.isClosed_singleton_of_topologicalKrullDim_le_of_le_coheight hEdim.le hge

/-- On the affine blowup chart `A'[g'/a']` of a regular pair generating `𝔪_{A'}`, `(a')` is a
non-maximal prime contracting to `𝔪_{A'}` and `a' ≠ 0`. -/
private lemma affineBlowup_prime_data
    {A' : Type u} [CommRing A'] [IsLocalRing A']
    {a' g' : A'} (hag : RingTheory.Sequence.IsWeaklyRegular A' [a', g'])
    (hgen : Ideal.span {a', g'} = maximalIdeal A') :
    let B := blowupRing a' g'; let 𝔭 := blowupPrime a' g'
    ∃ (_ : 𝔭.IsPrime), ¬ 𝔭.IsMaximal ∧
      maximalIdeal A' = 𝔭.comap (algebraMap A' B) ∧ algebraMap A' B a' ≠ 0 := by
  let B := blowupRing a' g'; let 𝔭 := blowupPrime a' g'
  have : (Ideal.span {a', g'}).IsMaximal := hgen.symm ▸ maximalIdeal.isMaximal A'
  let := Ideal.Quotient.field (Ideal.span {a', g'})
  let e := Ideal.affineBlowupQuotEquivPolynomial (Localization.Away a') hag
  have : IsDomain (B ⧸ 𝔭) := e.toRingEquiv.toMulEquiv.isDomain _
  have h𝔭 : 𝔭.IsPrime := (Ideal.Quotient.isDomain_iff_prime 𝔭).mp inferInstance
  have h𝔭_nmax : ¬ 𝔭.IsMaximal := fun hmax ↦
    Polynomial.not_isField _ (e.symm.toRingEquiv.toMulEquiv.isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient 𝔭).mp hmax))
  have ha0 : algebraMap A' B a' ≠ 0 := by
    have hreg := Ideal.isRegular_algebraMap_affineBlowup (I := Ideal.span {a', g'}) (a := a')
      (S := Localization.Away a')
    intro h0; exact h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭
      ((hreg.left (show algebraMap A' B a' * 1 = algebraMap A' B a' * 0 by simp [h0])) ▸
        𝔭.zero_mem) isUnit_one)
  have hdiv_mul : (⟨divBy g' a', Ideal.divBy_mem_affineBlowup
      (Ideal.subset_span (Set.mem_insert_of_mem a' rfl))⟩ : B) * algebraMap A' B a' =
      algebraMap A' B g' :=
    Subtype.ext (TauCeti.Localization.divBy_mul_algebraMap (S := Localization.Away a') g' a')
  have hunder : maximalIdeal A' = 𝔭.comap (algebraMap A' B) := by
    refine le_antisymm ?_ (IsLocalRing.le_maximalIdeal fun htop ↦
      h𝔭.ne_top (Ideal.eq_top_of_isUnit_mem 𝔭
        (by simpa using Ideal.mem_comap.mp (Submodule.eq_top_iff'.mp htop 1)) isUnit_one))
    rw [← hgen, Ideal.span_le]; rintro x (rfl | rfl)
    · exact Ideal.subset_span rfl
    · exact show algebraMap A' B x ∈ 𝔭 by
        rw [← hdiv_mul]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  exact ⟨h𝔭, h𝔭_nmax, hunder, ha0⟩

/-- In the residue field of `A'[g'/a']` at `(a')`, `g'/a'` is transcendental over `κ(A')`. -/
private lemma affineBlowup_eval₂_eq_zero
    {A' L : Type u} [CommRing A'] [IsLocalRing A']
    [CommRing L] [IsLocalRing L] {a' g' : A'}
    (hag : RingTheory.Sequence.IsWeaklyRegular A' [a', g'])
    (hgen : Ideal.span {a', g'} = maximalIdeal A') [(blowupPrime a' g').IsPrime]
    [Algebra (blowupRing a' g') L] [IsLocalization.AtPrime L (blowupPrime a' g')]
    (f : A' →+* L) [IsLocalHom f]
    (hf : ∀ x : A', f x = algebraMap (blowupRing a' g') L (algebraMap A' _ x))
    (q : Polynomial (ResidueField A'))
    (hq : q.eval₂ (ResidueField.map f)
      (IsLocalRing.residue L (algebraMap (blowupRing a' g') L
        ⟨divBy g' a', Ideal.divBy_mem_affineBlowup
          (Ideal.subset_span (Set.mem_insert_of_mem a' rfl))⟩)) = 0) : q = 0 := by
  let B := blowupRing a' g'; let 𝔭 := blowupPrime a' g'
  let e := Ideal.affineBlowupQuotEquivPolynomial (Localization.Away a') hag
  let eqF : (A' ⧸ Ideal.span {a', g'}) ≃+* ResidueField A' := Ideal.quotEquivOfEq hgen
  let φ := Polynomial.eval₂RingHom (ResidueField.map f)
    (IsLocalRing.residue L (algebraMap B L ⟨divBy g' a', Ideal.divBy_mem_affineBlowup
      (Ideal.subset_span (Set.mem_insert_of_mem a' rfl))⟩))
  let ψ : (B ⧸ 𝔭) →+* ResidueField L :=
    Ideal.Quotient.lift 𝔭 ((IsLocalRing.residue L).comp (algebraMap B L)) fun b hb ↦ by
      rw [RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff,
        ← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 L]; exact Ideal.mem_map_of_mem _ hb
  have hψ_inj : Function.Injective ψ := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]; intro z hz
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.lift_mk, RingHom.comp_apply,
      IsLocalRing.residue_eq_zero_iff, IsLocalization.AtPrime.to_map_mem_maximal_iff L 𝔭 b] at hz
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hz
  have hfac : φ = ψ.comp (e.symm.toRingHom.comp (Polynomial.mapRingHom eqF.symm.toRingHom)) := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
      have heq : e.symm (Polynomial.C (eqF.symm (IsLocalRing.residue A' x))) =
          Ideal.Quotient.mk 𝔭 (algebraMap A' B x) :=
        (AlgEquiv.symm_apply_eq e).mpr (e.commutes x).symm
      rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
      change φ (Polynomial.C (IsLocalRing.residue A' x)) =
        ψ (e.symm (Polynomial.C (eqF.symm (IsLocalRing.residue A' x))))
      rw [heq]; simp [φ, ψ, ResidueField.map_residue, hf]; rfl
    · have heq : e.symm Polynomial.X = Ideal.Quotient.mk 𝔭
          ⟨divBy g' a', Ideal.divBy_mem_affineBlowup
            (Ideal.subset_span (Set.mem_insert_of_mem a' rfl))⟩ :=
        (AlgEquiv.symm_apply_eq e).mpr
          (Ideal.affineBlowupQuotEquivPolynomial_mk_divBy (Localization.Away a') hag).symm
      rw [RingHom.comp_apply, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
      change φ Polynomial.X = ψ (e.symm Polynomial.X)
      rw [heq]; simp [φ, ψ]
  have h0 : ψ (e.symm (Polynomial.map eqF.symm.toRingHom q)) = 0 :=
    (congrArg (fun k : Polynomial (ResidueField A') →+* ResidueField L ↦ k q) hfac).symm.trans
      (by simpa only [φ, Polynomial.coe_eval₂RingHom] using hq)
  exact Polynomial.map_injective eqF.symm.toRingHom eqF.symm.injective
    (e.symm.injective (hψ_inj (h0.trans (by simp))))

/-- Over a closed point `y`, `P.blowupMap (Y.fromSpecStalk y)` is injective on points over the
closed point of `Spec 𝒪_{Y,y}`. -/
private lemma eq_of_blowupMap_fromSpecStalk_eq {y : Y}
    (hy : IsClosed ({y} : Set Y)) {P : Y.IdealSheafData}
    {x₁ x₂ : (P.comap (Y.fromSpecStalk y)).blowup}
    (hm : P.blowupMap (Y.fromSpecStalk y) x₁ = P.blowupMap (Y.fromSpecStalk y) x₂)
    (hx₁ : (P.comap (Y.fromSpecStalk y)).blowupToBase x₁ = closedPoint (Y.presheaf.stalk y))
    (hx₂ : (P.comap (Y.fromSpecStalk y)).blowupToBase x₂ = closedPoint (Y.presheaf.stalk y)) :
    x₁ = x₂ := by
  let ψ := Y.fromSpecStalk y; let m := P.blowupMap ψ; let q := Spec.map (Y.residue y)
  have : Flat ψ := Flat.of_stalkMap ψ fun z ↦
    RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (ψ.stalkMap z))
  have : IsClosedImmersion (Y.fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp hy
  have hq_pt : q (closedPoint (Y.residueField y)) = closedPoint (Y.presheaf.stalk y) :=
    PrimeSpectrum.ext (by
      change Ideal.comap (Y.residue y).hom (maximalIdeal (Y.residueField y)) =
        maximalIdeal (Y.presheaf.stalk y)
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
      exact IsLocalRing.ker_eq_maximalIdeal (Y.residue y).hom (Y.residue_surjective y))
  have hcomp : IsPullback (pullback.fst (P.comap ψ).blowupToBase q ≫ m)
      (pullback.snd (P.comap ψ).blowupToBase q) P.blowupToBase (Y.fromSpecResidueField y) :=
    (show q ≫ ψ = Y.fromSpecResidueField y from rfl) ▸
      (IsPullback.of_hasPullback (P.comap ψ).blowupToBase q).paste_horiz
        (P.isPullback_blowupMap_of_flat ψ).flip
  have hj_ci : IsClosedImmersion (pullback.fst (P.comap ψ).blowupToBase q ≫ m) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hcomp.flip inferInstance
  obtain ⟨z₁, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (P.comap ψ).blowupToBase) (g := q) x₁ _ (hx₁.trans hq_pt.symm)
  obtain ⟨z₂, hz₂, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (P.comap ψ).blowupToBase) (g := q) x₂ _ (hx₂.trans hq_pt.symm)
  have hz_eq : (pullback.fst (P.comap ψ).blowupToBase q ≫ m) z₁ =
      (pullback.fst (P.comap ψ).blowupToBase q ≫ m) z₂ := by
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hz₁, hz₂, hm]
  exact hz₁.symm.trans ((congrArg (pullback.fst (P.comap ψ).blowupToBase q)
    (hj_ci.isClosedEmbedding.injective hz_eq)).trans hz₂)

/-- Compatibility of stalk maps with `Y.fromSpecStalk y` on an affine chart `Spec B ⟶ Z`. -/
private lemma stalkMap_comp_fromSpecStalk_apply {B : Type u} [CommRing B]
    {Z : Scheme.{u}} {y : Y} [Algebra (Y.presheaf.stalk y) B]
    (b : Z ⟶ Y) (c : Spec (.of B) ⟶ Z)
    (hc : c ≫ b = Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) B)) ≫
      Y.fromSpecStalk y)
    {𝔭 : Ideal B} [𝔭.IsPrime] {η : Z} (hcη : c ⟨𝔭, inferInstance⟩ = η) (hby : b η = y)
    (hunder : maximalIdeal (Y.presheaf.stalk y) = 𝔭.comap (algebraMap (Y.presheaf.stalk y) B))
    (x : Y.presheaf.stalk y) :
    (((Z.presheaf.stalkCongr (.of_eq hcη.symm)).hom ≫ c.stalkMap ⟨𝔭, inferInstance⟩).hom)
      (((Y.presheaf.stalkCongr (.of_eq hby.symm)).hom ≫ b.stalkMap η).hom x) =
      (StructureSheaf.toStalk (CommRingCat.of B) ⟨𝔭, inferInstance⟩).hom
        (algebraMap (Y.presheaf.stalk y) B x) := by
  let R := Y.presheaf.stalk y; let fB : R ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap R B)
  have hpt : Spec.map fB ⟨𝔭, inferInstance⟩ = closedPoint R := PrimeSpectrum.ext hunder.symm
  have hres : (Y.presheaf.stalkCongr (.of_eq Y.fromSpecStalk_closedPoint.symm)).hom ≫
      (Y.fromSpecStalk y).stalkMap (closedPoint R) = (stalkClosedPointIso R).inv :=
    (cancel_mono (stalkClosedPointIso R).hom).mp <| by
      rw [Category.assoc, Iso.inv_hom_id,
        show (Y.fromSpecStalk y).stalkMap (closedPoint R) ≫ (stalkClosedPointIso R).hom =
          Scheme.stalkClosedPointTo (Y.fromSpecStalk y) from rfl,
        Scheme.stalkClosedPointTo_fromSpecStalk y]
      exact (Y.presheaf.stalkCongr (.of_eq Y.fromSpecStalk_closedPoint)).inv_hom_id
  have hst := stalkMap_comp_congr c b (Spec.map fB) (Y.fromSpecStalk y) hc hcη hpt hby
    Y.fromSpecStalk_closedPoint
  have hts : ∀ (q₁ q₂ : PrimeSpectrum R) (hq : q₁ = q₂),
      StructureSheaf.toStalk R q₂ ≫
        ((Spec R).presheaf.stalkCongr (.of_eq hq.symm)).hom = StructureSheaf.toStalk R q₁ := by
    rintro q _ rfl; exact (congrArg (StructureSheaf.toStalk R q ≫ ·)
      ((Spec R).presheaf.stalkSpecializes_refl q)).trans (Category.comp_id _)
  have hlin : (Y.presheaf.stalkCongr (.of_eq hby.symm)).hom ≫ b.stalkMap η ≫
      (Z.presheaf.stalkCongr (.of_eq hcη.symm)).hom ≫ c.stalkMap ⟨𝔭, inferInstance⟩ =
      fB ≫ StructureSheaf.toStalk (CommRingCat.of B) ⟨𝔭, inferInstance⟩ :=
    hst.trans <| (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hres).trans <|
      (congrArg (· ≫ _) (stalkClosedPointIso_inv R)).trans <| (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ _) (hts _ _ hpt)).trans <| stalkMap_toStalk fB ⟨𝔭, inferInstance⟩
  exact congrArg (fun k : R ⟶ _ ↦ k.hom x) hlin

/-- The affine blowup chart of a regular pair at `y` contains the exceptional generic point `η`. -/
private lemma affineBlowup_chart_hits_exceptionalGenericPoint
    {y : Y} (hy : IsClosed ({y} : Set Y))
    {η : (ptIdeal y).blowup}
    (hη_uniq : ∀ q : (ptIdeal y).blowup, (ptIdeal y).blowupToBase q = y →
      ¬ IsClosed ({q} : Set _) → q = η)
    {a g : Y.presheaf.stalk y} (hgen : Ideal.span {a, g} = maximalIdeal (Y.presheaf.stalk y))
    [(blowupPrime a g).IsPrime] (h𝔭_nmax : ¬ (blowupPrime a g).IsMaximal)
    (hunder : maximalIdeal (Y.presheaf.stalk y) =
      (blowupPrime a g).comap (algebraMap (Y.presheaf.stalk y) (blowupRing a g))) :
    ∃ c : Spec (.of (blowupRing a g)) ⟶ (ptIdeal y).blowup,
      c ≫ (ptIdeal y).blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) (blowupRing a g))) ≫
          Y.fromSpecStalk y ∧
      c ⟨blowupPrime a g, inferInstance⟩ = η := by
  let P := ptIdeal y; let R := Y.presheaf.stalk y; let ψ := Y.fromSpecStalk y; let J := P.comap ψ
  have hJ : J = ofIdealSpec (maximalIdeal R) :=
    (equivOfIsAffine (X := Spec R)).toEquiv.injective <| by
      change equivOfIsAffine J = equivOfIsAffine (ofIdealSpec (maximalIdeal R))
      rw [equivOfIsAffine_apply, ofIdealSpec, ← equivOfIsAffine_symm_apply,
        equivOfIsAffine.apply_symm_apply, P.ideal_comap_fromSpecStalk_top y,
        stalkIdeal_vanishingIdeal_closure_singleton_self]
  have ha_mem : a ∈ Ideal.span {a, g} := Ideal.subset_span (Set.mem_insert _ _)
  let B := blowupRing a g; let 𝔭 := blowupPrime a g
  let chart : Spec (.of B) ⟶ J.blowup :=
    affineBlowupι (Localization.Away a) ha_mem ≫
      J.blowupChartSpec (𝟙 (Spec R)) (by simpa [hgen] using hJ)
  let c : Spec (.of B) ⟶ P.blowup := chart ≫ P.blowupMap ψ
  have hchart_base : chart ≫ J.blowupToBase = Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
    rw [Category.assoc, J.blowupChartSpec_blowupToBase]
    exact (congrArg (affineBlowupι (Localization.Away a) ha_mem ≫ ·) (Category.comp_id _)).trans
      (affineBlowupι_toSpecCoeff (Localization.Away a) ha_mem)
  have hc_base : c ≫ P.blowupToBase = Spec.map (CommRingCat.ofHom (algebraMap R B)) ≫ ψ := by
    rw [show c ≫ P.blowupToBase = chart ≫ (P.blowupMap ψ ≫ P.blowupToBase) from
      Category.assoc _ _ _, ← (P.isPullback_blowupMap_of_flat ψ).w, ← Category.assoc, hchart_base]
  have hpt (q : Ideal B) [q.IsPrime] (hq : maximalIdeal R ≤ q.comap (algebraMap R B)) :
      J.blowupToBase (chart ⟨q, inferInstance⟩) = closedPoint R := by
    have h1 := (Scheme.Hom.comp_apply chart J.blowupToBase ⟨q, inferInstance⟩).symm.trans
      (congrArg (fun k ↦ k ⟨q, inferInstance⟩) hchart_base)
    rw [h1]; exact PrimeSpectrum.ext (le_antisymm (IsLocalRing.le_maximalIdeal fun htop ↦
      Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem q
        (by simpa using Ideal.mem_comap.mp (Submodule.eq_top_iff'.mp htop 1))
        isUnit_one)) hq)
  refine ⟨c, hc_base, hη_uniq _ ?_ ?_⟩
  · have h1 := (Scheme.Hom.comp_apply c P.blowupToBase ⟨𝔭, inferInstance⟩).symm.trans
      ((congrArg (fun k ↦ k ⟨𝔭, inferInstance⟩) hc_base).trans (Scheme.Hom.comp_apply _ ψ _))
    rw [h1, show Spec.map (CommRingCat.ofHom (algebraMap R B)) ⟨𝔭, inferInstance⟩ = closedPoint R
      from PrimeSpectrum.ext hunder.symm, Y.fromSpecStalk_closedPoint]
  · obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal 𝔭 Ideal.IsPrime.ne_top'
    have hspec : (⟨𝔭, inferInstance⟩ : Spec (.of B)) ⤳ ⟨𝔪, h𝔪.isPrime⟩ :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hle
    intro hcl
    have heq : c ⟨𝔭, inferInstance⟩ = c ⟨𝔪, h𝔪.isPrime⟩ :=
      (Set.mem_singleton_iff.mp (hcl.closure_eq ▸ (hspec.map c.continuous).mem_closure)).symm
    have hpm : (⟨𝔭, inferInstance⟩ : Spec (.of B)) = ⟨𝔪, h𝔪.isPrime⟩ :=
      chart.isOpenEmbedding.injective
        (eq_of_blowupMap_fromSpecStalk_eq hy heq (hpt 𝔭 hunder.le)
          (hpt 𝔪 (hunder.le.trans (Ideal.comap_mono hle))))
    exact h𝔭_nmax (by rwa [show blowupPrime a g = 𝔪 from congrArg PrimeSpectrum.asIdeal hpm])

/-- From a chart map `α : 𝒪_η →+* B_𝔭` compatible with `bη : R →+* 𝒪_η`, `bη a` generates `𝔪_η`
and the ratio `t` with `bη g = t * bη a` has residue transcendental over `κ(R)`. -/
private lemma regularPair_data_from_chart
    {R S L : Type u} [CommRing R] [IsRegularLocalRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [CommRing L] [IsLocalRing L] {a g : R} (hreg : RingTheory.Sequence.IsWeaklyRegular R [a, g])
    (hgen : Ideal.span {a, g} = maximalIdeal R) [(blowupPrime a g).IsPrime]
    [Algebra (blowupRing a g) L] [IsLocalization.AtPrime L (blowupPrime a g)]
    (ha0 : algebraMap R (blowupRing a g) a ≠ 0)
    (bη : R →+* S) [IsLocalHom bη] (α : S →+* L) [IsLocalHom α]
    (hα_comp : ∀ x : R, α (bη x) = algebraMap (blowupRing a g) L (algebraMap R _ x)) :
    ∃ t : S, Ideal.span {bη a} = maximalIdeal S ∧ bη g = t * bη a ∧
      ∀ q : Polynomial (ResidueField R),
        q.eval₂ (ResidueField.map bη) (IsLocalRing.residue S t) = 0 → q = 0 := by
  let B := blowupRing a g; let 𝔭 := blowupPrime a g
  have hmaxL : maximalIdeal L = Ideal.span {algebraMap B L (algebraMap R B a)} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔭 L, Ideal.map_span, Set.image_singleton]
  have ha_mem : a ∈ Ideal.span {a, g} := Ideal.subset_span (Set.mem_insert _ _)
  have ha_nzd : a ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_right.mpr fun _ hx ↦
    ((RingTheory.Sequence.isWeaklyRegular_cons_iff R a [g]).mp hreg).1
      (by simpa [mul_comm] using hx)
  have : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (Submonoid.powers_le.mpr ha_nzd)
  have : IsDomain L :=
    IsLocalization.isDomain_of_le_nonZeroDivisors L 𝔭.primeCompl_le_nonZeroDivisors
  have ha0' : algebraMap B L (algebraMap R B a) ≠ 0 := fun h ↦
    ha0 (IsLocalization.injective L 𝔭.primeCompl_le_nonZeroDivisors (by simpa using h))
  have hspan_a : Ideal.span {bη a} = maximalIdeal S := by
    refine maximalIdeal_eq_span_of_not_mem_sq
      (map_nonunit bη a ((mem_maximalIdeal a).mp (hgen ▸ ha_mem))) fun h2 ↦ ?_
    have hle : (maximalIdeal S ^ 2).map α ≤ maximalIdeal L ^ 2 := by
      rw [Ideal.map_pow]; exact Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le α) 2
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (by
      have := hle (Ideal.mem_map_of_mem α h2)
      rwa [hmaxL, Ideal.span_singleton_pow, hα_comp] at this)
    have h1 : algebraMap B L (algebraMap R B a) * r = 1 :=
      mul_left_cancel₀ ha0' (by rw [mul_one, ← mul_assoc, ← sq]; exact hr.symm)
    exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem (maximalIdeal L)
      (hmaxL ▸ Ideal.subset_span rfl) (IsUnit.of_mul_eq_one r h1))
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp
    (hspan_a.symm ▸ map_nonunit bη g
      ((mem_maximalIdeal g).mp (hgen ▸ Ideal.subset_span (Set.mem_insert_of_mem _ rfl))))
  refine ⟨t, hspan_a, ht.symm, fun q hq ↦
    affineBlowup_eval₂_eq_zero hreg hgen (α.comp bη) hα_comp q ?_⟩
  have hαt : α t = algebraMap B L
      ⟨divBy g a, Ideal.divBy_mem_affineBlowup (Ideal.subset_span (Set.mem_insert_of_mem a rfl))⟩ :=
    mul_right_cancel₀ ha0' <|
      calc α t * algebraMap B L (algebraMap R B a)
          = α (t * bη a) := by rw [← hα_comp a, map_mul]
        _ = algebraMap B L (algebraMap R B g) := by rw [ht, hα_comp g]
        _ = algebraMap B L ⟨divBy g a, _⟩ * algebraMap B L (algebraMap R B a) := by
            rw [← map_mul]; exact congrArg (algebraMap B L) (Subtype.ext
              (TauCeti.Localization.divBy_mul_algebraMap (S := Localization.Away a) g a).symm)
  have := congrArg (ResidueField.map α) hq
  rwa [map_zero, Polynomial.hom_eval₂, ← ResidueField.map_comp, ResidueField.map_residue,
    hαt] at this

/-- At the generic point `η` of the exceptional projective line over a closed regular surface point
`y`, there is a regular system of parameters `(a, g)` of `𝒪_{Y,y}` such that `a` generates `𝔪_η`
and the ratio `t = g / a` in `𝒪_η` has residue transcendental over `κ(y)`. -/
private theorem exists_regularPair_transcendental_at_exceptionalGenericPoint
    [IsLocallyNoetherian Y] {y : Y} (hy : IsClosed ({y} : Set Y))
    [IsRegularLocalRing (Y.presheaf.stalk y)] (hdim : ringKrullDim (Y.presheaf.stalk y) = 2)
    {η : (ptIdeal y).blowup} (hη_p : (ptIdeal y).blowupToBase η = y) (hη_co : coheight η = 1)
    (hη_uniq : ∀ q : (ptIdeal y).blowup, (ptIdeal y).blowupToBase q = y →
      ¬ IsClosed ({q} : Set _) → q = η) :
    let bη := ((Y.presheaf.stalkCongr (.of_eq hη_p.symm)).hom ≫
      (ptIdeal y).blowupToBase.stalkMap η).hom
    ∃ (a g : Y.presheaf.stalk y) (t : (ptIdeal y).blowup.presheaf.stalk η),
      Ideal.span {a, g} = maximalIdeal (Y.presheaf.stalk y) ∧
      Ideal.span {bη a} = maximalIdeal ((ptIdeal y).blowup.presheaf.stalk η) ∧
      bη g = t * bη a ∧ ∀ q : Polynomial (ResidueField (Y.presheaf.stalk y)),
        q.eval₂ (ResidueField.map bη) (IsLocalRing.residue _ t) = 0 → q = 0 := by
  let P := ptIdeal y; let R := Y.presheaf.stalk y
  obtain ⟨a, g, hgen, hreg, -⟩ := TauCeti.IsRegularLocalRing.exists_regular_pair_maximalIdeal hdim
  obtain ⟨h𝔭, h𝔭_nmax, hunder, ha0⟩ := affineBlowup_prime_data hreg hgen
  let := h𝔭
  obtain ⟨c, hc_base, hc_η⟩ :=
    affineBlowup_chart_hits_exceptionalGenericPoint hy hη_uniq hgen h𝔭_nmax hunder
  have : IsLocallyNoetherian P.blowup := LocallyOfFiniteType.isLocallyNoetherian P.blowupToBase
  have : IsRegularLocalRing (P.blowup.presheaf.stalk η) :=
    isRegularLocalRing_stalk_blowup_vanishingIdeal_closure_singleton hdim hη_p
  have : IsDiscreteValuationRing (P.blowup.presheaf.stalk η) :=
    TauCeti.IsRegularLocalRing.isDiscreteValuationRing_iff_ringKrullDim_eq_one.mpr
      (by rw [ringKrullDim_stalk_eq_coheight, hη_co]; rfl)
  let bη : R →+* P.blowup.presheaf.stalk η :=
    ((Y.presheaf.stalkCongr (.of_eq hη_p.symm)).hom ≫ P.blowupToBase.stalkMap η).hom
  let pB : PrimeSpectrum.Top (blowupRing a g) := ⟨blowupPrime a g, h𝔭⟩
  have : IsLocalization.AtPrime ((structurePresheafInCommRingCat _).stalk pB) pB.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (R := blowupRing a g) pB
  have : IsLocalRing ((structurePresheafInCommRingCat (blowupRing a g)).stalk pB) :=
    IsLocalization.AtPrime.isLocalRing _ pB.asIdeal
  let eη := (P.blowup.presheaf.stalkCongr (.of_eq hc_η.symm)).commRingCatIsoToRingEquiv
  have : IsLocalHom eη.toRingHom := ⟨fun _ h ↦ by simpa using h.map eη.symm.toRingHom⟩
  have : IsLocalHom (c.stalkMap pB).hom := c.toLRSHom.prop pB
  let α : P.blowup.presheaf.stalk η →+* (structurePresheafInCommRingCat _).stalk pB :=
    ((P.blowup.presheaf.stalkCongr (.of_eq hc_η.symm)).hom ≫ c.stalkMap pB).hom
  have : IsLocalHom α := RingHom.isLocalHom_comp (c.stalkMap pB).hom eη.toRingHom
  obtain ⟨t, hspan_a, ht, htr⟩ := regularPair_data_from_chart hreg hgen ha0 bη α
    (fun x ↦ stalkMap_comp_fromSpecStalk_apply P.blowupToBase c hc_base hc_η hη_p hunder x)
  exact ⟨a, g, t, hgen, hspan_a, ht, htr⟩

end AlgebraicGeometry.Scheme.IdealSheafData

/-! ### Nakayama criterion for generating a maximal ideal -/

private lemma linearIndependent_toCotangent_of_transcendental_ratio
    {A B V : Type*} [CommRing A] [CommRing B] [CommRing V]
    [IsLocalRing B] [IsLocalRing V] [IsDomain V]
    (φ : A →+* B) (ψ : B →+* V) [IsLocalHom ψ]
    {a g : A} {t : V} (haB : φ a ∈ maximalIdeal B) (hgB : φ g ∈ maximalIdeal B)
    (ha0 : ψ (φ a) ≠ 0) (hspanV : Ideal.span {ψ (φ a)} = maximalIdeal V)
    (hrel : ψ (φ g) = t * ψ (φ a)) (ht : IsLocalRing.residue V t ∉ Set.range (ResidueField.map ψ)) :
    LinearIndependent (ResidueField B)
      (![Ideal.toCotangent (maximalIdeal B) ⟨φ a, haB⟩,
         Ideal.toCotangent (maximalIdeal B) ⟨φ g, hgB⟩] : Fin 2 → CotangentSpace B) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  rw [Fin.sum_univ_two] at hc
  obtain ⟨b₀, hb₀⟩ := IsLocalRing.residue_surjective (c 0)
  obtain ⟨b₁, hb₁⟩ := IsLocalRing.residue_surjective (c 1)
  have hmem2 : b₀ * φ a + b₁ * φ g ∈ maximalIdeal B ^ 2 := by
    have h0 : Ideal.toCotangent (maximalIdeal B) ⟨b₀ * φ a + b₁ * φ g,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ haB) (Ideal.mul_mem_left _ _ hgB)⟩ = 0 := by
      rw [← hb₀, ← hb₁] at hc
      change (algebraMap B (ResidueField B) b₀) • (maximalIdeal B).toCotangent ⟨φ a, haB⟩ +
        (algebraMap B (ResidueField B) b₁) • (maximalIdeal B).toCotangent ⟨φ g, hgB⟩ = 0 at hc
      rw [algebraMap_smul, algebraMap_smul, ← map_smul, ← map_smul, ← map_add] at hc
      exact hc
    simpa only [Ideal.toCotangent_eq_zero, pow_two] using h0
  have hV2 : ψ (b₀ * φ a + b₁ * φ g) ∈ maximalIdeal V ^ 2 :=
    ((Ideal.map_pow ψ (maximalIdeal B) 2).symm ▸
      Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le ψ) 2) (Ideal.mem_map_of_mem ψ hmem2)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp
    (by rwa [← hspanV, Ideal.span_singleton_pow] at hV2)
  have hmul : (ψ b₀ + ψ b₁ * t) * ψ (φ a) = (r * ψ (φ a)) * ψ (φ a) := by
    rw [add_mul, mul_assoc, ← hrel, ← map_mul, ← map_mul, ← map_add, hr]; ring
  have hres : ResidueField.map ψ (c 0) +
      ResidueField.map ψ (c 1) * IsLocalRing.residue V t = 0 := by
    rw [← hb₀, ← hb₁, ResidueField.map_residue, ResidueField.map_residue, ← map_mul, ← map_add]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr <| by
      rw [mul_right_cancel₀ ha0 hmul, ← hspanV]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hc1 : c 1 = 0 := by
    by_contra h1; refine ht ⟨-c 0 / c 1, ?_⟩
    rw [map_div₀, map_neg]
    exact (div_eq_iff ((map_ne_zero_iff _ (RingHom.injective _)).mpr h1)).mpr
      (by rw [eq_neg_of_add_eq_zero_left hres]; ring)
  have hc0 : c 0 = 0 := by
    rw [hc1, map_zero, zero_mul, add_zero] at hres
    exact (map_eq_zero_iff _ (RingHom.injective _)).mp hres
  intro i; fin_cases i <;> assumption

/-- If `a, g` generate `𝔪_A`, `ψ (φ a)` is a nonzero generator of `𝔪_V`, and `ψ (φ g) = t * ψ (φ a)`
with `residue V t ∉ Set.range (ResidueField.map ψ)`, then `φ` maps `𝔪_A` onto `𝔪_B`. -/
private theorem map_maximalIdeal_eq_of_transcendental_ratio
    {A B V : Type*} [CommRing A] [CommRing B] [CommRing V]
    [IsLocalRing A] [IsRegularLocalRing B] [IsLocalRing V] [IsDomain V]
    (hdim : ringKrullDim B = 2) (φ : A →+* B) [IsLocalHom φ] (ψ : B →+* V) [IsLocalHom ψ]
    {a g : A} (hgen : Ideal.span {a, g} = maximalIdeal A) {t : V} (ha0 : ψ (φ a) ≠ 0)
    (hspanV : Ideal.span {ψ (φ a)} = maximalIdeal V) (hrel : ψ (φ g) = t * ψ (φ a))
    (ht : IsLocalRing.residue V t ∉ Set.range (ResidueField.map ψ)) :
    (maximalIdeal A).map φ = maximalIdeal B := by
  have haB : φ a ∈ maximalIdeal B :=
    map_nonunit φ a ((mem_maximalIdeal a).mp (hgen ▸ Ideal.subset_span (Set.mem_insert _ _)))
  have hgB : φ g ∈ maximalIdeal B :=
    map_nonunit φ g ((mem_maximalIdeal g).mp (hgen ▸
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
  let v : Fin 2 → CotangentSpace B :=
    ![Ideal.toCotangent (maximalIdeal B) ⟨φ a, haB⟩,
      Ideal.toCotangent (maximalIdeal B) ⟨φ g, hgB⟩]
  have hli := linearIndependent_toCotangent_of_transcendental_ratio φ ψ haB hgB ha0 hspanV hrel ht
  have hfin : Module.finrank (ResidueField B) (CotangentSpace B) = 2 := by
    rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
    exact TauCeti.IsRegularLocalRing.spanFinrank_maximalIdeal_eq_two hdim
  have hspan := hli.span_eq_top_of_card_eq_finrank (by simp [hfin])
  have hset : Set.range v = Ideal.toCotangent (maximalIdeal B) ''
      ({⟨φ a, haB⟩, ⟨φ g, hgB⟩} : Set (maximalIdeal B)) := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun hx ↦ hx.elim (fun h ↦ ⟨_, .inl rfl, h⟩) (fun h ↦ ⟨_, .inr rfl, h⟩),
      fun ⟨_, hx, hy⟩ ↦ hx.elim (fun h ↦ .inl (h ▸ hy)) (fun h ↦ .inr (h ▸ hy))⟩
  rw [hset, CotangentSpace.span_image_eq_top_iff] at hspan
  rw [← hgen, Ideal.map_span, Set.image_pair]
  refine le_antisymm (Ideal.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption)) fun x hx ↦ ?_
  have hmem : (⟨x, hx⟩ : maximalIdeal B) ∈ Submodule.span B {⟨φ a, haB⟩, ⟨φ g, hgB⟩} := by
    rw [hspan]; trivial
  exact (Submodule.mem_span_pair.mp hmem).elim fun r ⟨s, hs⟩ ↦
    Ideal.mem_span_pair.mpr ⟨r, s, congrArg Subtype.val hs⟩

/-! ### Single-step factorization through a centre point blowup -/

private lemma not_mem_range_residueField_map_of_transcendental
    {K L M : Type*} [Field K] [Field L] [Field M]
    (φ : K →+* L) (ψ : L →+* M) (hfin : φ.Finite) {t : M}
    (htr : ∀ q : Polynomial K, q.eval₂ (ψ.comp φ) t = 0 → q = 0) :
    t ∉ Set.range ψ := by
  rintro ⟨u, hu⟩
  let := φ.toAlgebra; let := (ψ.comp φ).toAlgebra; let := ψ.toAlgebra
  have : Module.Finite K L := hfin
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (transcendental_iff.mpr htr)
    (hu ▸ (isAlgebraic_algebraMap_iff (RingHom.injective ψ)).mpr (IsAlgebraic.of_finite (R := K) u))

private lemma map_maximalIdeal_eq_of_local_diagram
    {R B V₀ V : Type*} [CommRing R] [CommRing B] [CommRing V₀] [CommRing V]
    [IsLocalRing R] [IsRegularLocalRing B] [IsLocalRing V₀] [IsLocalRing V] [IsDomain V]
    (hdimB : ringKrullDim B = 2) (hdimV : ringKrullDim V ≠ 0)
    (φ : R →+* B) [IsLocalHom φ] (ψ : B →+* V) [IsLocalHom ψ]
    (b₀ : R →+* V₀) [IsLocalHom b₀] (eg : V₀ ≃+* V)
    (hcomp : ψ.comp φ = eg.toRingHom.comp b₀) (hfin : (ResidueField.map φ).Finite)
    {a g : R} {t : V₀} (hgen : Ideal.span {a, g} = maximalIdeal R)
    (hspan : Ideal.span {b₀ a} = maximalIdeal V₀) (hrel : b₀ g = t * b₀ a)
    (htr : ∀ q : Polynomial (ResidueField R),
      q.eval₂ (ResidueField.map b₀) (IsLocalRing.residue V₀ t) = 0 → q = 0) :
    (maximalIdeal R).map φ = maximalIdeal B := by
  have hcomp' (x) : ψ (φ x) = eg (b₀ x) := congrFun (congrArg DFunLike.coe hcomp) x
  have hspan_p : Ideal.span {ψ (φ a)} = maximalIdeal V := by
    rw [hcomp', ← Set.image_singleton,
      show Ideal.span (eg '' _) = Ideal.span (eg.toRingHom '' _) from rfl,
      ← Ideal.map_span, hspan]
    exact IsLocalRing.map_ringEquiv_maximalIdeal eg
  have hrel' : ψ (φ g) = eg t * ψ (φ a) := by rw [hcomp', hcomp', hrel, map_mul]
  have htr' : IsLocalRing.residue V (eg t) ∉ Set.range (ResidueField.map ψ) :=
    not_mem_range_residueField_map_of_transcendental (ResidueField.map φ) (ResidueField.map ψ)
      hfin fun q hq ↦ htr q (by
        apply (ResidueField.mapEquiv eg).injective
        simpa [← ResidueField.map_comp, hcomp, Polynomial.hom_eval₂,
          ResidueField.map_residue] using hq)
  have ha0 : ψ (φ a) ≠ 0 := fun h0 ↦ hdimV <|
    ringKrullDim_eq_zero_of_isField (IsLocalRing.isField_iff_maximalIdeal_eq.mpr
      (by rw [← hspan_p, h0]; simp))
  exact map_maximalIdeal_eq_of_transcendental_ratio hdimB φ ψ hgen ha0 hspan_p hrel' htr'

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- Subcase 4a: if the generic point of the exceptional curve of the last blowup maps to a closed
point of the target, the morphism factors through that blowup. -/
private theorem exists_factor_blowup_of_isClosed_apply_exceptionalGenericPoint
    {W' Z Y : Scheme.{u}} [IsLocallyNoetherian W'] {p : W'} (hp : IsClosed ({p} : Set W'))
    [IsRegularLocalRing (W'.presheaf.stalk p)] (hdim : ringKrullDim (W'.presheaf.stalk p) = 2)
    {η : (ptIdeal p).blowup} (hcl : closure {η} = (ptIdeal p).blowupToBase ⁻¹' {p})
    (g : (ptIdeal p).blowup ⟶ Z) (hgη : IsClosed ({g η} : Set Z)) (b : Z ⟶ Y) (h : W' ⟶ Y)
    (hcomm : g ≫ b = (ptIdeal p).blowupToBase ≫ h) :
    ∃ g' : W' ⟶ Z, (ptIdeal p).blowupToBase ≫ g' = g ∧ g' ≫ b = h := by
  let P := ptIdeal p
  have hfac : Function.FactorsThrough g P.blowupToBase := fun x y hxy ↦ by
    by_cases hx : P.blowupToBase x = p
    · have hpt (z : P.blowup) (hz : P.blowupToBase z = p) : g z = g η := by
        have h := image_closure_subset_closure_image g.continuous ⟨z, by rwa [hcl], rfl⟩
        rw [Set.image_singleton, hgη.closure_eq, Set.mem_singleton_iff] at h; exact h
      exact (hpt x hx).trans (hpt y (hxy.symm.trans hx)).symm
    · have hiso : P.blowupToBase x ∈ P.blowupToBase.isoLocus :=
        P.blowupToBase.mem_isoLocus_iff_notMem_centre.mpr
          (by rw [centre_blowupToBase_ptIdeal hp hdim]; exact hx)
      exact congrArg g (P.blowupToBase.subsingleton_preimage_singleton_of_mem_isoLocus
        hiso rfl hxy.symm)
  have hisoApp := isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim
  have := isContraction_blowupToBase_vanishingIdeal hp hdim
  obtain ⟨g', hg', -⟩ := P.blowupToBase.existsUnique_comp_eq_of_universallyClosed hisoApp g hfac
  obtain ⟨_, -, hk⟩ := P.blowupToBase.existsUnique_comp_eq_of_universallyClosed hisoApp (g ≫ b)
    (fun _ _ hxy ↦ congrArg b (hfac hxy))
  exact ⟨g', hg', (hk (g' ≫ b) (by dsimp only; rw [← Category.assoc, hg'])).trans
    (hk h hcomm.symm).symm⟩

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.IdealSheafData in
/-- Subcase 4b: if the generic point of the exceptional curve of a point blowup of `W'` maps onto
the generic point of the exceptional curve over `y ∈ h.centre`, Nakayama's lemma makes `h`
quasi-finite at `p`, contradicting `y ∈ h.centre`. -/
private theorem not_mem_centre_of_apply_exceptionalGenericPoint_eq
    {W' Y : Scheme.{u}} [IsIntegral W'] [IsIntegral Y]
    [IsRegular W'] [IsRegular Y] (hY : topologicalKrullDim Y ≤ 2)
    (h : W' ⟶ Y) [IsModification h] {y : Y} (hy : y ∈ h.centre)
    {p : W'} (hp : IsClosed ({p} : Set W')) (hdimp : ringKrullDim (W'.presheaf.stalk p) = 2)
    {ηp : (ptIdeal p).blowup} (hηp_p : (ptIdeal p).blowupToBase ηp = p)
    {ηy : (ptIdeal y).blowup} (hηy_co : coheight ηy = 1)
    (hηy_p : (ptIdeal y).blowupToBase ηy = y)
    (hηy_uniq : ∀ q, (ptIdeal y).blowupToBase q = y → ¬ IsClosed ({q} : Set _) → q = ηy)
    (g : (ptIdeal p).blowup ⟶ (ptIdeal y).blowup)
    (hcomm : g ≫ (ptIdeal y).blowupToBase = (ptIdeal p).blowupToBase ≫ h)
    (hgη : g ηp = ηy) : False := by
  let Py := ptIdeal y; let Pp := ptIdeal p
  have hycl : IsClosed ({y} : Set Y) := h.centre_subset_closedPoints hY hy
  have hdimy := ringKrullDim_stalk_of_mem_centre hY h hy
  have : IsIntegral Py.blowup := isIntegral_blowup (support_ptIdeal_ne_top hdimy)
  have : IsModification Pp.blowupToBase :=
    isModification_blowupToBase_of_irreducibleSpace (support_ptIdeal_ne_top hdimp)
  have : IsModification Py.blowupToBase :=
    isModification_blowupToBase_of_irreducibleSpace (support_ptIdeal_ne_top hdimy)
  have : IsModification (g ≫ Py.blowupToBase) := hcomm.symm ▸ inferInstance
  have : IsModification g := IsModification.of_comp g Py.blowupToBase
  have : IsRegular Py.blowup := isRegular_blowup_vanishingIdeal_closure_singleton hycl hdimy
  have : IsRegular Pp.blowup := isRegular_blowup_vanishingIdeal_closure_singleton hp hdimp
  have : IsIso (g.stalkMap ηp) :=
    g.isIso_stalkMap_of_mem_isoLocus (hgη ▸ g.mem_isoLocus_of_coheight_eq_one hηy_co)
  obtain ⟨a, g_el, t, hgen, hspan_a, hrel, htrans⟩ :=
    exists_regularPair_transcendental_at_exceptionalGenericPoint hycl hdimy hηy_p hηy_co hηy_uniq
  let eg := (asIso ((Py.blowup.presheaf.stalkCongr (.of_eq hgη.symm)).hom ≫
    g.stalkMap ηp)).commRingCatIsoToRingEquiv
  have hhp : h p = y := by
    have h1 := congrArg (fun k : Pp.blowup ⟶ Y ↦ k ηp) hcomm
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hgη, hηy_p, hηp_p] at h1; exact h1.symm
  let φ := ((Y.presheaf.stalkCongr (.of_eq hhp.symm)).hom ≫ h.stalkMap p).hom
  let ψ := ((W'.presheaf.stalkCongr (.of_eq hηp_p.symm)).hom ≫ Pp.blowupToBase.stalkMap ηp).hom
  let b₀ := ((Y.presheaf.stalkCongr (.of_eq hηy_p.symm)).hom ≫ Py.blowupToBase.stalkMap ηy).hom
  have hψφ : ψ.comp φ = eg.toRingHom.comp b₀ := congrArg CommRingCat.Hom.hom
    (stalkMap_comp_congr Pp.blowupToBase h g Py.blowupToBase hcomm.symm hηp_p hgη hhp hηy_p)
  have hdimV : ringKrullDim (Pp.blowup.presheaf.stalk ηp) ≠ 0 := by
    rw [ringKrullDim_stalk_eq_coheight, coheight_eq_of_isIso_stalkMap g, hgη, hηy_co]; norm_num
  let ey := (Y.presheaf.stalkCongr (.of_eq hhp.symm)).commRingCatIsoToRingEquiv
  have : IsLocalHom ey.toRingHom := ⟨fun _ h ↦ by simpa using h.map ey.symm.toRingHom⟩
  have hfin_φ : (ResidueField.map φ).Finite := by
    change (ResidueField.map ((h.stalkMap p).hom.comp ey.toRingHom)).Finite
    rw [ResidueField.map_comp]
    exact (h.finite_residueFieldMap_of_isClosed hp).comp
      (RingHom.Finite.of_surjective _ (ResidueField.mapEquiv ey).surjective)
  have hmax_φ := map_maximalIdeal_eq_of_local_diagram hdimp hdimV φ ψ b₀ eg hψφ
    hfin_φ hgen hspan_a hrel htrans
  have hmax : (maximalIdeal (Y.presheaf.stalk (h p))).map (h.stalkMap p).hom =
      maximalIdeal (W'.presheaf.stalk p) := by
    rw [← hmax_φ, show φ = (h.stalkMap p).hom.comp ey.toRingHom from rfl, ← Ideal.map_map,
      RingEquiv.toRingHom_eq_coe, IsLocalRing.map_ringEquiv_maximalIdeal]
  have hqf := h.quasiFiniteAt_of_map_maximalIdeal_eq hmax (h.finite_residueFieldMap_of_isClosed hp)
  exact (h.mem_isoLocus_iff_notMem_centre.mp (hhp ▸ h.mem_isoLocus_of_quasiFiniteAt hqf)) hy

open Scheme.IdealSheafData in
/-- Principalization yields a regular point tower over `X` mapping to `Bl_y Y`. -/
private theorem exists_blowupTower_lift_of_mem_centre
    {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y]
    [IsRegular X] [IsRegular Y] (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (f : X ⟶ Y) [IsModification f] {y : Y} (hy : y ∈ f.centre) :
    ∃ (m : ℕ) (W : Scheme.{u}) (T : BlowupTower X m W) (g : W ⟶ (ptIdeal y).blowup),
      BlowupTower.IsRegularPointTower X T ∧ g ≫ (ptIdeal y).blowupToBase = T.toBase ≫ f := by
  let P := ptIdeal y
  have hycl : IsClosed ({y} : Set Y) := f.centre_subset_closedPoints hY hy
  have hPf_ne : P.comap f ≠ ⊥ := fun hbot ↦ by
    have hmem : genericPoint X ∈ (P.comap f).support := by rw [hbot, support_bot]; trivial
    have hcl_mem : f (genericPoint X) ∈ closure ({y} : Set Y) := by
      rw [← SetLike.mem_coe, support_comap] at hmem; exact hmem
    have hfy : f (genericPoint X) = y := by rwa [hycl.closure_eq, Set.mem_singleton_iff] at hcl_mem
    exact (f.mem_isoLocus_iff_notMem_centre.mp
      ((f.genericPoint_eq_of_isDominant.symm.trans hfy) ▸ genericPoint_mem_isoLocus f)) hy
  obtain ⟨m, W, T, hT, hcart⟩ :=
    exists_isRegularPointTower_isEffectiveCartier_comap_of_topologicalKrullDim_le_two hX hPf_ne
  rw [← comap_comp] at hcart
  exact ⟨m, W, T, P.blowupLift (T.toBase ≫ f) hcart, hT, P.blowupLift_blowupToBase _ hcart⟩

/-- **Single-step factorization (Hartshorne V.5.3 / Stacks 0C5R).** Let `f : X ⟶ Y` be a
modification between regular Noetherian integral schemes of dimension at most two. For every point
`y` in the centre of `f`, the morphism `f` factors through the blowup of `Y` at `y`. -/
theorem exists_blowupLift_of_mem_centre
    {X Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsRegular X] [IsRegular Y]
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (f : X ⟶ Y) [IsModification f] {y : Y} (hy : y ∈ f.centre) :
    ∃ g : X ⟶
        (Scheme.IdealSheafData.vanishingIdeal (X := Y) ⟨closure {y}, isClosed_closure⟩).blowup,
      g ≫ (Scheme.IdealSheafData.vanishingIdeal
        (X := Y) ⟨closure {y}, isClosed_closure⟩).blowupToBase = f := by
  let P := ptIdeal y
  have : IsIntegral X := isIntegral_of_isModification_of_isRegular f
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have hycl : IsClosed ({y} : Set Y) := f.centre_subset_closedPoints hY hy
  have hdimy : ringKrullDim (Y.presheaf.stalk y) = 2 := ringKrullDim_stalk_of_mem_centre hY f hy
  obtain ⟨ηy, hηy_p, hηy_co, -, hηy_uniq⟩ :=
    Scheme.IdealSheafData.exists_exceptionalGenericPoint hycl hdimy
  have hne := exists_blowupTower_lift_of_mem_centre hX hY f hy
  classical
  obtain ⟨W, T, g, hT, hg⟩ := Nat.find_spec hne
  generalize hm : Nat.find hne = m at T
  cases T with
  | nil => exact ⟨g, by simpa only [BlowupTower.toBase_nil, Category.id_comp] using hg⟩
  | @snoc n W' T' I =>
    obtain ⟨hT', p, hp, _, hdimp, rfl⟩ := BlowupTower.IsRegularPointTower.snoc_iff.mp hT
    rw [BlowupTower.toBase_snoc, Category.assoc] at hg
    have := hT'.isIntegral; have := hT'.isRegular; have := hT'.isModification_toBase
    have := isNoetherian_of_finiteType T'.toBase
    obtain ⟨ηp, hηp_p, -, hηp_cl, -⟩ :=
      Scheme.IdealSheafData.exists_exceptionalGenericPoint hp hdimp
    by_cases hcl : IsClosed ({g ηp} : Set P.blowup)
    · obtain ⟨g', -, hg'⟩ :=
        Scheme.IdealSheafData.exists_factor_blowup_of_isClosed_apply_exceptionalGenericPoint
          hp hdimp hηp_cl g hcl P.blowupToBase (T'.toBase ≫ f) hg
      exact (Nat.find_min hne (hm ▸ Nat.lt_succ_self n) ⟨W', T', g', hT', hg'⟩).elim
    · have hg_ηp : P.blowupToBase (g ηp) = (T'.toBase ≫ f) p := by
        have := congrArg (fun k ↦ k ηp) hg
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hηp_p] at this; exact this
      have hpy : (T'.toBase ≫ f) p = y := by
        by_contra hne_y
        have hcl_hp : IsClosed ({(T'.toBase ≫ f) p} : Set Y) := by
          simpa only [Set.image_singleton] using (T'.toBase ≫ f).isClosedMap _ hp
        have hiso : (T'.toBase ≫ f) p ∈ P.blowupToBase.isoLocus :=
          P.blowupToBase.mem_isoLocus_iff_notMem_centre.mpr
            (by rw [centre_blowupToBase_ptIdeal hycl hdimy]; exact hne_y)
        have hEq : ({g ηp} : Set P.blowup) = P.blowupToBase ⁻¹' {(T'.toBase ≫ f) p} := by
          ext z; exact ⟨fun hz ↦ by rw [hz, Set.mem_preimage, Set.mem_singleton_iff, hg_ηp],
            fun hz ↦ P.blowupToBase.subsingleton_preimage_singleton_of_mem_isoLocus hiso hz hg_ηp⟩
        exact hcl (hEq ▸ hcl_hp.preimage P.blowupToBase.continuous)
      have hy' : y ∈ (T'.toBase ≫ f).centre :=
        not_not.mp ((T'.toBase ≫ f).mem_isoLocus_iff_notMem_centre.not.mp fun hi ↦
          (f.mem_isoLocus_iff_notMem_centre.mp (isoLocus_comp_le T'.toBase f hi)) hy)
      exact (not_mem_centre_of_apply_exceptionalGenericPoint_eq hY (T'.toBase ≫ f) hy'
        hp hdimp hηp_p hηy_co hηy_p hηy_uniq g hg (hηy_uniq _ (hg_ηp.trans hpy) hcl)).elim

end AlgebraicGeometry.Scheme.Hom
