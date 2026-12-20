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
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Ideal.AffineBlowup.RegularPair
import TauCeti.RingTheory.RegularLocalRing.Basic
import TauCeti.RingTheory.RegularLocalRing.DimensionTwo
import TauCeti.Topology.KrullDimension.Basic

/-!
# Factoring surface modifications through a centre point blowup

Let `f : X ⟶ Y` be a modification (proper birational morphism) between regular Noetherian integral
schemes of dimension at most two. For every point `y` in the centre `f.centre`, `f` factors through
the blowup of `Y` at `y` (`AlgebraicGeometry.Scheme.Hom.exists_comp_blowupToBase_eq_of_mem_centre`).

The proof follows Hartshorne V.5.3 / Stacks 0C5R: principalization yields a minimal-length regular
point tower over `X` mapping to the blowup of `Y` at `y`. If the tower is nonempty, its last
exceptional curve maps either to a closed point (allowing descent through the last blowup,
contradicting minimality) or onto the generic point of the exceptional curve over `y` (yielding a
transcendental ratio in the stalk there, which by Nakayama makes the composite morphism quasi-finite
at the blown-up point, contradicting that `y` lies in the centre).

## Main results

* `AlgebraicGeometry.Scheme.Hom.exists_comp_blowupToBase_eq_of_mem_centre`

## References

* [The Stacks Project, Lemma 54.17.1](https://stacks.math.columbia.edu/tag/0C5R).
* R. Hartshorne, *Algebraic Geometry*, Chapter V, Proposition 5.3.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Order TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry Scheme.IdealSheafData
open TauCeti.Localization (divBy)

attribute [local instance] specializationOrder

universe u

private lemma support_pointClosureIdeal_ne_top {Y : Scheme.{u}} {p : Y}
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) : (pointClosureIdeal p).support ≠ ⊤ :=
  Scheme.IdealSheafData.support_vanishingIdeal_closure_singleton_ne_top (by rw [hdim]; norm_num)
private lemma centre_blowupToBase_pointClosureIdeal {Y : Scheme.{u}} {p : Y}
    (hp : IsClosed ({p} : Set Y)) [IsRegularLocalRing (Y.presheaf.stalk p)]
    (hdim : ringKrullDim (Y.presheaf.stalk p) = 2) :
    (pointClosureIdeal p).blowupToBase.centre = {p} := by
  have := Scheme.IdealSheafData.centre_blowupToBase_ker_fromSpecResidueField hp hdim
  rwa [Scheme.ker_fromSpecResidueField_eq_vanishingIdeal p] at this

/-! ### Exceptional generic points and affine blowup charts -/
namespace AlgebraicGeometry.Scheme.IdealSheafData
variable {Y : Scheme.{u}}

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
      -- Identify the closed point via the kernel of the residue homomorphism.
      change Ideal.comap (Y.residue y).hom (maximalIdeal (Y.residueField y)) =
        maximalIdeal (Y.presheaf.stalk y)
      rw [IsLocalRing.maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot]
      exact IsLocalRing.ker_eq_maximalIdeal (Y.residue y).hom (Y.residue_surjective y))
  have hcomp : IsPullback (pullback.fst (P.comap ψ).blowupToBase q ≫ m)
      (pullback.snd (P.comap ψ).blowupToBase q) P.blowupToBase (Y.fromSpecResidueField y) :=
    -- The residue-field point factors through the spectrum of the stalk by definition.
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
  have hst := Scheme.Hom.stalkMap_comp_congr c b (Spec.map fB) (Y.fromSpecStalk y) hc hcη hpt hby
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
    {η : (pointClosureIdeal y).blowup}
    (hη_uniq : ∀ q : (pointClosureIdeal y).blowup, (pointClosureIdeal y).blowupToBase q = y →
      ¬ IsClosed ({q} : Set _) → q = η)
    {a g : Y.presheaf.stalk y} (hgen : Ideal.span {a, g} = maximalIdeal (Y.presheaf.stalk y))
    [(blowupPrime a g).IsPrime] (h𝔭_nmax : ¬ (blowupPrime a g).IsMaximal)
    (hunder : maximalIdeal (Y.presheaf.stalk y) =
      (blowupPrime a g).comap (algebraMap (Y.presheaf.stalk y) (blowupRing a g))) :
    ∃ c : Spec (.of (blowupRing a g)) ⟶ (pointClosureIdeal y).blowup,
      c ≫ (pointClosureIdeal y).blowupToBase =
        Spec.map (CommRingCat.ofHom (algebraMap (Y.presheaf.stalk y) (blowupRing a g))) ≫
          Y.fromSpecStalk y ∧
      c ⟨blowupPrime a g, inferInstance⟩ = η := by
  let P := pointClosureIdeal y; let R := Y.presheaf.stalk y; let ψ := Y.fromSpecStalk y
  let J := P.comap ψ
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
    rw [h1]
    exact PrimeSpectrum.ext (le_antisymm
      (IsLocalRing.le_maximalIdeal (Ideal.comap_ne_top _ Ideal.IsPrime.ne_top')) hq)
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
    refine TauCeti.IsDiscreteValuationRing.span_singleton_eq_maximalIdeal_of_notMem_sq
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
  let ratio : B :=
    ⟨divBy g a, Ideal.divBy_mem_affineBlowup (Ideal.subset_span (Set.mem_insert_of_mem a rfl))⟩
  have hαt : α t = algebraMap B L ratio :=
    mul_right_cancel₀ ha0' <|
      calc α t * algebraMap B L (algebraMap R B a)
          = α (t * bη a) := by rw [← hα_comp a, map_mul]
        _ = algebraMap B L (algebraMap R B g) := by rw [ht, hα_comp g]
        _ = algebraMap B L ratio * algebraMap B L (algebraMap R B a) := by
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
    {η : (pointClosureIdeal y).blowup} (hη_p : (pointClosureIdeal y).blowupToBase η = y)
    (hη_co : coheight η = 1)
    (hη_uniq : ∀ q : (pointClosureIdeal y).blowup, (pointClosureIdeal y).blowupToBase q = y →
      ¬ IsClosed ({q} : Set _) → q = η) :
    let bη := ((Y.presheaf.stalkCongr (.of_eq hη_p.symm)).hom ≫
      (pointClosureIdeal y).blowupToBase.stalkMap η).hom
    ∃ (a g : Y.presheaf.stalk y) (t : (pointClosureIdeal y).blowup.presheaf.stalk η),
      Ideal.span {a, g} = maximalIdeal (Y.presheaf.stalk y) ∧
      Ideal.span {bη a} = maximalIdeal ((pointClosureIdeal y).blowup.presheaf.stalk η) ∧
      bη g = t * bη a ∧ ∀ q : Polynomial (ResidueField (Y.presheaf.stalk y)),
        q.eval₂ (ResidueField.map bη) (IsLocalRing.residue _ t) = 0 → q = 0 := by
  let P := pointClosureIdeal y; let R := Y.presheaf.stalk y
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
      (by rw [ringKrullDim_stalk_eq_coheight, hη_co, WithBot.coe_one])
  let bη : R →+* P.blowup.presheaf.stalk η :=
    ((Y.presheaf.stalkCongr (.of_eq hη_p.symm)).hom ≫ P.blowupToBase.stalkMap η).hom
  let pB : PrimeSpectrum.Top (blowupRing a g) := ⟨blowupPrime a g, h𝔭⟩
  have : IsLocalization.AtPrime ((structurePresheafInCommRingCat _).stalk pB) pB.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (R := blowupRing a g) pB
  have : IsLocalRing ((structurePresheafInCommRingCat (blowupRing a g)).stalk pB) :=
    IsLocalization.AtPrime.isLocalRing _ pB.asIdeal
  let eη := (P.blowup.presheaf.stalkCongr (.of_eq hc_η.symm)).commRingCatIsoToRingEquiv
  have : IsLocalHom eη.toRingHom := isLocalHom_toRingHom eη
  have : IsLocalHom (c.stalkMap pB).hom := c.toLRSHom.prop pB
  let α : P.blowup.presheaf.stalk η →+* (structurePresheafInCommRingCat _).stalk pB :=
    ((P.blowup.presheaf.stalkCongr (.of_eq hc_η.symm)).hom ≫ c.stalkMap pB).hom
  have : IsLocalHom α := RingHom.isLocalHom_comp (c.stalkMap pB).hom eη.toRingHom
  obtain ⟨t, hspan_a, ht, htr⟩ := regularPair_data_from_chart hreg hgen ha0 bη α
    (fun x ↦ stalkMap_comp_fromSpecStalk_apply P.blowupToBase c hc_base hc_η hη_p hunder x)
  exact ⟨a, g, t, hgen, hspan_a, ht, htr⟩

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- If the generic point of the exceptional curve of the last blowup maps to a closed
point of the target, the morphism factors through that blowup. -/
private theorem exists_factor_blowup_of_isClosed_apply_exceptionalGenericPoint
    {W' Z Y : Scheme.{u}} [IsLocallyNoetherian W'] {p : W'} (hp : IsClosed ({p} : Set W'))
    [IsRegularLocalRing (W'.presheaf.stalk p)] (hdim : ringKrullDim (W'.presheaf.stalk p) = 2)
    {η : (pointClosureIdeal p).blowup}
    (hcl : closure {η} = (pointClosureIdeal p).blowupToBase ⁻¹' {p})
    (g : (pointClosureIdeal p).blowup ⟶ Z) (hgη : IsClosed ({g η} : Set Z)) (b : Z ⟶ Y) (h : W' ⟶ Y)
    (hcomm : g ≫ b = (pointClosureIdeal p).blowupToBase ≫ h) :
    ∃ g' : W' ⟶ Z, (pointClosureIdeal p).blowupToBase ≫ g' = g ∧ g' ≫ b = h := by
  let P := pointClosureIdeal p
  have hfac : Function.FactorsThrough g P.blowupToBase := fun x y hxy ↦ by
    by_cases hx : P.blowupToBase x = p
    · have hpt (z : P.blowup) (hz : P.blowupToBase z = p) : g z = g η := by
        have h := image_closure_subset_closure_image g.continuous ⟨z, by rwa [hcl], rfl⟩
        rw [Set.image_singleton, hgη.closure_eq, Set.mem_singleton_iff] at h; exact h
      exact (hpt x hx).trans (hpt y (hxy.symm.trans hx)).symm
    · have hiso : P.blowupToBase x ∈ P.blowupToBase.isoLocus :=
        P.blowupToBase.mem_isoLocus_iff_notMem_centre.mpr
          (by rw [centre_blowupToBase_pointClosureIdeal hp hdim]; exact hx)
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
/-- If the generic point of the exceptional curve of a point blowup of `W'` maps onto
the generic point of the exceptional curve over `y ∈ h.centre`, Nakayama's lemma makes `h`
quasi-finite at `p`, contradicting `y ∈ h.centre`. -/
private theorem not_mem_centre_of_apply_exceptionalGenericPoint_eq
    {W' Y : Scheme.{u}} [IsIntegral W'] [IsIntegral Y]
    [IsRegular W'] [IsRegular Y] (hY : topologicalKrullDim Y ≤ 2)
    (h : W' ⟶ Y) [IsModification h] {y : Y} (hy : y ∈ h.centre)
    {p : W'} (hp : IsClosed ({p} : Set W')) (hdimp : ringKrullDim (W'.presheaf.stalk p) = 2)
    {ηp : (pointClosureIdeal p).blowup} (hηp_p : (pointClosureIdeal p).blowupToBase ηp = p)
    {ηy : (pointClosureIdeal y).blowup} (hηy_co : coheight ηy = 1)
    (hηy_p : (pointClosureIdeal y).blowupToBase ηy = y)
    (hηy_uniq : ∀ q, (pointClosureIdeal y).blowupToBase q = y → ¬ IsClosed ({q} : Set _) → q = ηy)
    (g : (pointClosureIdeal p).blowup ⟶ (pointClosureIdeal y).blowup)
    (hcomm : g ≫ (pointClosureIdeal y).blowupToBase = (pointClosureIdeal p).blowupToBase ≫ h)
    (hgη : g ηp = ηy) : False := by
  let Py := pointClosureIdeal y; let Pp := pointClosureIdeal p
  have hycl : IsClosed ({y} : Set Y) := h.centre_subset_closedPoints hY hy
  have hdimy := ringKrullDim_stalk_of_mem_centre hY h hy
  have : IsIntegral Py.blowup := isIntegral_blowup (support_pointClosureIdeal_ne_top hdimy)
  have : IsModification Pp.blowupToBase :=
    isModification_blowupToBase_of_irreducibleSpace (support_pointClosureIdeal_ne_top hdimp)
  have : IsModification Py.blowupToBase :=
    isModification_blowupToBase_of_irreducibleSpace (support_pointClosureIdeal_ne_top hdimy)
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
    rw [ringKrullDim_stalk_eq_coheight, Scheme.Hom.coheight_eq_of_isIso_stalkMap g, hgη, hηy_co]
    norm_num
  let ey := (Y.presheaf.stalkCongr (.of_eq hhp.symm)).commRingCatIsoToRingEquiv
  have : IsLocalHom ey.toRingHom := isLocalHom_toRingHom ey
  have hfin_φ : (ResidueField.map φ).Finite := by
    -- The stalk map at the identified point is the composite defining φ.
    change (ResidueField.map ((h.stalkMap p).hom.comp ey.toRingHom)).Finite
    rw [ResidueField.map_comp]
    exact (h.finite_residueFieldMap_of_isClosed hp).comp
      (RingHom.Finite.of_surjective _ (ResidueField.mapEquiv ey).surjective)
  have hmax_φ := TauCeti.IsRegularLocalRing.map_maximalIdeal_eq_of_local_diagram
    hdimp hdimV φ ψ b₀ eg hψφ
    hfin_φ hgen hspan_a hrel htrans
  have hmax : (maximalIdeal (Y.presheaf.stalk (h p))).map (h.stalkMap p).hom =
      maximalIdeal (W'.presheaf.stalk p) := by
    -- The underlying ring hom of a composite of stalk maps is their ring hom composite.
    have hφ : φ = (h.stalkMap p).hom.comp ey.toRingHom := rfl
    rw [← hmax_φ, hφ, ← Ideal.map_map,
      RingEquiv.toRingHom_eq_coe, IsLocalRing.map_ringEquiv_maximalIdeal]
  have hqf := h.quasiFiniteAt_of_map_maximalIdeal_eq hmax (h.finite_residueFieldMap_of_isClosed hp)
  exact (h.mem_isoLocus_iff_notMem_centre.mp (hhp ▸ h.mem_isoLocus_of_quasiFiniteAt hqf)) hy

open Scheme.IdealSheafData in
/-- Principalization yields a regular point tower over `X` mapping to `Bl_y Y`. -/
private theorem exists_blowupTower_lift_of_mem_centre
    {X Y : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsIntegral Y]
    [IsRegular X] [IsRegular Y] (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (f : X ⟶ Y) [IsModification f] {y : Y} (hy : y ∈ f.centre) :
    ∃ (m : ℕ) (W : Scheme.{u}) (T : BlowupTower X m W) (g : W ⟶ (pointClosureIdeal y).blowup),
      BlowupTower.IsRegularPointTower X T ∧
      g ≫ (pointClosureIdeal y).blowupToBase = T.toBase ≫ f := by
  let P := pointClosureIdeal y
  have hycl : IsClosed ({y} : Set Y) := f.centre_subset_closedPoints hY hy
  have hPf_ne : P.comap f ≠ ⊥ := fun hbot ↦ by
    have hmem : genericPoint X ∈ (P.comap f).support := by rw [hbot, support_bot]; trivial
    have hcl_mem : f (genericPoint X) ∈ closure ({y} : Set Y) := by
      rw [← SetLike.mem_coe, support_comap] at hmem; exact hmem
    have hfy : f (genericPoint X) = y := by rwa [hycl.closure_eq, Set.mem_singleton_iff] at hcl_mem
    exact (f.mem_isoLocus_iff_notMem_centre.mp
      ((f.genericPoint_eq_of_isDominant.symm.trans hfy) ▸
        IsModification.genericPoint_mem_isoLocus f)) hy
  obtain ⟨m, W, T, hT, hcart⟩ :=
    exists_isRegularPointTower_isEffectiveCartier_comap_of_topologicalKrullDim_le_two hX hPf_ne
  rw [← comap_comp] at hcart
  exact ⟨m, W, T, P.blowupLift (T.toBase ≫ f) hcart, hT, P.blowupLift_blowupToBase _ hcart⟩

/-- **Single-step factorization (Hartshorne V.5.3 / Stacks 0C5R).** Let `f : X ⟶ Y` be a
modification between regular Noetherian integral schemes of dimension at most two. For every point
`y` in the centre of `f`, the morphism `f` factors through the blowup of `Y` at `y`. -/
theorem exists_comp_blowupToBase_eq_of_mem_centre
    {X Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [IsRegular X] [IsRegular Y]
    (hX : topologicalKrullDim X ≤ 2) (hY : topologicalKrullDim Y ≤ 2)
    (f : X ⟶ Y) [IsModification f] {y : Y} (hy : y ∈ f.centre) :
    ∃ g : X ⟶
        (Scheme.IdealSheafData.vanishingIdeal (X := Y) ⟨closure {y}, isClosed_closure⟩).blowup,
      g ≫ (Scheme.IdealSheafData.vanishingIdeal
        (X := Y) ⟨closure {y}, isClosed_closure⟩).blowupToBase = f := by
  let P := pointClosureIdeal y
  have : IsIntegral X := IsModification.isIntegral_of_isRegular f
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
            (by rw [centre_blowupToBase_pointClosureIdeal hycl hdimy]; exact hne_y)
        have hEq : ({g ηp} : Set P.blowup) = P.blowupToBase ⁻¹' {(T'.toBase ≫ f) p} := by
          ext z; exact ⟨fun hz ↦ by rw [hz, Set.mem_preimage, Set.mem_singleton_iff, hg_ηp],
            fun hz ↦ P.blowupToBase.subsingleton_preimage_singleton_of_mem_isoLocus hiso hz hg_ηp⟩
        exact hcl (hEq ▸ hcl_hp.preimage P.blowupToBase.continuous)
      have hy' : y ∈ (T'.toBase ≫ f).centre :=
        centre_comp T'.toBase f ▸ Or.inl hy
      exact (not_mem_centre_of_apply_exceptionalGenericPoint_eq hY (T'.toBase ≫ f) hy'
        hp hdimp hηp_p hηy_co hηy_p hηy_uniq g hg (hηy_uniq _ (hg_ηp.trans hpy) hcl)).elim

end AlgebraicGeometry.Scheme.Hom
