/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Quotient
public import TauCeti.GroupTheory.QuotientGroup.LiftPeriodic
import TauCeti.MeasureTheory.Group.FundamentalDomain.Op
import TauCeti.MeasureTheory.Group.QuotientGroup

/-!
# Haar measure on a lattice quotient

The additive quotient by a full lattice carries the pushforward of Haar measure
restricted to a fundamental parallelepiped. This measure is independent of the
basis and has mass equal to the covolume of the lattice.

The basis-independence and Haar statements specialize Mathlib's
`IsAddFundamentalDomain.addQuotientMeasureEqMeasurePreimage_addQuotientMeasure`
and `AddQuotientMeasureEqMeasurePreimage.addHaarMeasure_quotient`, respectively.

For a left-invariant `μ`, the quotient map is measure preserving from `μ` restricted to any
fundamental domain of the lattice to the quotient measure
(`ZLattice.measurePreserving_quotientHaar`, from Mathlib's
`measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage`). So the quotient
measure is the image of `μ` restricted to every fundamental domain, and the integral of a function
`G` on the quotient is the integral of `G ∘ (↑)` over any fundamental domain, in particular over
the parallelepiped of any lattice basis. A measurable `L`-periodic function `g` on `E` descends to
the quotient (`QuotientAddGroup.liftPeriodic`), and its integral over the quotient is the integral
of `g` over any fundamental domain (`ZLattice.lintegral_quotientHaar_liftPeriodic`,
`ZLattice.integral_quotientHaar_liftPeriodic`).
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]
  [MeasurableSpace E] [BorelSpace E]

local notation "Q" => E ⧸ L.toAddSubgroup
local notation "π" => ((↑) : E → Q)

variable (L)

/-- The measure of the additive lattice quotient induced by a Haar measure upstairs. -/
def quotientHaar (μ : Measure E) : Measure Q :=
  (μ.restrict (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ))).map π

omit [BorelSpace E] in
/-- The quotient measure is the pushforward of the restriction to the chosen basis domain. -/
theorem quotientHaar_def (μ : Measure E) :
    quotientHaar L μ = Measure.map π
      (μ.restrict (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ))) :=
  (rfl)

/-- The lattice quotient measure is the pushforward from any fundamental domain. -/
instance quotientHaar_addQuotientMeasureEqMeasurePreimage
    (μ : Measure E) [μ.IsAddLeftInvariant] :
    AddQuotientMeasureEqMeasurePreimage μ (quotientHaar L μ) := by
  have : Countable L.toAddSubgroup.op := Countable.of_equiv L L.toAddSubgroup.equivOp
  have hF := isAddFundamentalDomain_op (Module.Free.chooseBasis ℤ L) μ
  rw [quotientHaar_def]
  exact hF.addQuotientMeasureEqMeasurePreimage_addQuotientMeasure

omit [BorelSpace E] in
private theorem quotientHaar_univ_eq (μ : Measure E) :
    quotientHaar L μ univ =
      μ (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)) := by
  have hm : Measurable π := measurable_quotient_mk' (s := QuotientAddGroup.leftRel L.toAddSubgroup)
  rw [quotientHaar_def, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ]

omit [BorelSpace E] in
/-- The lattice quotient has finite measure. -/
instance quotientHaar_isFiniteMeasure (μ : Measure E) [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasure (quotientHaar L μ) where
  measure_univ_lt_top := by
    rw [quotientHaar_univ_eq]
    exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top

/-- The total real-valued mass of the lattice quotient is the lattice covolume. -/
theorem quotientHaar_real_univ (μ : Measure E) [μ.IsAddHaarMeasure] :
    (quotientHaar L μ).real univ = covolume L μ := by
  rw [measureReal_def, quotientHaar_univ_eq,
    covolume_eq_measure_fundamentalDomain L μ (isAddFundamentalDomain
      (Module.Free.chooseBasis ℤ L) μ), measureReal_def]

/-- The quotient mass in the nonnegative extended reals is the lattice covolume. -/
theorem quotientHaar_univ (μ : Measure E) [μ.IsAddHaarMeasure] :
    quotientHaar L μ univ = ENNReal.ofReal (covolume L μ) := by
  rw [← quotientHaar_real_univ, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- The measure induced by Haar measure upstairs is an additive Haar measure on the quotient. -/
instance quotientHaar_isAddHaarMeasure (μ : Measure E) [μ.IsAddHaarMeasure] :
    (quotientHaar L μ).IsAddHaarMeasure := by
  let : IsClosed (L.toAddSubgroup : Set E) := AddSubgroup.isClosed_of_discreteTopology
  let : HasAddFundamentalDomain L.toAddSubgroup.op E μ :=
    ⟨⟨_, isAddFundamentalDomain_op (Module.Free.chooseBasis ℤ L) μ⟩⟩
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  exact AddQuotientMeasureEqMeasurePreimage.addHaarMeasure_quotient μ

section FundamentalDomain

variable {μ : Measure E} [μ.IsAddLeftInvariant] {𝓕 : Set E}

/-- The quotient map is measure preserving from `μ` restricted to any fundamental domain of the
lattice to the lattice quotient measure. -/
theorem measurePreserving_quotientHaar (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 μ) :
    MeasurePreserving π (μ.restrict 𝓕) (quotientHaar L μ) :=
  measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage _
    (isAddFundamentalDomain_op_iff.2 h𝓕) _

/-- The lattice quotient measure is the image of `μ` restricted to any fundamental domain of the
lattice. -/
theorem map_restrict_eq_quotientHaar (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 μ) :
    (μ.restrict 𝓕).map π = quotientHaar L μ :=
  (measurePreserving_quotientHaar L h𝓕).map_eq

/-- The integral of a function `G ≥ 0` over the lattice quotient is the integral of `G ∘ (↑)` over
any fundamental domain of the lattice. -/
theorem lintegral_quotientHaar_eq_setLIntegral (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 μ)
    {G : Q → ℝ≥0∞} (hG : AEMeasurable G (quotientHaar L μ)) :
    ∫⁻ x, G x ∂quotientHaar L μ = ∫⁻ a in 𝓕, G a ∂μ :=
  ((measurePreserving_quotientHaar L h𝓕).lintegral_comp' hG).symm

/-- The integral of a function `G` over the lattice quotient is the integral of `G ∘ (↑)` over
any fundamental domain of the lattice. -/
theorem integral_quotientHaar_eq_setIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 μ) {G : Q → F}
    (hG : AEStronglyMeasurable G (quotientHaar L μ)) :
    ∫ x, G x ∂quotientHaar L μ = ∫ a in 𝓕, G a ∂μ := by
  rw [← map_restrict_eq_quotientHaar L h𝓕] at hG ⊢
  exact integral_map (measurePreserving_quotientHaar L h𝓕).aemeasurable hG

/-- The integral of a function `G ≥ 0` over the lattice quotient is the integral of `G ∘ (↑)` over
the parallelepiped spanned by any basis of the lattice. -/
theorem lintegral_quotientHaar_eq_setLIntegral_fundamentalDomain {ι : Type*} [Finite ι]
    (b : Module.Basis ι ℤ L) {G : Q → ℝ≥0∞} (hG : AEMeasurable G (quotientHaar L μ)) :
    ∫⁻ x, G x ∂quotientHaar L μ = ∫⁻ a in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), G a ∂μ :=
  lintegral_quotientHaar_eq_setLIntegral L (isAddFundamentalDomain b μ) hG

/-- The integral of a function `G` over the lattice quotient is the integral of `G ∘ (↑)` over the
parallelepiped spanned by any basis of the lattice. -/
theorem integral_quotientHaar_eq_setIntegral_fundamentalDomain {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ι : Type*} [Finite ι] (b : Module.Basis ι ℤ L) {G : Q → F}
    (hG : AEStronglyMeasurable G (quotientHaar L μ)) :
    ∫ x, G x ∂quotientHaar L μ = ∫ a in ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ), G a ∂μ :=
  integral_quotientHaar_eq_setIntegral L (isAddFundamentalDomain b μ) hG

/-- The integral over the lattice quotient of the function induced by a measurable `L`-periodic
function `g ≥ 0` on `E` is the integral of `g` over any fundamental domain of the lattice. -/
theorem lintegral_quotientHaar_liftPeriodic (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 μ)
    {g : E → ℝ≥0∞} (hg : ∀ a, ∀ v ∈ L.toAddSubgroup, g (a + v) = g a) (hm : Measurable g) :
    ∫⁻ x, QuotientAddGroup.liftPeriodic L.toAddSubgroup g hg x ∂quotientHaar L μ =
      ∫⁻ a in 𝓕, g a ∂μ := by
  rw [lintegral_quotientHaar_eq_setLIntegral L h𝓕
    (QuotientAddGroup.measurable_liftPeriodic _ hg hm).aemeasurable]
  simp only [QuotientAddGroup.liftPeriodic_mk]

/-- The integral over the lattice quotient of the function induced by a strongly measurable
`L`-periodic function `g` on `E` is the integral of `g` over any fundamental domain of the
lattice. -/
theorem integral_quotientHaar_liftPeriodic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h𝓕 : IsAddFundamentalDomain L.toAddSubgroup 𝓕 μ) {g : E → F}
    (hg : ∀ a, ∀ v ∈ L.toAddSubgroup, g (a + v) = g a) (hm : StronglyMeasurable g) :
    ∫ x, QuotientAddGroup.liftPeriodic L.toAddSubgroup g hg x ∂quotientHaar L μ =
      ∫ a in 𝓕, g a ∂μ := by
  borelize F
  have hrange : range (QuotientAddGroup.liftPeriodic L.toAddSubgroup g hg) = range g := by
    rw [← QuotientAddGroup.mk_surjective.range_comp, QuotientAddGroup.liftPeriodic_comp_mk]
  have hG : StronglyMeasurable (QuotientAddGroup.liftPeriodic L.toAddSubgroup g hg) :=
    stronglyMeasurable_iff_measurable_separable.2
      ⟨QuotientAddGroup.measurable_liftPeriodic _ hg hm.measurable,
        hrange ▸ hm.isSeparable_range⟩
  rw [integral_quotientHaar_eq_setIntegral L h𝓕 hG.aestronglyMeasurable]
  simp only [QuotientAddGroup.liftPeriodic_mk]

end FundamentalDomain

end ZLattice
