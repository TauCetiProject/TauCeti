/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Measure.Haar.Quotient

/-!
# Haar measure on a lattice quotient

The additive quotient by a full lattice carries the pushforward of Haar measure
restricted to a fundamental parallelepiped. This measure is independent of the
basis and has mass equal to the covolume of the lattice.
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

omit [BorelSpace E] in
/-- A lattice basis parallelepiped is a fundamental domain for the right translation action. -/
theorem isAddFundamentalDomain_op {ι : Type*} [Finite ι] [OpensMeasurableSpace E]
    (b : Module.Basis ι ℤ L) (μ : Measure E) :
    IsAddFundamentalDomain L.toAddSubgroup.op
      (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)) μ := by
  let e : L ≃ L.toAddSubgroup.op := L.toAddSubgroup.equivOp
  refine IsAddFundamentalDomain.mk'
    (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet fun x ↦
      e.bijective.existsUnique_iff.mpr ?_
  have h (K : Submodule ℤ E)
      (hK : Submodule.span ℤ (range (b.ofZLatticeBasis ℝ)) = K) :
      ∃! l : K, l.val + x ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ) := by
    subst K
    exact ZSpan.exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ) x
  -- The opposite action is right translation, which agrees with left translation here.
  change ∃! l : L, x + l.val ∈ ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  simpa only [add_comm x] using h L (b.ofZLatticeBasis_span ℝ)

variable (L)

/-- The measure of the additive lattice quotient induced by a Haar measure upstairs. -/
def quotientHaar (μ : Measure E) : Measure Q :=
  (μ.restrict (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ))).map π

/-- Pushing forward the restricted Haar measure from any fundamental domain yields the same
quotient measure. -/
theorem map_restrict_eq_quotientHaar (μ : Measure E) [μ.IsAddHaarMeasure] {F : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F μ) :
    (μ.restrict F).map π = quotientHaar L μ := by
  have : Countable L.toAddSubgroup.op := Countable.of_equiv L L.toAddSubgroup.equivOp
  exact hF.addQuotientMeasure_eq μ (isAddFundamentalDomain_op (Module.Free.chooseBasis ℤ L) μ)

/-- The lattice quotient measure is the pushforward from any fundamental domain. -/
instance quotientHaar_addQuotientMeasureEqMeasurePreimage
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    AddQuotientMeasureEqMeasurePreimage μ (quotientHaar L μ) :=
  ⟨fun _ hF ↦ (map_restrict_eq_quotientHaar L μ hF).symm⟩

/-- The lattice projection preserves measure from any right-translation fundamental domain. -/
theorem measurePreserving_mk_quotientHaar (μ : Measure E) [μ.IsAddHaarMeasure] {F : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F μ) :
    MeasurePreserving π (μ.restrict F) (quotientHaar L μ) :=
  measurePreserving_quotientAddGroup_mk_of_AddQuotientMeasureEqMeasurePreimage μ hF _

/-- Integrate a measurable nonnegative function on the quotient over any fundamental domain. -/
theorem lintegral_quotientHaar_eq (μ : Measure E) [μ.IsAddHaarMeasure] {F : Set E}
    (hF : IsAddFundamentalDomain L.toAddSubgroup.op F μ) {f : Q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂quotientHaar L μ = ∫⁻ x in F, f (π x) ∂μ :=
  ((measurePreserving_mk_quotientHaar L μ hF).lintegral_comp hf).symm

omit [BorelSpace E] in
private theorem quotientHaar_univ_eq (μ : Measure E) :
    quotientHaar L μ univ =
      μ (ZSpan.fundamentalDomain ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ)) := by
  have hm : Measurable π := measurable_quotient_mk' (s := QuotientAddGroup.leftRel L.toAddSubgroup)
  rw [quotientHaar, Measure.map_apply hm MeasurableSet.univ, preimage_univ,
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

end ZLattice
