/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import TauCeti.Algebra.Module.ZLattice.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Quotient

/-!
# Haar measure on a lattice quotient

The additive quotient by a full lattice carries the pushforward of Haar measure
restricted to a fundamental parallelepiped. This measure is independent of the
basis and has mass equal to the covolume of the lattice.

The basis-independence and Haar statements specialize Mathlib's
`IsAddFundamentalDomain.addQuotientMeasureEqMeasurePreimage_addQuotientMeasure`
and `AddQuotientMeasureEqMeasurePreimage.addHaarMeasure_quotient`, respectively.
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

end ZLattice
