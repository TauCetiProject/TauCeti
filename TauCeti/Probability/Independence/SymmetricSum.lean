/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.IdentDistribIndep
public import TauCeti.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.LpSeminorm.Reflection

/-!
# Deleting independent symmetric noise

If `Y` and `Z` are independent and the law of `Z` is invariant under negation, then
`Y + Z` and `Y - Z` have the same law. Consequently deleting `Z` cannot increase the
`Lᵖ` norm for `1 ≤ p ≤ ∞`. This remains valid when neither summand is known to be in
`Lᵖ`: reflection expresses the retained summand as the midpoint of the two sums.
For every exponent, an independent sum is in `Lᵖ` exactly when both summands are,
even without symmetry, by `ProbabilityTheory.IndepFun.memLp_add_iff`.

The target need not be complete or second countable. Almost everywhere strong
measurability suffices for the addition map on the product of the two laws.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis,
  *Analysis in Banach Spaces II: Probabilistic Methods and Operator Theory*,
  §6.1, pp. 5–10.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.IndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Reflecting independent symmetric noise preserves the law of a sum. -/
theorem identDistrib_add_sub [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [TopologicalSpace.PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    {Y Z : Ω → E} (h : IndepFun Y Z μ)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    (hsymm : (μ.map Z).IsNegInvariant) : IdentDistrib (Y + Z) (Y - Z) μ μ := by
  have := hsymm
  have hZ' := hasLaw_map hZ.aemeasurable
  have hneg : IdentDistrib Z (-Z) μ μ := by
    simpa only [Function.comp_def, Pi.neg_def] using
      hZ'.identDistrib ((Measure.measurePreserving_neg _).comp_hasLaw hZ')
  have hadd := hY.aestronglyMeasurable_id_map.comp_fst.add
    hZ.aestronglyMeasurable_id_map.comp_snd
  rw [← h.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable] at hadd
  simpa only [Function.comp_def, id_eq, Pi.add_def, Pi.sub_def, Pi.neg_def, sub_eq_add_neg] using
    ((IdentDistrib.refl hY.aemeasurable).prodMk hneg h h.neg_right).comp_of_aemeasurable
      hadd.aemeasurable

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Y Z : Ω → E}

/-- Deleting independent symmetric noise does not increase any `Lᵖ` norm with `1 ≤ p ≤ ∞`.
Neither summand is assumed to belong to `Lᵖ`. This is the two-summand counterpart of
`ProbabilityTheory.iIndepFun.eLpNorm_finsetSum_le_of_subset`, allowing seminormed targets. -/
theorem eLpNorm_le_eLpNorm_add (h : IndepFun Y Z μ)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    (hsymm : (μ.map Z).IsNegInvariant) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm Y p μ ≤ eLpNorm (Y + Z) p μ := by
  have := hsymm
  have hfst := hY.aestronglyMeasurable_id_map.comp_fst (ν := μ.map Z)
  have hadd := hfst.add hZ.aestronglyMeasurable_id_map.comp_snd
  have hle := TauCeti.eLpNorm_le_eLpNorm_add_of_measurePreserving
    (f := Prod.fst) (g := Prod.snd) hp
    ((MeasurePreserving.id (μ.map Y)).prod (Measure.measurePreserving_neg (μ.map Z)))
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
  rw [← h.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable] at hfst hadd hle
  simpa only [Function.comp_def, id_eq, Pi.add_def] using
    (eLpNorm_map_measure hfst (hY.aemeasurable.prodMk hZ.aemeasurable)).symm.trans_le
      (hle.trans_eq (eLpNorm_map_measure hadd (hY.aemeasurable.prodMk hZ.aemeasurable)))

end ProbabilityTheory.IndepFun
