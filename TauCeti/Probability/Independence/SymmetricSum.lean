/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.Probability.IdentDistribIndep
import Mathlib.Tactic.Module

/-!
# Deleting independent symmetric noise

If `Y` and `Z` are independent and the law of `Z` is invariant under negation, then
`Y + Z` and `Y - Z` have the same law. Consequently deleting `Z` cannot increase the
`Lᵖ` norm for `1 ≤ p ≤ ∞`. This remains valid when neither summand is known to be in
`Lᵖ`: reflection expresses each summand as a linear combination of the two sums.
In particular, for every exponent, the sum is in `Lᵖ` exactly when both summands are.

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
theorem identDistrib_add_sub [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Y Z : Ω → E} (h : IndepFun Y Z μ)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    (hsymm : (μ.map Z).IsNegInvariant) : IdentDistrib (Y + Z) (Y - Z) μ μ := by
  have := hsymm
  have hneg : IdentDistrib Z (-Z) μ μ := ⟨hZ.aemeasurable, hZ.neg.aemeasurable, by
    rw [← Measure.map_neg_eq_self (μ.map Z),
      AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hZ.aemeasurable]
    rfl⟩
  have hadd := (hY.aestronglyMeasurable_id_map.comp_quasiMeasurePreserving
    Measure.quasiMeasurePreserving_fst).add
    (hZ.aestronglyMeasurable_id_map.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [← h.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable] at hadd
  simpa only [Function.comp_def, id_eq, Pi.add_def, Pi.sub_def, Pi.neg_def, sub_eq_add_neg] using
    ((IdentDistrib.refl hY.aemeasurable).prodMk hneg h h.neg_right).comp_of_aemeasurable
      hadd.aemeasurable

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Y Z : Ω → E}

/-- Deleting independent symmetric noise does not increase any `Lᵖ` norm with `1 ≤ p ≤ ∞`.
Neither summand is assumed to belong to `Lᵖ`. -/
theorem eLpNorm_le_eLpNorm_add (h : IndepFun Y Z μ)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    (hsymm : (μ.map Z).IsNegInvariant) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm Y p μ ≤ eLpNorm (Y + Z) p μ := by
  have hid := h.identDistrib_add_sub hY hZ hsymm
  have hmid : Y = (2⁻¹ : ℝ) • ((Y + Z) + (Y - Z)) := by
    ext ω
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    module
  calc
    eLpNorm Y p μ = (2⁻¹ : ℝ≥0∞) * eLpNorm ((Y + Z) + (Y - Z)) p μ := by
      conv_lhs => rw [hmid]
      rw [eLpNorm_const_smul]
      simp [eNorm_inv, Real.eNorm_eq_ofReal]
    _ ≤ 2⁻¹ * (eLpNorm (Y + Z) p μ + eLpNorm (Y - Z) p μ) :=
      mul_le_mul_right (eLpNorm_add_le hp) _
    _ = eLpNorm (Y + Z) p μ := by
      rw [← hid.eLpNorm_eq p, ← two_mul, ← mul_assoc]
      rw [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- An independent sum with symmetric noise belongs to `Lᵖ` exactly when both summands do.
No separate moment assumptions are needed, for any exponent including infinity. -/
theorem memLp_add_iff_of_isNegInvariant (h : IndepFun Y Z μ)
    (hY : AEStronglyMeasurable Y μ) (hZ : AEStronglyMeasurable Z μ)
    (hsymm : (μ.map Z).IsNegInvariant) (p : ℝ≥0∞) :
    MemLp (Y + Z) p μ ↔ MemLp Y p μ ∧ MemLp Z p μ := by
  refine ⟨fun hadd ↦ ?_, fun hmem ↦ hmem.1.add hmem.2⟩
  have hsub := (h.identDistrib_add_sub hY hZ hsymm).memLp_snd hadd
  have hy : MemLp Y p μ := by
    convert (hadd.add hsub).const_smul (2⁻¹ : ℝ) using 1
    ext ω
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    module
  refine ⟨hy, ?_⟩
  convert hadd.sub hy using 1
  ext ω
  simp

end ProbabilityTheory.IndepFun
