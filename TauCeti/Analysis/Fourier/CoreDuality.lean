/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.TestFunctionDensity
public import TauCeti.MeasureTheory.Function.Lp.BochnerDual
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Integral.Bochner.OperatorField

/-!
# Norming Bochner functions by Fourier-core tests

A bounded measurable function with values in a Banach dual has its `L^q` norm determined by
integral pairings with inverse Fourier transforms of integrable data lying in `L¹ ∩ Lᵖ`.
The exponents `p < ∞` and `q` are conjugate. These tests suffice for adjoint Fourier multiplier
estimates without identifying the full dual of a Bochner space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.2–5.3.
-/

public section

open MeasureTheory Filter
open scoped ENNReal FourierTransform Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

namespace MeasureTheory.AEStronglyMeasurable

/-- Bounded measurable dual-valued functions are normed by the inverse Fourier core. The test
functions are inverse transforms of integrable data, required to lie in both `L¹` and `Lᵖ`.
No reflexivity or representation theorem for the dual of Bochner `Lᵖ` is needed. -/
theorem eLpNorm_le_of_forall_enorm_integral_apply_fourierInv_le
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [q.HolderConjugate p] (hp : p ≠ ∞)
    {h : V → StrongDual ℂ X} (hh : AEStronglyMeasurable h) {B : ℝ}
    (hb : ∀ᵐ x, ‖h x‖ ≤ B) {C : ℝ≥0∞}
    (htest : ∀ v : V → X, Integrable v → Integrable (𝓕⁻ v) → MemLp (𝓕⁻ v) p volume →
      ‖∫ x, h x (𝓕⁻ v x)‖ₑ ≤ C * eLpNorm (𝓕⁻ v) p volume) :
    eLpNorm h q volume ≤ C := by
  by_cases hC : C = ∞
  · simp [hC]
  refine hh.eLpNorm_le_of_forall_enorm_integral_apply_simpleFunc_le (p := p) fun g hg ↦ ?_
  obtain ⟨v, hv, h1, hpv⟩ := hg.exists_integrable_fourierInv_approximation
    ((SimpleFunc.memLp_iff_integrable hp).2 hg) hp
  have hint : Tendsto (fun n ↦ ∫ x, h x (𝓕⁻ (v n) x)) atTop
      (𝓝 (∫ x, h x (g x))) := by
    apply tendsto_integral_clm_apply_of_integral_norm_sub hh hb
      (.of_forall fun n ↦ (hv n).2.1) hg
    have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    have heq (n : ℕ) : (∫ x, ‖𝓕⁻ (v n) x - g x‖) =
        (eLpNorm (𝓕⁻ (v n) - (g : V → X)) 1 volume).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm ((hv n).2.1.sub hg).aestronglyMeasurable]
      exact integral_norm_eq_lintegral_eNorm ((hv n).2.1.sub hg).aestronglyMeasurable
    simpa only [Function.comp_def, ENNReal.toReal_zero, ← heq] using ht
  have hnorm : Tendsto (fun n ↦ eLpNorm (𝓕⁻ (v n)) p volume) atTop (𝓝 (eLpNorm g p volume)) := by
    have ht : Tendsto (fun n ↦ eLpNorm ((g : V → X) - 𝓕⁻ (v n)) p volume) atTop (𝓝 0) := by
      simpa only [eLpNorm_sub_comm] using hpv
    simpa only [sub_zero] using
      (TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub (Y := (0 : V → X)) ht)
  exact le_of_tendsto_of_tendsto hint.eNorm
    (ENNReal.Tendsto.const_mul hnorm (.inr hC))
    (.of_forall fun n ↦ htest (v n) (hv n).1 (hv n).2.1 (hv n).2.2)

end MeasureTheory.AEStronglyMeasurable
