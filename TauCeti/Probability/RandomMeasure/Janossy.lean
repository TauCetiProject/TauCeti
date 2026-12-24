/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors.
-/
module

public import TauCeti.MeasureTheory.Measure.FactorialMeasure
public import TauCeti.MeasureTheory.Measure.PointMeasure.Factorial
public import TauCeti.MeasureTheory.Measure.PointMeasure.Restrict

/-!
# Janossy measures of point processes

The `n`th Janossy measure of a point process in a measurable window `W` is the expected
`n`th factorial power of the restriction to `W`, restricted to the event that the window contains
exactly `n` points and normalized by `1 / n!`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal
open TauCeti

namespace MeasureTheory.Measure

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- The `n`th Janossy measure of a random measure in `W`, normalized by `1 / n!`. -/
def janossyMeasure (P : Measure Ω) (N : Ω → Measure S) (W : Set S) (n : ℕ) :
    Measure (Fin n → S) :=
  ((n.factorial : ℝ≥0∞))⁻¹ •
    P.bind fun ω ↦ if N ω W = n then (N ω).restrict W |>.factorialMeasure n else 0

variable {T : Type*} [MetricSpace T] [PolishSpace T] [LocallyCompactSpace T]
  [MeasurableSpace T] [BorelSpace T] [R1Space T] [SigmaCompactSpace T] [OpensMeasurableSpace T]

omit [R1Space T] [SigmaCompactSpace T] [OpensMeasurableSpace T] in
private theorem factorialMeasure_restrict_univ_eq_descFactorial (ξ : PointMeasure T)
    {W : Set T} (hW : MeasurableSet W) (hWc : IsCompact (closure W)) (n : ℕ) :
    ((ξ : Measure T).restrict W).factorialMeasure n univ =
      ((ξ.count W).toNat.descFactorial n : ℝ≥0∞) := by
  rw [Measure.factorialMeasure_restrict ξ hW n,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hfm := PointMeasure.factorialMeasure_pi_eq_factorialCountMoment ξ
    (fun _ : Fin 1 ↦ hW)
    (fun _ ↦ by
      rw [← PointMeasure.coe_count]
      exact ENat.toENNReal_ne_top.2 (ξ.count_lt_top hWc).ne)
    Subsingleton.pairwise (fun _ : Fin n ↦ 0)
  simpa [PointMeasure.factorialCountMoment_const] using hfm

omit [R1Space T] [SigmaCompactSpace T] [OpensMeasurableSpace T] in
private theorem janossy_integrand_apply (ξ : PointMeasure T) {W : Set T}
    (hW : MeasurableSet W) (hWc : IsCompact (closure W)) (n : ℕ) :
    (if (ξ : Measure T) W = n then ((ξ : Measure T).restrict W).factorialMeasure n else 0) univ =
      (if (ξ : Measure T) W = n then (n.factorial : ℝ≥0∞) else 0) := by
  split_ifs with h
  · rw [factorialMeasure_restrict_univ_eq_descFactorial ξ hW hWc]
    have hn : ξ.count W = n := by
      rw [← PointMeasure.coe_count] at h
      exact_mod_cast h
    simp [hn, Nat.descFactorial_self]
  · rfl

/-- The total mass of the `n`th Janossy measure is the probability of exactly `n` points in `W`.
This is the normalization convention in which Janossy measures carry the factor `1 / n!`. -/
theorem janossyMeasure_univ {P : Measure Ω} {N : Ω → PointMeasure T} (hN : Measurable N)
    {W : Set T} (hW : MeasurableSet W) (hWc : IsCompact (closure W)) (n : ℕ) :
    janossyMeasure P (fun ω ↦ (N ω : Measure T)) W n univ =
      P {ω | (N ω : Measure T) W = n} := by
  have hμmeas : Measurable fun ω ↦
      if (N ω : Measure T) W = n then
        ((N ω).restrict W : Measure T).factorialMeasure n else 0 := by
    apply Measurable.ite
    · exact measurableSet_eq_fun ((Measure.measurable_coe hW).comp
        (PointMeasure.measurable_toMeasure.comp hN)) measurable_const
    · exact (PointMeasure.measurable_factorialMeasure n).comp
        ((PointMeasure.measurable_restrict hW).comp hN)
    · exact measurable_const
  have hμmeas' : Measurable fun ω ↦
      if (N ω : Measure T) W = n then
        ((N ω : Measure T).restrict W).factorialMeasure n else 0 := by
    simpa only [PointMeasure.toMeasure_restrict] using hμmeas
  rw [janossyMeasure, smul_apply]
  rw [Measure.bind_apply MeasurableSet.univ hμmeas'.aemeasurable]
  have hintegral :
      (∫⁻ ω, (if (N ω : Measure T) W = n then
        ((N ω : Measure T).restrict W).factorialMeasure n else 0) univ ∂P) =
        ∫⁻ ω, (if (N ω : Measure T) W = n then (n.factorial : ℝ≥0∞) else 0) ∂P :=
    lintegral_congr fun ω ↦ janossy_integrand_apply (N ω) hW hWc n
  rw [hintegral]
  let E : Set Ω := {ω | (N ω : Measure T) W = n}
  have hE : MeasurableSet E := by
    exact measurableSet_eq_fun ((Measure.measurable_coe hW).comp
      (PointMeasure.measurable_toMeasure.comp hN)) measurable_const
  have hprob :
      (∫⁻ ω, (if (N ω : Measure T) W = n then (n.factorial : ℝ≥0∞) else 0) ∂P) =
        (n.factorial : ℝ≥0∞) * P E := by
    have hif : (fun ω ↦ if (N ω : Measure T) W = n then (n.factorial : ℝ≥0∞) else 0) =
        E.indicator (fun _ ↦ (n.factorial : ℝ≥0∞)) := by
      funext ω
      by_cases hω : (N ω : Measure T) W = n <;> simp [E, hω]
    rw [hif, lintegral_indicator hE, setLIntegral_const]
  rw [hprob]
  change (n.factorial : ℝ≥0∞)⁻¹ • ((n.factorial : ℝ≥0∞) * P E) = P E
  have hfac0 : (n.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have hfactop : (n.factorial : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  rw [smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel hfac0 hfactop, one_mul]

end MeasureTheory.Measure
