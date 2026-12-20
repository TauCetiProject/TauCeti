/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.RieszPotential.Basic
public import TauCeti.MeasureTheory.Measure.Vague
public import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# The principle of descent for Riesz potentials

If locally finite measures `μs i` converge vaguely to `μ` and points `xs i` converge to `x`, then
the Riesz potential of `μ` at `x` is at most the lower limit of the potentials of `μs i` at `xs i`.
Vague convergence is tested against continuous compactly supported real functions, as in
`TauCeti/MeasureTheory/Measure/Vague.lean`.

## Main declarations

* `TauCeti.rieszPotential_le_liminf`: the principle of descent.

## References

* N. S. Landkof, *Foundations of Modern Potential Theory*, Chapter I, §3, Theorem 1.3, p. 62.
-/

public section

namespace TauCeti

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction ENNReal CompactlySupported NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Principle of descent** (Landkof, Theorem 1.3, p. 62). If the locally finite measures `μs i`
converge vaguely to `μ` along `l`, and `xs i` tends to `x` along `l`, then the Riesz potential of
`μ` at `x` is at most the lower limit of the Riesz potentials of `μs i` at `xs i`. The potential of
a measure is `rieszPotential` with the constant function `1`. -/
theorem rieszPotential_le_liminf {ι : Type*} {l : Filter ι} (α : ℝ) {μs : ι → Measure E}
    {μ : Measure E} [∀ i, IsLocallyFiniteMeasure (μs i)] [IsLocallyFiniteMeasure μ]
    (hμ : ∀ f : C_c(E, ℝ), Tendsto (fun i ↦ ∫ y, f y ∂μs i) l (𝓝 (∫ y, f y ∂μ)))
    {xs : ι → E} {x : E} (hx : Tendsto xs l (𝓝 x)) :
    rieszPotential μ α (fun _ : E ↦ (1 : ℝ)) x ≤
      liminf (fun i ↦ rieszPotential (μs i) α (fun _ : E ↦ (1 : ℝ)) (xs i)) l := by
  simp only [rieszPotential_def, eNorm_one, mul_one]
  let krn : E × E → ℝ≥0∞ := fun p ↦ ‖p.1 - p.2‖ₑ ^ (α - Module.finrank ℝ E)
  have hkrn : Continuous krn := ENNReal.continuous_rpow_const.comp
    (continuous_eNorm.comp (continuous_fst.sub continuous_snd))
  -- Fold the expanded Riesz kernel into `krn` before localizing it by cutoff functions.
  change (∫⁻ y, krn (x, y) ∂μ) ≤ liminf (fun i ↦ ∫⁻ y, krn (xs i, y) ∂μs i) l
  have hcut (χ : C(E, ℝ)) (hχcomp : HasCompactSupport χ) (hχ0 : ∀ y, 0 ≤ χ y)
      (hχ1 : ∀ y, χ y ≤ 1) :
      ∫⁻ y, ENNReal.ofReal (χ y) * krn (x, y) ∂μ ≤
        liminf (fun i ↦ ∫⁻ y, krn (xs i, y) ∂μs i) l := by
    have hlim := Measure.tendsto_withDensity_ofReal_of_tendsto_integral_compactlySupported
      hμ χ hχcomp hχ0
    have h := le_liminf_lintegral_of_tendsto_of_tendsto hkrn.lowerSemicontinuous hlim hx
    have hdens (z : E) (ρ : Measure E) :
        ∫⁻ y, krn (z, y) ∂ρ.withDensity (fun y ↦ ENNReal.ofReal (χ y)) =
          ∫⁻ y, ENNReal.ofReal (χ y) * krn (z, y) ∂ρ :=
      lintegral_withDensity_eq_lintegral_mul _ χ.continuous.measurable.ennreal_ofReal
        (hkrn.comp (continuous_const.prodMk continuous_id)).measurable
    simp only [FiniteMeasure.toMeasure_mk, hdens] at h
    refine h.trans (liminf_le_liminf (.of_forall fun i ↦ lintegral_mono fun y ↦ ?_))
    exact (mul_le_mul_left (ENNReal.ofReal_le_one.2 (hχ1 y)) _).trans_eq (one_mul _)
  rw [← setLIntegral_univ, ← Metric.iUnion_closedBall_nat (0 : E),
    setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun m n hmn ↦
      Metric.closedBall_subset_closedBall (by exact_mod_cast hmn))]
  refine iSup_le fun n ↦ ?_
  obtain ⟨χ, hχone, hχcomp, -, hχrange⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall (0 : E) n) isOpen_univ (Set.subset_univ _)
  calc
    ∫⁻ y in Metric.closedBall 0 n, krn (x, y) ∂μ
        = ∫⁻ y in Metric.closedBall 0 n, ENNReal.ofReal (χ y) * krn (x, y) ∂μ := by
      refine setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
      simp [hχone hy]
    _ ≤ ∫⁻ y, ENNReal.ofReal (χ y) * krn (x, y) ∂μ := setLIntegral_le_lintegral _ _
    _ ≤ _ := hcut χ hχcomp (fun y ↦ (hχrange y).1) (fun y ↦ (hχrange y).2)

end TauCeti
