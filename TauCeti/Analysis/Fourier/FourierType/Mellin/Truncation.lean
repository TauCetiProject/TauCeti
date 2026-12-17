/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.FourierType.Mellin.Basic
import Mathlib.Analysis.MellinInversion
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Boundary convergence of truncated Mellin transforms

Under a Fourier bound from `Lᵖ` to `Lᵠ`, compact truncations of a function with finite
power-weighted `Lᵖ(dt / t)` norm have Mellin transforms converging in `Lᵠ` on the corresponding
vertical line. The limit need not be given by an absolutely convergent Mellin integral.
The source exponent is finite; the target exponent may be infinity.

`TauCeti.FourierBound.exists_tendsto_eLpNorm_mellin_indicator_Icc` constructs the limit
and bounds its norm by `(2π)^(1/q) A` times the weighted source norm.

For mean representations of a Banach couple, this gives convergence of both boundary traces
of the truncated Mellin strip functions. It is the approximation needed to pass from compact
representations to their complex interpolation limits.

## References

* J. Peetre, *Sur la transformation de Fourier des fonctions à valeurs vectorielles*, Rend.
  Sem. Mat. Univ. Padova 42 (1969), 15–26, Théorème 3.1.
-/

public section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal NNReal FourierTransform Real

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {A : ℝ≥0}

omit [NormedSpace ℂ X] in
private theorem tendsto_log_truncations {w G : ℝ → X} {Gₙ : ℕ → ℝ → X}
    (hf : MemLp w p multHaar) (hp : p ≠ ⊤) (hG : MemLp G p volume)
    (hGₙ : ∀ n, MemLp (Gₙ n) p volume)
    (hG_eq : G = fun t ↦ w (Real.exp (-t)))
    (hGₙ_eq : ∀ n, Gₙ n = fun t ↦
      (Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)).indicator w (Real.exp (-t))) :
    Tendsto (fun n ↦ (hGₙ n).toLp (Gₙ n)) atTop (𝓝 (hG.toLp G)) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ Real.exp (-t)) volume multHaar :=
    ⟨Real.measurable_exp.comp measurable_neg, map_volume_exp_neg⟩
  -- The omitted portions tend to zero in the weighted source norm.
  have htail := tendsto_eLpNorm_restrict_of_ae_eventually_notMem hp hf
    (.of_forall fun _ : ℕ ↦ measurableSet_Icc.compl.nullMeasurableSet)
    (ae_eventually_mem_Icc_inv_natCast_add_one_multHaar.mono fun _ ht ↦
      ht.mono fun _ ht ↦ notMem_compl_iff.2 ht)
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2
  convert htail using 1
  ext n
  calc
    eLpNorm (Gₙ n - G) p volume =
        eLpNorm ((Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)).indicator w - w) p multHaar := by
      rw [hG_eq, hGₙ_eq]
      exact eLpNorm_comp_measurePreserving
        ((MemLp.indicator measurableSet_Icc.nullMeasurableSet hf).sub hf).aestronglyMeasurable hmp
    _ = _ := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.compl.nullMeasurableSet,
        ← eLpNorm_neg]
      congr 1
      ext t
      by_cases ht : t ∈ Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1) <;> simp [ht]

private theorem exists_fourier_log_truncation_limit (h : FourierBound X ℝ p q A)
    (hp : p ≠ ⊤) {w : ℝ → X} (hf : MemLp w p multHaar) :
    ∃ v : Lp X q volume, eLpNorm v q volume ≤ A * eLpNorm w p multHaar ∧
      Tendsto (fun n : ℕ ↦ eLpNorm
        (𝓕 (fun t : ℝ ↦ (Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)).indicator w
          (Real.exp (-t))) - (v : ℝ → X)) q volume) atTop (𝓝 0) := by
  let G : ℝ → X := fun t ↦ w (Real.exp (-t))
  let Gₙ : ℕ → ℝ → X := fun n t ↦
    (Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)).indicator w (Real.exp (-t))
  have hemb : MeasurableEmbedding fun t : ℝ ↦ Real.exp (-t) :=
    (Real.continuous_exp.measurableEmbedding Real.exp_injective).comp
      (Homeomorph.neg ℝ).measurableEmbedding
  have hmp : MeasurePreserving (fun t : ℝ ↦ Real.exp (-t)) volume multHaar :=
    ⟨hemb.measurable, map_volume_exp_neg⟩
  have hG : MemLp G p volume := hf.comp_measurePreserving hmp
  have hGₙ (n : ℕ) : MemLp (Gₙ n) p volume :=
    (MemLp.indicator measurableSet_Icc.nullMeasurableSet hf).comp_measurePreserving hmp
  have hiₙ (n : ℕ) : Integrable (Gₙ n) volume := by
    have : IsFiniteMeasure
        (multHaar.restrict (Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1))) :=
      isFiniteMeasure_restrict.2 (multHaar_Icc_lt_top (by positivity) _).ne
    have hi : IntegrableOn w (Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)) multHaar :=
      (hf.restrict _).integrable Fact.out
    have hwi : Integrable ((Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)).indicator w) multHaar :=
      hi.integrable_indicator measurableSet_Icc
    rw [← map_volume_exp_neg, hemb.integrable_map_iff] at hwi
    exact hwi
  -- Apply the bounded Fourier operator to the convergent logarithmic truncations.
  obtain ⟨U, hUA, hU⟩ := fourierBound_iff.1 h
  have hlim := U.continuous.tendsto (hG.toLp G) |>.comp
    (tendsto_log_truncations hf hp hG hGₙ rfl (fun _ ↦ rfl))
  refine ⟨U (hG.toLp G), ?_, ?_⟩
  · have hnorm : eLpNorm (hG.toLp G) p volume = eLpNorm w p multHaar := by
      rw [eLpNorm_congr_ae hG.coeFn_toLp]
      exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
    rw [← hnorm]
    exact U.eLpNorm_apply_le_of_norm_le hUA _
  · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hlim).congr fun n ↦ ?_
    apply eLpNorm_congr_ae
    exact ((hU _ ((hiₙ n).congr (hGₙ n).coeFn_toLp.symm)).trans
      (.of_forall (Real.fourier_congr_ae (hGₙ n).coeFn_toLp))).sub .rfl

/-- A Fourier bound gives an `Lᵠ` limit of Mellin transforms truncated to
`[1 / (n + 1), n + 1]`, on every vertical line where the power-weighted input is in finite
`Lᵖ(dt / t)`. The limit has the same bound as the absolutely convergent Mellin transform. -/
theorem FourierBound.exists_tendsto_eLpNorm_mellin_indicator_Icc
    (h : FourierBound X ℝ p q A) (hp : p ≠ ⊤) {f : ℝ → X} {σ : ℝ}
    (hf : MemLp (fun t ↦ t ^ σ • f t) p multHaar) :
    ∃ g : ℝ → X, MemLp g q volume ∧
      eLpNorm g q volume ≤ ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)) * A *
        eLpNorm (fun t ↦ t ^ σ • f t) p multHaar ∧
      Tendsto (fun n : ℕ ↦ eLpNorm
        ((fun s : ℝ ↦ mellin ((Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)).indicator f)
          ((σ : ℂ) + s * I)) - g) q volume) atTop (𝓝 0) := by
  obtain ⟨v, hv, hlim⟩ := exists_fourier_log_truncation_limit h hp hf
  let g : ℝ → X := fun s ↦ v ((2 * π)⁻¹ • s)
  have hscale (v : ℝ → X) :
      eLpNorm (fun s : ℝ ↦ v ((2 * π)⁻¹ • s)) q volume =
        ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)) * eLpNorm v q volume := by
    simpa only [Module.finrank_self, Nat.cast_one, abs_of_pos (by positivity : 0 < 2 * π)] using
      Measure.eLpNorm_comp_inv_smul volume v (by positivity : 2 * π ≠ 0) q
  have hg : MemLp g q volume := by
    apply (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le Fact.out)).2
    rw [hscale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top _)
  refine ⟨g, hg, ?_, ?_⟩
  · rw [hscale, mul_assoc]
    gcongr 1
  · have hlim' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((2 * π) ^ (1 / q.toReal)))
      hlim (Or.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero] at hlim'
    convert hlim' using 1
    ext n
    rw [← hscale]
    congr 1
    ext s
    simp only [Pi.sub_apply, g]
    congr 1
    let S := Icc ((n : ℝ) + 1)⁻¹ ((n : ℝ) + 1)
    have hG' : (fun t : ℝ ↦ Real.exp (-((σ : ℂ) + s * I).re * t) •
        S.indicator f (Real.exp (-t))) = fun t : ℝ ↦
        S.indicator (fun t ↦ t ^ σ • f t) (Real.exp (-t)) := by
      ext t
      by_cases ht : Real.exp (-t) ∈ S <;> simp [ht, ← Real.exp_mul, mul_comm σ t]
    rw [mellin_eq_fourier, hG', smul_eq_mul, inv_mul_eq_div]
    simp [S]

end TauCeti
