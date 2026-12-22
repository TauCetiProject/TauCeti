/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.BlockShift
public import TauCeti.Probability.Distributions.Steinhaus.Basic
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Steinhaus contraction for Haar block shifts

Replacing Haar functions by bounded combinations of their descendants contracts the
independent unit-circle randomized norm of blocks contained in single dyadic partitions.
The contraction constant is one, with no dependence on the depth or number of blocks.
The estimates hold both at each spatial point and jointly with any spatial measure,
for every exponent at least one, including infinity, on arbitrary complex normed fibres.

This permits descendant replacement in generation-randomized dyadic shifts while
retaining the upper Steinhaus martingale constant. The comparison is with the original
randomized Haar blocks; no martingale or UMD bound is assumed or proved here.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.1 (randomized Haar shifts).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal unitInterval

namespace TauCeti.unitInterval

section PhaseContraction

variable {E Ω ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {ε : ι → Ω → Circle}
  {p : ℝ≥0∞}

/-- Replacing Haar blocks contained in single dyadic partitions by bounded descendant
generators contracts every independent unit-circle randomization, pointwise in space.
The constant is one, including at the infinite exponent. -/
theorem eLpNorm_sum_phase_smul_sum_Ico_haarBlockGenerator_smul_le
    (hε : IndependentPhases μ ε) {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (m n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, n i ≤ 2 * m i)
    (hp : 1 ≤ p) (c : ι → ℕ → E) (x : I) :
    eLpNorm (fun ω ↦ ∑ i, (ε i ω : ℂ) • ∑ j ∈ Finset.Ico (m i) (n i),
      haarBlockGenerator r a (j - 1) x • c i j) p μ ≤
    eLpNorm (fun ω ↦ ∑ i, (ε i ω : ℂ) • ∑ j ∈ Finset.Ico (m i) (n i),
      haarFun j x • c i j) p μ := by
  classical
  choose t ht he using fun i ↦
    exists_sum_Ico_haarBlockGenerator_smul_eq_smul (r := r) ha (hm i) (hn i) (c i) x
  have hb := hε.eLpNorm_sum_mul_smul_le
    (fun i ↦ ∑ j ∈ Finset.Ico (m i) (n i), haarFun j x • c i j)
    (c := fun i ↦ (t i : ℂ)) (fun i ↦ by simpa using ht i) hp
  refine le_of_eq_of_le ?_ hb
  congr 1
  funext ω
  apply Finset.sum_congr rfl
  intro i _
  rw [he i, ← Complex.coe_smul (t i), smul_smul, mul_comm]

/-- Bounded descendant replacement is a contraction for the joint spatial and independent
unit-circle randomized norm of Haar blocks. Each parent block lies in one dyadic partition;
the partitions and vector coefficients may vary with the randomization index. No UMD or
completeness assumption on the fibre is needed. -/
theorem eLpNorm_sum_phase_smul_sum_Ico_haarBlockGenerator_smul_prod_le
    (hε : IndependentPhases μ ε) {r : ℕ} {a : ℕ → ℝ}
    (ha : ∀ j, 0 < j → |a j| ≤ 1) (m n : ι → ℕ)
    (hm : ∀ i, 0 < m i) (hn : ∀ i, n i ≤ 2 * m i)
    (hp : 1 ≤ p) (c : ι → ℕ → E) (ν : Measure I) :
    eLpNorm (fun z : I × Ω ↦ ∑ i, (ε i z.2 : ℂ) •
      ∑ j ∈ Finset.Ico (m i) (n i), haarBlockGenerator r a (j - 1) z.1 • c i j)
        p (ν.prod μ) ≤
    eLpNorm (fun z : I × Ω ↦ ∑ i, (ε i z.2 : ℂ) •
      ∑ j ∈ Finset.Ico (m i) (n i), haarFun j z.1 • c i j) p (ν.prod μ) := by
  have := hε.independent.isProbabilityMeasure
  have hmeas (b : ι → ℕ → I → ℝ) (hb : ∀ i j, Measurable (b i j)) :
      StronglyMeasurable (fun z : I × Ω ↦ ∑ i, (ε i z.2 : ℂ) •
        ∑ j ∈ Finset.Ico (m i) (n i), b i j z.1 • c i j) := by
    apply Finset.stronglyMeasurable_fun_sum
    intro i _
    apply ((hε.measurable i).subtypeVal.stronglyMeasurable
      |>.comp_measurable measurable_snd).smul
    exact Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      ((hb i j).stronglyMeasurable.comp_measurable
        measurable_fst).smul_const _
  have hleft := hmeas (fun _ j ↦ haarBlockGenerator r a (j - 1))
    (fun _ _ ↦ measurable_haarBlockGenerator _ _ _)
  have hright := hmeas (fun _ j ↦ haarFun j) (fun _ _ ↦ measurable_haarFun _)
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm hleft.aestronglyMeasurable,
    eLpNorm_prod_eq_eLpNorm_eLpNorm hright.aestronglyMeasurable]
  apply eLpNorm_mono_eNorm hleft.aestronglyMeasurable.eLpNorm_prod_right
  intro x
  simpa only [eNorm_eq_self] using
    eLpNorm_sum_phase_smul_sum_Ico_haarBlockGenerator_smul_le hε ha m n hm hn hp c x

end PhaseContraction

end TauCeti.unitInterval
