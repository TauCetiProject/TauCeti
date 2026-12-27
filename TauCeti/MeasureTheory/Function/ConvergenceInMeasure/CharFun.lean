/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Integral.OuterIntegral.WeakConvergence

/-!
# Continuity in probability from characteristic functions

Let `X` be a process indexed by `ℝ≥0`, with values in a finite-dimensional real inner product space,
whose increments over intervals of equal length have the same characteristic function. If these
characteristic functions tend to `1` pointwise as the length tends to `0`, then `X` is continuous in
probability (`TauCeti.tendstoInMeasure_of_charFun_map_sub`). By Lévy's continuity theorem the
increments over shrinking intervals converge in distribution to `0`, and convergence in distribution
to a constant is convergence in probability.
-/

public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace TauCeti

/-- **Continuity in probability from characteristic functions.** Let `φ r` be the characteristic
function of the increments of `X` over all intervals of length `r`. If `φ r → 1` pointwise as
`r → 0`, then `X` is continuous in probability. -/
theorem tendstoInMeasure_of_charFun_map_sub {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {X : ℝ≥0 → Ω → E} {φ : ℝ≥0 → E → ℂ} (hm : ∀ t, AEMeasurable (X t) P)
    (h : ∀ s t, s ≤ t → charFun (P.map fun ω ↦ X t ω - X s ω) = φ (t - s))
    (hφ : ∀ u, Tendsto (φ · u) (𝓝 0) (𝓝 1)) (t : ℝ≥0) :
    TendstoInMeasure P X (𝓝 t) (X t) := by
  -- At the frequency `0` the hypotheses say that `P` has total mass `1`.
  have hone : P.real Set.univ = 1 := by
    have hmass (r : ℝ≥0) : φ r 0 = (P.real Set.univ : ℂ) := by
      have hsub : AEMeasurable (fun ω ↦ X r ω - X 0 ω) P := (hm r).sub (hm 0)
      rw [← tsub_zero r, ← h 0 r zero_le, charFun_zero,
        map_measureReal_apply_of_aemeasurable hsub .univ, Set.preimage_univ]
    have hlim := hφ 0
    simp only [hmass] at hlim
    exact_mod_cast tendsto_nhds_unique tendsto_const_nhds hlim
  have : IsProbabilityMeasure P := isProbabilityMeasure_iff_real.2 hone
  -- Ordered endpoints handle the approach to `t` from either side.
  let D (s : ℝ≥0) (ω : Ω) := X (max s t) ω - X (min s t) ω
  have hD (s) : AEMeasurable (D s) P := (hm _).sub (hm _)
  have hweak : TendstoInDistribution D (𝓝 t) id (fun _ ↦ P) (Measure.dirac 0) := by
    refine (tendstoInDistribution_iff_forall_seq_tendsto hD aemeasurable_id).mpr fun u hu ↦
      .of_tendsto_charFun (fun n ↦ hD (u n)) aemeasurable_id fun v ↦ ?_
    have hgap : Tendsto (fun s ↦ max s t - min s t) (𝓝 t) (𝓝 0) := by
      simpa using (by fun_prop : Continuous fun s : ℝ≥0 ↦ max s t - min s t).tendsto t
    rw [Measure.map_id, charFun_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero]
    exact (((hφ v).comp hgap).comp hu).congr fun n ↦ (congrFun (h _ _ min_le_max) v).symm
  have hprob := tendstoInProbability_iff_tendstoInMeasure.1
    (tendstoInOuterDistribution_dirac_iff.1 hweak.tendstoInOuterDistribution)
  refine tendstoInMeasure_iff_norm.2 fun ε hε ↦
    (tendstoInMeasure_iff_norm.1 hprob ε hε).congr fun s ↦ ?_
  rcases le_total s t with hst | hts
  · simp [D, max_eq_right hst, min_eq_left hst, norm_sub_rev]
  · simp [D, max_eq_left hts, min_eq_right hts]

end TauCeti
