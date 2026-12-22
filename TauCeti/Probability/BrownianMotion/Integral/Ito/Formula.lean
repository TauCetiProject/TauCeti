/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.BrownianMotion.Integral.Ito.RiemannSum
import TauCeti.Probability.BrownianMotion.Taylor.Basic
import TauCeti.Probability.BrownianMotion.WeightedQuadraticVariation.Limit
import TauCeti.Probability.Process.ContinuousAE

/-!
# Itô's formula for Brownian motion

For a `C²` function `f : ℝ → ℝ` and a pre-Brownian motion `W` relative to a filtration with
almost surely continuous paths, every Itô integral `I` of `f' (W)` against `W` satisfies, almost
surely and simultaneously for all times `t`,

`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`

(`TauCeti.Probability.IsItoIntegral.ito_formula`). If `f' (W)` is predictable, such an integral
exists, is strongly progressive and is a local martingale on the raw filtration
(`TauCeti.Probability.IsFilteredPreBrownianReal.exists_isItoIntegral_ito_formula`). No growth
bound or moment assumption on `f` or its derivatives, and no usual conditions on the filtration,
are needed. For `f x = x²` this reads `W t ^ 2 = 2 ∫_0^t W dW + t`.

At a fixed time the proof splits the increment of `f (W)` over the uniform grids of `[0, t]` by
second-order Taylor expansion. The Taylor remainder vanishes in probability
(`ProbabilityTheory.IsBrownianReal.tendstoInMeasure_sub_sum_taylor_two`), the left-point sums of
`f' (W)` converge in probability to `I t`
(`TauCeti.Probability.IsItoIntegral.tendstoInMeasure_sum_mul_sub`), and the sums of `f'' (W)`
against squared increments converge in probability to the time integral of `f'' (W)`
(`TauCeti.Probability.IsFilteredPreBrownianReal.tendstoInMeasure_sum_comp_mul_sq_sub`). Both
sides have almost surely continuous paths, so equality at each fixed time gives equality at all
times outside one null set.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W I : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}

namespace IsItoIntegral

/-- Itô's formula at a fixed time, with the initial value `f (W 0)`. -/
private theorem ito_formula_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hf : ContDiff ℝ 2 f)
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I) (t : ℝ≥0) :
    (fun ω ↦ f (W t ω)) =ᵐ[P] fun ω ↦
      f (W 0 ω) + I t ω + 1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv one_le_two
  have hf'' : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by rw [iteratedDeriv_succ, iteratedDeriv_one]
  -- The uniform grids of `[0, t]` with `k + 1` steps.
  let grid (k j : ℕ) : ℝ≥0 := j / (k + 1) * t
  have hgrid (k : ℕ) : MonotoneOn (grid k) (Iic (k + 1)) := fun i _ j _ hij ↦ by
    dsimp only [grid]
    gcongr
  have hzero (k : ℕ) : grid k 0 = 0 := by simp [grid]
  have hlast (k : ℕ) : grid k (k + 1) = t := by
    simp only [grid, Nat.cast_add, Nat.cast_one]
    rw [div_self (by positivity), one_mul]
  let δ (k : ℕ) : ℝ := t * (1 / ((k : ℝ) + 1))
  have hmesh (k j : ℕ) (_ : j < k + 1) : (grid k (j + 1) : ℝ) - grid k j ≤ δ k := by
    simp only [grid, δ, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
      NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by field_simp; ring)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
  -- Second-order Taylor expansion along the grids.
  have hT := IsBrownianReal.tendstoInMeasure_sub_sum_taylor_two ⟨hW.toIsPreBrownianReal, hcont⟩ hf
    (l := atTop) (N := fun k ↦ k + 1) (grid := grid) (a := 0) (b := t)
    (.of_forall hgrid) (.of_forall hzero) (.of_forall hlast) (.of_forall hmesh) hδ
  -- The first-order sums converge to the Itô integral.
  have hL := hI.tendstoInMeasure_sum_mul_sub hW hgrid hzero hlast hmesh hδ
    (hcont.mono fun ω hω s _ ↦ (hf'.comp hω).continuousWithinAt)
    (hcont.mono fun ω hω ↦ isCompact_Icc.bddAbove_image (hf'.comp hω).norm.continuousOn)
  -- The second-order sums converge to the time integral.
  have hQ := hW.tendstoInMeasure_sum_comp_mul_sq_sub hcont hf'' (fun k ↦ hgrid k) hzero hlast
    hmesh hδ
  have hsum := (hT.add hL).add (hQ.const_smul (1 / 2 : ℝ))
  have hconst : TendstoInMeasure P (fun (_ : ℕ) ω ↦ f (W t ω) - f (W 0 ω)) atTop
      (fun ω ↦ (0 + I t ω) + (1 / 2 : ℝ) • ∫ u in (0 : ℝ)..t,
        iteratedDeriv 2 f (W u.toNNReal ω)) := by
    refine hsum.congr_left fun k ↦ ae_of_all _ fun ω ↦ ?_
    simp only [h2, smul_eq_mul]
    ring
  filter_upwards [tendstoInMeasure_ae_unique (tendstoInMeasure_const _) hconst] with ω hω
  rw [integral_timeMeasure]
  simp only [zero_add, smul_eq_mul] at hω
  linarith

/-- **Itô's formula for Brownian motion.** Let `W` be a pre-Brownian motion relative to the
filtration with almost surely continuous paths and let `f` be `C²`. Every Itô integral `I` of
`f' (W)` against `W` satisfies, outside one null set and simultaneously for all times `t`,
`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`. No growth or moment condition on `f` is
needed. -/
theorem ito_formula (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hf : ContDiff ℝ 2 f)
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I) :
    ∀ᵐ ω ∂P, ∀ t, f (W t ω) = f 0 + I t ω +
      1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have hf'' : Continuous (iteratedDeriv 2 f) := hf.continuous_iteratedDeriv 2 le_rfl
  have hindist := TauCeti.indist_of_forall_ae_eq (X := fun t ω ↦ f (W t ω))
    (X' := fun t ω ↦ f (W 0 ω) + I t ω + 1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t)
    (hcont.mono fun ω hω ↦ hf.continuous.comp hω) ?_ (ito_formula_ae_eq hW hcont hf hI)
  · filter_upwards [hindist, hW.eval_zero_ae_eq_zero] with ω hω h0 t
    simpa only [h0] using hω t
  -- The time integral is continuous in its horizon along every continuous path.
  filter_upwards [hcont, hI.ae_continuous] with ω hω hIω
  have hprim : (fun t : ℝ≥0 ↦ ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t) =
      fun t : ℝ≥0 ↦ ∫ r in (0 : ℝ)..t, iteratedDeriv 2 f (W r.toNNReal ω) :=
    funext fun t ↦ integral_timeMeasure t _
  have hc : Continuous fun t : ℝ≥0 ↦ ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
    rw [hprim]
    exact (intervalIntegral.continuous_primitive (fun a b ↦
      (hf''.comp (hω.comp continuous_real_toNNReal)).intervalIntegrable a b) 0).comp
        NNReal.continuous_coe
  exact (continuous_const.add hIω).add (continuous_const.mul hc)

end IsItoIntegral

/-- **Existence form of Itô's formula for Brownian motion.** Let `W` be a pre-Brownian motion
relative to the filtration with almost surely continuous paths, and let `f` be `C²` with
`f' (W)` predictable. Then `f' (W)` has a strongly progressive Itô integral `I` against `W`
which is a local martingale on the raw filtration, and outside one null set, for all times `t`,
`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`. -/
theorem IsFilteredPreBrownianReal.exists_isItoIntegral_ito_formula
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hf : ContDiff ℝ 2 f) (hpred : IsStronglyPredictable ℱ fun s ω ↦ deriv f (W s ω)) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I ∧
      IsStronglyProgressive ℱ I ∧ Locally (fun X ↦ Martingale X ℱ P) ℱ I P ∧
      ∀ᵐ ω ∂P, ∀ t, f (W t ω) = f 0 + I t ω +
        1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have hloc : LocallyBrownianIntegrable ℱ P fun s ω ↦ deriv f (W s ω) :=
    ⟨hpred, hcont.mono fun ω hω T ↦ by
      simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def] using
        Continuous.memLp_timeMeasure (f := fun t ↦ deriv f (W t ω))
          ((hf.continuous_deriv one_le_two).comp hω) 2 T⟩
  obtain ⟨I, hI, hprog, hmart⟩ := hloc.exists_isItoIntegral hW hcont
  exact ⟨I, hI, hprog, hmart, hI.ito_formula hW hcont hf⟩

end TauCeti.Probability
