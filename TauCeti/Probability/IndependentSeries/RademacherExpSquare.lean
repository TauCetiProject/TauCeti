/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments
public import TauCeti.Probability.RandomSums.ExpSquare

/-!
# Exponential square integrability of Rademacher series

The limit of a Rademacher series converging in any positive finite moment has every
exponential square moment. The target may be incomplete, and real signs may act on a
complex space through its underlying real vector space.

Moment convergence transfers to `L²`. Hypercontractivity passes from finite interval
sums to each remaining tail, whose second moment tends to zero. Thus any prescribed
exponential square moment is finite for a sufficiently late tail. The finite initial
sum is essentially bounded and can be absorbed into a constant in the exponent.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.4, pp. 36–37.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum partialSum_apply partialSum_sub_partialSum)
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {a : ℕ → Ω → ℝ} {S : Ω → E}

/-- A Rademacher series converging in any positive finite moment has every exponential
square moment. There is no upper restriction on the rate `δ`. -/
theorem integrable_exp_mul_norm_sq_of_tendsto_eLpNorm_partialSum_sub_rademacherMeasure
    (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) TauCeti.Probability.rademacherMeasure μ)
    (x : ℕ → E) {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal p) μ) atTop (𝓝 0)) (δ : ℝ) :
    Integrable (fun ω ↦ Real.exp (δ * ‖S ω‖ ^ 2)) μ := by
  classical
  have : IsProbabilityMeasure μ := hi.isProbabilityMeasure
  obtain ⟨-, h2⟩ :=
    hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_hasLaw_rademacherMeasure ha x hp
      (by norm_num : (0 : ℝ) < 2) h
  have hZ (i : ℕ) : MemLp (fun ω ↦ a i ω • x i) 2 μ := by
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply] using
      (ContinuousLinearMap.toSpanSingleton ℝ (x i)).comp_memLp'
        ((ha i).memLp_rademacherMeasure 2)
  apply integrable_exp_mul_norm_sq_of_tendsto_eLpNorm_sub_of_bounded
    (f := fun n ↦ partialSum (fun i ω ↦ a i ω • x i) n)
    (fun n ↦ TauCeti.Probability.memLp_partialSum (fun i _ ↦ hZ i)) prob_le_one ?_ ?_
    (by simpa only [ENNReal.ofReal_ofNat] using h2) δ
  · intro n
    refine ⟨∑ i ∈ Finset.range n, ‖x i‖, ?_⟩
    filter_upwards [ae_all_iff.mpr (fun i ↦ (ha i).ae_norm_eq_one_of_rademacherMeasure)]
      with ω hω
    simpa only [partialSum_apply, norm_smul, hω, one_mul] using
      (norm_sum_le (Finset.range n) (fun i ↦ a i ω • x i))
  · intro n k hk
    filter_upwards [eventually_ge_atTop n] with m hnm
    have heq : partialSum (fun i ω ↦ a i ω • x i) m -
        partialSum (fun i ω ↦ a i ω • x i) n =
          fun ω ↦ ∑ i : Finset.Ico n m, a i ω • x i := by
      ext ω
      rw [Pi.sub_apply, partialSum_sub_partialSum _ hnm]
      exact (Finset.sum_attach _ _).symm
    rw [heq]
    have hnk : (2 : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 2 ≤ 2 * k)
    have his := hi.restrict (Finset.Ico n m)
    have hmom := his.eLpNorm_sum_smul_rademacherMeasure_le_sqrt_mul
      (fun i ↦ ha i) (by norm_num : (1 : ℝ) < 2) hnk (fun i : Finset.Ico n m ↦ x i)
    norm_num at hmom
    simpa using hmom

end ProbabilityTheory.iIndepFun
