/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.RandomSums.Coordinates
import TauCeti.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Probability.IndependentSeries.LevyEquivalence
import TauCeti.Probability.IndependentSeries.MomentConvergence

/-!
# Unconditional expansions with independent centered coordinates

For independent centered scalar coordinates in `Lᵖ`, ordered convergence of their vector
coefficient sums to a specified `Lᵖ` function is equivalent to unconditional convergence.
The exponent may be infinity, the vector space may be incomplete, and coordinates may
vanish. The summation uses Mathlib's elementary tensors
`ContinuousLinearMap.toSpanSingleton` and `ContinuousLinearMap.compLp`.

Finite-subsum contraction makes the norms of finite sums monotone under inclusion.
Consequently, a small ordered tail controls every finite subsum of that tail. This is the
step that allows ordered random series to be treated as unconditional coefficient expansions.

For independent coordinates, convergence of the ordered sums in `Lᵖ` implies almost sure
convergence to the same limit. For symmetric coordinates and finite `p`, almost sure
convergence to a specified `Lᵖ` function implies unconditional convergence in `Lᵖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.1 and (6.11), pp. 26–27, and Theorem 6.4.5.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω 𝕜 E : Type*} [MeasurableSpace Ω] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {μ : Measure Ω}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For independent centered scalar `Lᵖ` coordinates, ordered convergence to a specified
limit is equivalent to unconditional convergence of their vector coefficient sums.
This includes the exponent infinity and incomplete target spaces. -/
theorem hasSum_compLp_toSpanSingleton_iff
    {a : ℕ → Lp 𝕜 p μ} (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    (hmean : ∀ i, ∫ ω, a i ω ∂μ = 0) (x : ℕ → E) (F : Lp E p μ) :
    HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) F ↔
      Tendsto (fun n ↦ eLpNorm
        (fun ω ↦ (∑ i ∈ Finset.range n, a i ω • x i) - F ω) p μ) atTop (𝓝 0) := by
  classical
  have := hi.isProbabilityMeasure
  let f (i : ℕ) := (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)
  have hrep (s : Finset ℕ) :
      ⇑(∑ i ∈ s, f i) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, a i ω • x i :=
    Lp.coeFn_sum_toSpanSingleton_compLp s a x
  have hmono : Monotone fun s : Finset ℕ ↦ ‖∑ i ∈ s, f i‖ :=
    hi.monotone_norm_sum_compLp_toSpanSingleton hmean x
  have hbound (s : Finset ℕ) (M N : ℕ) (_ : M ≤ N) (hs : s ⊆ Finset.Ico M N) :
      ‖∑ i ∈ s, f i‖ ≤ (1 : ℝ) * ‖∑ i ∈ Finset.Ico M N, f i‖ := by
    simpa only [one_mul] using hmono hs
  rw [TauCeti.hasSum_iff_tendsto_nat_of_norm_sum_Ico_le hbound,
    Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  exact iff_of_eq (congrArg (fun g ↦ Tendsto g atTop (𝓝 0))
    (funext fun n ↦ eLpNorm_congr_ae ((hrep (Finset.range n)).sub .rfl)))

open ContinuousLinearMap
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum)

/-- For independent scalar coordinates, convergence of the ordered sums in `Lᵖ` gives
almost sure convergence to the same limit, without centering or symmetry. -/
theorem ae_tendsto_of_tendsto_sum_compLp_toSpanSingleton {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
    [NormedSpace 𝕜 E] {a : ℕ → Lp 𝕜 p μ}
    (hi : iIndepFun (fun i ↦ ⇑(a i)) μ) {x : ℕ → E} {F : Lp E p μ}
    (h : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (toSpanSingleton 𝕜 (x i)).compLp (a i))
      atTop (𝓝 F)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i ω • x i) atTop (𝓝 (F ω)) := by
  borelize E
  let Z (i : ℕ) (ω : Ω) := a i ω • x i
  have hiZ : iIndepFun Z μ := hi.comp (fun i z ↦ z • x i)
    fun _ ↦ (continuous_id.smul continuous_const).measurable
  have hsum (n : ℕ) : partialSum Z n = fun ω ↦ ∑ i ∈ Finset.range n, a i ω • x i :=
    funext (partialSum_apply Z n)
  have hc : TendstoInMeasure μ (partialSum Z) atTop F := by
    refine (tendstoInMeasure_of_tendsto_Lp h).congr_left fun n ↦ ?_
    rw [hsum]
    exact Lp.coeFn_sum_toSpanSingleton_compLp (Finset.range n) a x
  simpa only [hsum] using hiZ.ae_tendsto_partialSum_of_tendstoInMeasure_of_aestronglyMeasurable
    (fun i ↦ (Lp.aestronglyMeasurable (a i)).smul_const (x i)) hc

/-- For independent symmetric coordinates, an unconditional expansion of an `Lᵖ` function
is equivalent to almost sure convergence of the ordered sums to that function. -/
theorem hasSum_compLp_toSpanSingleton_iff_ae_tendsto
    {a : ℕ → Lp 𝕜 p μ} (hi : iIndepFun (fun i ↦ ⇑(a i)) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -a i ω) (a i) μ μ)
    (hp : p ≠ ∞) (x : ℕ → E) (F : Lp E p μ) :
    HasSum (fun i ↦ (toSpanSingleton 𝕜 (x i)).compLp (a i)) F ↔
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ∑ i ∈ Finset.range n, a i ω • x i) atTop (𝓝 (F ω)) := by
  refine ⟨fun h ↦ hi.ae_tendsto_of_tendsto_sum_compLp_toSpanSingleton h.tendsto_sum_nat,
    fun h ↦ ?_⟩
  have := hi.isProbabilityMeasure
  borelize E
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  have hp₀ : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  let Z (i : ℕ) (ω : Ω) := a i ω • x i
  have hm (i : ℕ) : Measurable (fun z : 𝕜 ↦ z • x i) :=
    (continuous_id.smul continuous_const).measurable
  have hiZ : iIndepFun Z μ := hi.comp _ hm
  have hZ (i : ℕ) : AEStronglyMeasurable (Z i) μ :=
    (Lp.aestronglyMeasurable (a i)).smul_const (x i)
  have hmean (i : ℕ) : ∫ ω, a i ω ∂μ = 0 := by
    simpa only [integral_neg, _root_.neg_eq_self] using (hs i).integral_eq
  have hsum (n : ℕ) (ω : Ω) : partialSum Z n ω = ∑ i ∈ Finset.range n, a i ω • x i :=
    partialSum_apply Z n ω
  rw [hi.hasSum_compLp_toSpanSingleton_iff hmean]
  simp_rw [← hsum] at h ⊢
  have hsZ (i : ℕ) : IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ := by
    simpa only [Z, Function.comp_def, neg_smul] using (hs i).comp (hm i)
  exact hiZ.tendsto_eLpNorm_partialSum_sub_of_memLp hZ hsZ
    (tendstoInMeasure_of_tendsto_ae (f := partialSum Z) (g := F)
      (fun n ↦ aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)) h) (Lp.memLp F) hp₀ hp

end ProbabilityTheory.iIndepFun
