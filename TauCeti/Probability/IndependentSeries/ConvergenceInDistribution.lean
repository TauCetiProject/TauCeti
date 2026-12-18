/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import TauCeti.Probability.IndependentSeries.LevyEquivalence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.PositiveDefinite
import TauCeti.Analysis.PositiveDefinite.LocalConvergence
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Concentration

/-!
# Lévy's equivalence theorem for convergence in distribution

For independent summands in a finite-dimensional real inner product space, convergence in law
of the partial sums implies almost sure convergence. The limiting law may be realized on a
different probability space. No moment or symmetry condition is needed.

In fact, it suffices that the characteristic functions of the partial sums converge to nonzero
values on a neighbourhood of zero. There the characteristic function of a late block is a
quotient of two quantities with the same nonzero limit. Positive definiteness propagates the
limit `1` to every frequency. The concentration estimate
`TauCeti.tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun` then gives the
Cauchy condition in probability used in
`ProbabilityTheory.iIndepFun.ae_exists_tendsto_partialSum_of_tendsto_measure`.

## References

* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued random
  variables*, Osaka J. Math. 5 (1968), 35–48, Theorem 3.1, pp. 37–39, doi:10.18910/11410.
-/

public section

open Filter MeasureTheory Topology Finset
open TauCeti.Probability (partialSum partialSum_apply partialSum_succ partialSum_sub_partialSum)

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {X : ℕ → Ω → E}

/-- At a frequency where the partial sums have a nonzero limiting characteristic function,
the characteristic functions of blocks with both endpoints tending to infinity tend to one. -/
private theorem tendsto_charFun_map_partialSum_sub_of_ne_zero [SecondCountableTopology E]
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) {t : E} {z : ℂ} (hz : z ≠ 0)
    (h : Tendsto (fun n ↦ charFun (μ.map (partialSum X n)) t) atTop (𝓝 z)) :
    Tendsto (fun p : ℕ × ℕ ↦ charFun (μ.map (fun ω ↦
      partialSum X (max p.1 p.2) ω - partialSum X (min p.1 p.2) ω)) t) atTop (𝓝 1) := by
  have hmin : Tendsto (fun p : ℕ × ℕ ↦ min p.1 p.2) atTop atTop :=
    tendsto_atTop.2 fun n ↦ eventually_atTop_prod_self.2 ⟨n, fun _ _ ↦ le_min⟩
  have hmax : Tendsto (fun p : ℕ × ℕ ↦ max p.1 p.2) atTop atTop :=
    tendsto_atTop_mono (fun p ↦ min_le_max) hmin
  have hquot := (h.comp hmax).div (h.comp hmin) hz
  rw [div_self hz] at hquot
  refine hquot.congr' ?_
  filter_upwards [(h.comp hmin).eventually_ne hz] with p hp
  have hprod (s : Finset ℕ) := (hind.restrict s).charFun_map_fun_finsetSum_eq_prod
    (fun i _ ↦ hX i)
  simp only [Pi.div_apply, Function.comp_apply] at hp ⊢
  rw [div_eq_iff hp, mul_comm, ← Pi.mul_apply]
  have hS (n : ℕ) : partialSum X n = fun ω ↦ ∑ i ∈ range n, X i ω :=
    funext (partialSum_apply X n)
  -- The product up to the later endpoint splits into the head and the intervening block.
  simp only [partialSum_sub_partialSum X min_le_max]
  simp only [hS, hprod, prod_range_mul_prod_Ico _ min_le_max]

variable [FiniteDimensional ℝ E]

/-- **Local characteristic-function criterion for independent series.** If the characteristic
functions of the partial sums converge pointwise to nonzero values near the origin, then the
series converges almost surely. No continuity of the pointwise limit is assumed. -/
theorem ae_exists_tendsto_partialSum_of_tendsto_charFun
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (h : ∀ᶠ t in 𝓝 (0 : E), ∃ z : ℂ, z ≠ 0 ∧
      Tendsto (fun n ↦ charFun (μ.map (partialSum X n)) t) atTop (𝓝 z)) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) := by
  have := hind.isProbabilityMeasure
  let D (p : ℕ × ℕ) (ω : Ω) :=
    partialSum X (max p.1 p.2) ω - partialSum X (min p.1 p.2) ω
  have hD (p : ℕ × ℕ) : AEMeasurable (D p) μ := by
    simp only [D, partialSum_sub_partialSum X min_le_max]
    exact Finset.aemeasurable_fun_sum _ fun i _ ↦ hX i
  have hlim (t : E) : Tendsto (fun p ↦ charFun (μ.map (D p)) t) atTop (𝓝 1) := by
    refine TauCeti.tendsto_of_eventually_tendsto_of_isPositiveDefiniteSub
      (F := fun p ↦ charFun (μ.map (D p)))
      (.of_forall fun _ ↦ TauCeti.isPositiveDefiniteSub_charFun) ?_ t
    filter_upwards [h] with s hs
    obtain ⟨z, hz, hs⟩ := hs
    exact tendsto_charFun_map_partialSum_sub_of_ne_zero hind hX hz hs
  refine hind.ae_exists_tendsto_partialSum_of_tendsto_measure hX fun ε hε ↦ ?_
  -- Apply the uniform concentration estimate to one law at each pair of indices.
  have htail : Tendsto (fun p ↦ μ.map (D p) {x | ε / 2 < ‖x‖}) atTop (𝓝 0) := by
    simpa only [iSup_unique] using
      TauCeti.tendsto_iSup_measure_norm_gt_of_tendsto_iSup_norm_one_sub_charFun
      (ν := fun p (_ : Unit) ↦ μ.map (D p))
      (fun t ↦ by
        simpa only [ciSup_unique, sub_self, norm_zero] using ((hlim t).const_sub 1).norm)
      (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun _ ↦ bot_le) fun p ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hD p)
    (measurableSet_lt measurable_const continuous_norm.measurable)]
  refine measure_mono fun ω hω ↦ (half_lt_self hε).trans_le ?_
  have heq : ‖D p ω‖ = dist (partialSum X p.1 ω) (partialSum X p.2 ω) := by
    rcases le_total p.1 p.2 with hp | hp <;>
      simp [D, hp, ← dist_eq_norm, dist_comm]
  rw [heq]
  exact hω

/-- **Lévy's equivalence theorem, convergence in distribution.** If the partial sums of
independent random variables converge in law to `Z`, then they converge almost surely.
The random variable `Z` can live on a different probability space. -/
theorem ae_exists_tendsto_partialSum_of_tendstoInDistribution [IsProbabilityMeasure μ]
    (hind : iIndepFun X μ) {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {Z : Ω' → E}
    (h : TendstoInDistribution (partialSum X) atTop Z (fun _ ↦ μ) μ') :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) := by
  have hX (i : ℕ) : AEMeasurable (X i) μ := by
    have heq : X i = partialSum X (i + 1) - partialSum X i := by
      ext ω
      simp [partialSum_succ]
    rw [heq]
    exact (h.forall_aemeasurable (i + 1)).sub (h.forall_aemeasurable i)
  refine hind.ae_exists_tendsto_partialSum_of_tendsto_charFun hX ?_
  have hc : Continuous (charFun (μ'.map Z)) := by fun_prop
  have hne : ∀ᶠ t in 𝓝 (0 : E), charFun (μ'.map Z) t ≠ 0 :=
    hc.continuousAt.eventually_ne (by simp)
  exact hne.mono fun t ht ↦ ⟨_, ht, h.tendsto_charFun t⟩

end ProbabilityTheory.iIndepFun
