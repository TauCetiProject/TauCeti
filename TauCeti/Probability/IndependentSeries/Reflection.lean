/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistribIndep
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.IdentDistrib.Dual
public import TauCeti.Probability.IndependentSeries.PartialSum

/-!
# Reflected limits of independent symmetric series

Suppose the partial sums of independent symmetric random vectors converge in probability
against each continuous linear functional to the evaluations of one specified random vector.
Reflecting any finite initial segment then preserves the law of that vector. This identity is
the tightness step in the Itô–Nisio argument: a compact set carrying most of the limit law also
controls the heads through its difference set.

The limit and the summands need only be almost everywhere strongly measurable, and the
ambient real normed space need be neither complete nor separable.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of Theorem 6.4.5.
* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued
  random variables*, Osaka J. Math. **5** (1968), 35–48.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (partialSum partialSum_apply aestronglyMeasurable_partialSum)
open scoped Topology

namespace TauCeti.Probability

private theorem scalar_reflected_limit_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : ℕ → Ω → ℝ}
    (hZ : ∀ i, AEMeasurable (Z i) μ) (hi : iIndepFun Z μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    {S : Ω → ℝ} (hS : AEMeasurable S μ)
    (hc : TendstoInMeasure μ (partialSum Z) atTop S) (n : ℕ) :
    IdentDistrib (fun ω ↦ S ω - 2 * partialSum Z n ω) S μ μ := by
  have := hi.isProbabilityMeasure
  let Y (i : ℕ) (ω : Ω) := if i < n then -Z i ω else Z i ω
  have hYi (i : ℕ) : IdentDistrib (Y i) (Z i) μ μ := by
    dsimp only [Y]
    split_ifs
    · exact hs i
    · exact .refl (hZ i)
  have hY : iIndepFun Y μ := hi.comp (fun i x ↦ if i < n then -x else x) fun i ↦ by
    split_ifs <;> fun_prop
  have hid := IdentDistrib.pi hYi hY hi
  have hsum (k : ℕ) : IdentDistrib
      (fun ω ↦ partialSum Z (n + k) ω - 2 * partialSum Z n ω)
      (partialSum Z (n + k)) μ μ := by
    have heq (ω : Ω) : partialSum Y (n + k) ω =
        partialSum Z (n + k) ω - 2 * partialSum Z n ω := by
      simp only [partialSum_apply, Finset.sum_range_add]
      have hhead : (∑ i ∈ Finset.range n, Y i ω) = -∑ i ∈ Finset.range n, Z i ω := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_range.mp hi)
      have htail : (∑ i ∈ Finset.range k, Y (n + i) ω) =
          ∑ i ∈ Finset.range k, Z (n + i) ω := by simp [Y]
      rw [hhead, htail]
      ring
    have hmeas : Measurable (fun z : ℕ → ℝ ↦ ∑ i ∈ Finset.range (n + k), z i) := by
      fun_prop
    simpa only [Function.comp_def, ← partialSum_apply, heq] using hid.comp hmeas
  have hshift : TendstoInMeasure μ (fun k ↦ partialSum Z (n + k)) atTop S :=
    hc.comp (by
      convert tendsto_add_atTop_nat n using 1
      funext k
      exact Nat.add_comm n k)
  have hleft := (hshift.sub (tendstoInMeasure_const (fun ω ↦ 2 * partialSum Z n ω)))
    |>.tendstoInDistribution (fun k ↦ (hsum k).aemeasurable_fst)
  have hright := hshift.tendstoInDistribution (fun k ↦ (hsum k).aemeasurable_snd)
  have hsame : TendstoInDistribution (fun k ω ↦ partialSum Z (n + k) ω -
      2 * partialSum Z n ω) atTop S (fun _ ↦ μ) μ := by
    refine ⟨fun k ↦ (hsum k).aemeasurable_fst, hS, ?_⟩
    simpa only [(hsum _).map_eq] using hright.tendsto
  exact ⟨hleft.aemeasurable_limit, hS, tendstoInDistribution_unique _ hleft hsame⟩

end TauCeti.Probability

/-- Reflecting any finite initial segment of independent symmetric random vectors preserves
the law of a prescribed weak scalar limit. Scalar convergence is in measure, separately for
each continuous linear functional; no moment assumption is imposed. -/
theorem ProbabilityTheory.iIndepFun.reflected_limit_law {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure Ω} {Z : ℕ → Ω → E}
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    {S : Ω → E} (hS : AEStronglyMeasurable S μ)
    (hc : ∀ L : StrongDual ℝ E,
      TendstoInMeasure μ (fun k ω ↦ L (partialSum Z k ω)) atTop (L ∘ S)) (n : ℕ) :
    IdentDistrib (fun ω ↦ S ω - (2 : ℝ) • partialSum Z n ω) S μ μ := by
  have := hi.isProbabilityMeasure
  refine (hS.sub ((aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)).const_smul (2 : ℝ)))
    |>.identDistrib_of_dual hS ?_
  intro L
  have hid := TauCeti.Probability.scalar_reflected_limit_law
    (fun i ↦ L.measurable.comp_aemeasurable (hZ i).aemeasurable)
    (hi.comp (fun _ ↦ L) (fun _ ↦ L.measurable))
    (fun i ↦ by simpa only [Function.comp_def, map_neg] using (hs i).comp L.measurable)
    (L.measurable.comp_aemeasurable hS.aemeasurable)
    (by
      convert hc L using 1
      funext k ω
      simp only [partialSum_apply, Function.comp_apply, map_sum]) n
  simpa only [Function.comp_def, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul,
    smul_eq_mul, partialSum_apply, map_sum]
    using hid
