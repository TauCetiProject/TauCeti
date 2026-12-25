/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.Analysis.QuadraticSums.Jumps
import TauCeti.Topology.Order.Cadlag
import TauCeti.Topology.Order.FineGrid

/-!
# Sums of the jumps of a process, bounded along grids

Let `X` be a process with values in a pseudo-emetric space, indexed by a second countable linear
order, with right-continuous paths which have a left value `X' s ω` at each time `s` of a set `S`.
If the expected sums of the `p`-th powers of the increments of `X` along finite grids starting at
`r` are all bounded by `C`, then the expected sum of the `p`-th powers of the jumps of `X` at the
times of `S` after `r` is at most `C` (`IsLeast.lintegral_tsum_edist_rpow_le`). In particular that
sum is almost surely finite when `C` is (`IsLeast.ae_tsum_edist_rpow_lt_top`).

The sum over the jumps runs over uncountably many times, and it is not assumed to be measurable in
`ω`: the proof bounds it, almost everywhere, by the lower limit of sums along a sequence of grids,
which is almost everywhere measurable (`IsLeast.exists_aemeasurable_tsum_edist_rpow_le`).

The left value of a path at `s` is its limit along `atTop` on `Iio s`: the left limit when `s` is
not isolated on the left, and the value at the predecessor of `s` when there is one. A process with
almost surely càdlàg paths has left values
(`TauCeti.exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag`).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

/-- A process with almost surely càdlàg paths has left values: a process `X'` such that almost
surely `X' s ω` is the limit of the path along `atTop` on `Iio s`, at every time `s`. The left limit
of the path at `s` is then `X s ω`, when `s` is isolated on the left, or `X' s ω`. This is the
version for processes of `IsCadlag.exists_forall_tendsto_coe_Iio_atTop`. -/
theorem exists_ae_forall_tendsto_coe_Iio_atTop_of_ae_isCadlag {ι Ω E : Type*}
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → E} (hX : ∀ᵐ ω ∂P, IsCadlag (X · ω)) :
    ∃ X' : ι → Ω → E, ∀ᵐ ω ∂P,
      (∀ s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω))) ∧
        ∀ s, leftLim (X · ω) s = X s ω ∨ leftLim (X · ω) s = X' s ω := by
  classical
  have h (ω : Ω) : ∃ f' : ι → E, IsCadlag (X · ω) →
      (∀ s, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (f' s))) ∧
        ∀ s, leftLim (X · ω) s = X s ω ∨ leftLim (X · ω) s = f' s := by
    by_cases hω : IsCadlag (X · ω)
    · exact hω.exists_forall_tendsto_coe_Iio_atTop.imp fun _ hf' _ ↦ hf'
    · exact ⟨(X · ω), fun h ↦ (hω h).elim⟩
  choose f' hf' using h
  exact ⟨fun s ω ↦ f' ω s, hX.mono hf'⟩

variable {ι Ω E : Type*} [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] [PseudoEMetricSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X X' : ι → Ω → E} {J S : Set ι} [J.OrdConnected] {r : ι} {p : ℝ} {C : ℝ≥0∞}

/-- **A measurable bound on the sum of the powers of the jumps.** If the expected sums of the `p`-th
powers of the increments of `X` along the grids of `J` starting at `r` are at most `C`, then the sum
of the `p`-th powers of the jumps of `X` at the times of `S` is almost surely at most an almost
everywhere measurable function of integral at most `C`. The sum itself, over uncountably many times,
need not be measurable, so this is the form from which bounds on its tail follow. -/
theorem _root_.IsLeast.exists_aemeasurable_tsum_edist_rpow_le (hr : IsLeast J r)
    (hSJ : S ⊆ J ∩ Ioi r)
    (hX : ∀ t ∈ J, AEStronglyMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, ∀ s ∈ S, ContinuousWithinAt (X · ω) (J ∩ Ici s) s)
    (hX' : ∀ᵐ ω ∂P, ∀ s ∈ S, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hC : ∀ (N : ℕ) (u : ℕ → ι), Monotone u → (∀ i, u i ∈ J) → u 0 = r →
      ∫⁻ ω, ∑ i ∈ Finset.range N, edist (X (u i) ω) (X (u (i + 1)) ω) ^ p ∂P ≤ C) :
    ∃ g : Ω → ℝ≥0∞, AEMeasurable g P ∧
      (∀ᵐ ω ∂P, ∑' s : S, edist (X' s ω) (X s ω) ^ p ≤ g ω) ∧ ∫⁻ ω, g ω ∂P ≤ C := by
  obtain ⟨N, u, hu, huJ, hu0, hfine⟩ := hr.exists_seq_monotone_grid
  have hmeas (k : ℕ) : AEMeasurable
      (fun ω ↦ ∑ i ∈ Finset.range (N k), edist (X (u k i) ω) (X (u k (i + 1)) ω) ^ p) P :=
    Finset.aemeasurable_fun_sum _ fun i _ ↦ ((hX _ (huJ k i)).edist (hX _ (huJ k _))).pow_const p
  refine ⟨_, .liminf hmeas, ?_, (lintegral_liminf_le' hmeas).trans ?_⟩
  · filter_upwards [hcont, hX'] with ω h h'
    have hφ : Continuous (uncurry fun x y : E ↦ edist x y ^ p) :=
      ENNReal.continuous_rpow_const.comp continuous_edist
    exact hφ.lowerSemicontinuous.tsum_le_liminf_sum_range hr.1 hSJ h h'
      (fun k ↦ (hu k).monotoneOn _) (fun k i _ ↦ huJ k i) hfine
  · exact (liminf_le_liminf (Eventually.of_forall fun k ↦ hC _ _ (hu k) (huJ k) (hu0 k))).trans
      (liminf_const C).le

/-- **The expected sum of the powers of the jumps is bounded by the sums along grids.** Let `J` be
an interval with least element `r` and let `S` be a set of times of `J` after `r`. If the paths of
`X` are right-continuous in `J` at the times of `S` with left values `X' s ω`, and the expected sums
of the `p`-th powers of the increments of `X` along the grids of `J` starting at `r` are at most
`C`, then so is the expected sum of the `p`-th powers of the jumps of `X` at the times of `S`. -/
theorem _root_.IsLeast.lintegral_tsum_edist_rpow_le (hr : IsLeast J r) (hSJ : S ⊆ J ∩ Ioi r)
    (hX : ∀ t ∈ J, AEStronglyMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, ∀ s ∈ S, ContinuousWithinAt (X · ω) (J ∩ Ici s) s)
    (hX' : ∀ᵐ ω ∂P, ∀ s ∈ S, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hC : ∀ (N : ℕ) (u : ℕ → ι), Monotone u → (∀ i, u i ∈ J) → u 0 = r →
      ∫⁻ ω, ∑ i ∈ Finset.range N, edist (X (u i) ω) (X (u (i + 1)) ω) ^ p ∂P ≤ C) :
    ∫⁻ ω, ∑' s : S, edist (X' s ω) (X s ω) ^ p ∂P ≤ C := by
  obtain ⟨g, -, hle, hg⟩ := hr.exists_aemeasurable_tsum_edist_rpow_le hSJ hX hcont hX' hC
  exact (lintegral_mono_ae hle).trans hg

/-- If the expected sums of the `p`-th powers of the increments of `X` along grids are bounded by a
finite constant, then the sum of the `p`-th powers of the jumps of `X` is almost surely finite. See
`IsLeast.lintegral_tsum_edist_rpow_le` for the bound on its expectation. -/
theorem _root_.IsLeast.ae_tsum_edist_rpow_lt_top (hr : IsLeast J r) (hSJ : S ⊆ J ∩ Ioi r)
    (hX : ∀ t ∈ J, AEStronglyMeasurable (X t) P)
    (hcont : ∀ᵐ ω ∂P, ∀ s ∈ S, ContinuousWithinAt (X · ω) (J ∩ Ici s) s)
    (hX' : ∀ᵐ ω ∂P, ∀ s ∈ S, Tendsto (fun x : Iio s ↦ X x ω) atTop (𝓝 (X' s ω)))
    (hC : ∀ (N : ℕ) (u : ℕ → ι), Monotone u → (∀ i, u i ∈ J) → u 0 = r →
      ∫⁻ ω, ∑ i ∈ Finset.range N, edist (X (u i) ω) (X (u (i + 1)) ω) ^ p ∂P ≤ C) (hC_top : C ≠ ∞) :
    ∀ᵐ ω ∂P, ∑' s : S, edist (X' s ω) (X s ω) ^ p < ∞ := by
  obtain ⟨g, hgm, hle, hg⟩ := hr.exists_aemeasurable_tsum_edist_rpow_le hSJ hX hcont hX' hC
  filter_upwards [hle, ae_lt_top' hgm (hg.trans_lt hC_top.lt_top).ne] with ω h h'
  exact h.trans_lt h'

end TauCeti
