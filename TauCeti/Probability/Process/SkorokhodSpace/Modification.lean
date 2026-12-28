/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.Process.SkorokhodSpace.Topology
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Process.RightLimit
import TauCeti.Probability.Process.SkorokhodSpace.Evaluation
import TauCeti.Probability.Process.SkorokhodSpace.Measurable
import TauCeti.Topology.Order.LeftRight

/-!
# Modifications with càdlàg paths

A *càdlàg modification* of a process `X` with time `ℝ≥0` is a random element `Y` of the Skorokhod
space (`TauCeti.Cadlag`), that is, a process all of whose paths are càdlàg, with `Y t = X t` almost
surely for each time `t`. In a Hausdorff space such a modification is unique up to a null set: two
random càdlàg paths that agree almost surely at each time of a dense set are almost surely equal.

Let `S` be a dense set of times, and suppose that at every time `t` the process `X` is
right-continuous in measure along `S`: `X s` tends to `X t` in measure as `s` decreases to `t` in
`S`. If almost every path of `X` has, at every time, a right limit along `S`, and these right limits
form a càdlàg path, then this path is a modification of `X`.

This gives a construction of càdlàg modifications by approximation. If random càdlàg paths `Z i`
have tight laws and their values converge almost surely to those of `X` at each time of `S`, then
almost every family `Z i ω` has a cluster point in the Skorokhod space, which is the path of right
limits of `X` along `S`. So `X` has a càdlàg modification. The approximations need not converge in
the Skorokhod space.

## Main results

* `Dense.cadlag_ae_eq`: uniqueness of the modification.
* `Dense.exists_cadlag_modification_of_ae_tendsto`: a càdlàg modification from right limits along a
  dense set of times.
* `MeasureTheory.IsTightMeasureSet.exists_cadlag_modification`: a càdlàg modification of a limit, at
  the times of a dense set, of random càdlàg paths with tight laws.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986,
  Chapter 3, Theorem 7.8, for the limits of a tight sequence of laws.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped NNReal Topology

variable {E Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Uniqueness of càdlàg modifications.** Two random càdlàg paths in a Hausdorff space that agree
almost surely at each time of a dense set are almost surely equal. No measurability is assumed. -/
theorem Dense.cadlag_ae_eq [TopologicalSpace E] [T2Space E] {S : Set ℝ≥0} (hS : Dense S)
    {Y Y' : Ω → Cadlag E} (h : ∀ t ∈ S, (fun ω ↦ Y ω t) =ᵐ[μ] fun ω ↦ Y' ω t) : Y =ᵐ[μ] Y' := by
  obtain ⟨D, hDS, hDc, hD⟩ := hS.exists_countable_dense_subset
  filter_upwards [(ae_ball_iff hDc).2 fun t ht ↦ h t (hDS ht)] with ω hω
  exact hD.cadlag_eq hω

variable [EMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  {X : ℝ≥0 → Ω → E}

/-- **A càdlàg modification from right limits.** Let `S` be a dense set of times. Suppose that `X t`
is almost everywhere measurable for `t ∈ S`, that at every time `t` the process `X` is
right-continuous in measure along `S`, and that almost every path of `X` has right limits along `S`
which form a càdlàg path. Then `X` has a càdlàg modification. -/
theorem Dense.exists_cadlag_modification_of_ae_tendsto {S : Set ℝ≥0} (hS : Dense S)
    (hXm : ∀ t ∈ S, AEMeasurable (X t) μ)
    (hX : ∀ t, TendstoInMeasure μ X (𝓝[S ∩ Ioi t] t) (X t))
    (hreg : ∀ᵐ ω ∂μ, ∃ x : Cadlag E, ∀ t, Tendsto (X · ω) (𝓝[S ∩ Ioi t] t) (𝓝 (x t))) :
    ∃ Y : Ω → Cadlag E, Measurable Y ∧ ∀ t, (fun ω ↦ Y ω t) =ᵐ[μ] X t := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨ω₀⟩⟩
  · exact ⟨isEmptyElim, measurable_of_empty _, fun t ↦ .of_forall isEmptyElim⟩
  have : Nonempty E := ⟨X 0 ω₀⟩
  have : Nonempty (Cadlag E) := ⟨.const (X 0 ω₀)⟩
  obtain ⟨D, hDS, hDc, hD⟩ := hS.exists_countable_dense_subset
  have hle (t : ℝ≥0) : 𝓝[D ∩ Ioi t] t ≤ 𝓝[S ∩ Ioi t] t :=
    nhdsWithin_mono t (inter_subset_inter_left _ hDS)
  -- Along `D`, replace `X` by a process `X'` with measurable coordinates.
  choose! X' hX'm hXX' using fun t (ht : t ∈ D) ↦ hXm t (hDS ht)
  -- Outside a measurable null set `N`, `X` agrees with `X'` along `D` and has regular right limits.
  obtain ⟨N, hN, hNm, hN0⟩ :=
    exists_measurable_superset_of_null (hreg.and ((ae_ball_iff hDc).2 hXX'))
  have hreg' (ω) (hω : ω ∉ N) := not_not.1 fun h ↦ hω (hN h)
  choose! x hx using fun ω hω ↦ (hreg' ω hω).1
  let Y (ω : Ω) : Cadlag E := if ω ∈ N then .const (X 0 ω₀) else x ω
  refine ⟨Y, Cadlag.measurable_iff_eval.2 fun t ↦ ?_, fun t ↦ ?_⟩
  · -- `Y t` is the limit of the measurable functions `X' (u n)` for a sequence `u` in `D`.
    obtain ⟨u, -, hu, hut⟩ := hD.exists_seq_strictAnti_tendsto t
    have hu' : Tendsto u atTop (𝓝[D ∩ Ioi t] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hut, .of_forall fun n ↦ (hu n).symm⟩
    refine measurable_of_tendsto_metrizable (f := fun n ω ↦ if ω ∈ N then X 0 ω₀ else X' (u n) ω)
      (fun n ↦ measurable_const.ite hNm (hX'm _ (hu n).2)) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ N
    · simp [Y, hω]
    · simpa [Y, hω, comp_def] using (((hx ω hω t).mono_left (hle t)).comp hu').congr
        fun n ↦ (hreg' ω hω).2 _ (hu n).2
  · have := hDc.isCountablyGenerated_nhdsWithin_inter_Ioi t
    have : (𝓝[D ∩ Ioi t] t).NeBot := hD.nhdsWithin_inter_Ioi_neBot
    filter_upwards [((hX t).mono (hle t)).rightLimWithin_ae_eq
      (hreg.mono fun ω ⟨y, hy⟩ ↦ ⟨y t, (hy t).mono_left (hle t)⟩),
      measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω hωN
    simp only [Y, hωN, ite_false]
    exact (((hx ω hωN t).mono_left (hle t)).rightLimWithin_eq).symm.trans hω

/-- **A càdlàg modification from tight approximations.** Let the random càdlàg paths `Z i` have
tight laws, and let their values at each time `t` of a dense set `S` converge almost surely to `X t`
along a nontrivial countably generated filter. If at every time `X` is right-continuous in measure
along `S`, then `X` has a càdlàg modification. -/
theorem MeasureTheory.IsTightMeasureSet.exists_cadlag_modification {ι : Type*} {l : Filter ι}
    [l.NeBot] [l.IsCountablyGenerated] {Z : ι → Ω → Cadlag E}
    (h : IsTightMeasureSet (range fun i ↦ μ.map (Z i))) (hZm : ∀ i, AEMeasurable (Z i) μ)
    {S : Set ℝ≥0} (hS : Dense S)
    (hZ : ∀ t ∈ S, ∀ᵐ ω ∂μ, Tendsto (fun i ↦ Z i ω t) l (𝓝 (X t ω)))
    (hX : ∀ t, TendstoInMeasure μ X (𝓝[S ∩ Ioi t] t) (X t)) :
    ∃ Y : Ω → Cadlag E, Measurable Y ∧ ∀ t, (fun ω ↦ Y ω t) =ᵐ[μ] X t := by
  obtain ⟨D, hDS, hDc, hD⟩ := hS.exists_countable_dense_subset
  refine hD.exists_cadlag_modification_of_ae_tendsto
    (fun t ht ↦ aemeasurable_of_tendsto_metrizable_ae l
      (fun i ↦ (Cadlag.measurable_eval t).comp_aemeasurable (hZm i)) (hZ t (hDS ht)))
    (fun t ↦ (hX t).mono (nhdsWithin_mono t (inter_subset_inter_left _ hDS))) ?_
  filter_upwards [h.ae_exists_mapClusterPt (l := l) hZm,
    (ae_ball_iff hDc).2 fun t ht ↦ hZ t (hDS ht)] with ω ⟨x, hx⟩ hω
  exact ⟨x, hx.tendsto_cadlag_nhdsWithin hω⟩
