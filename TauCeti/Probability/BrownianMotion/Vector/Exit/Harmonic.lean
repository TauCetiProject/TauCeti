/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Probability.BrownianMotion.Vector.InnerProduct
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Probability.BrownianMotion.Vector.Dynkin
import TauCeti.Probability.BrownianMotion.Vector.Exit.Kernel
import TauCeti.Probability.BrownianMotion.Vector.Version
import TauCeti.Probability.Process.Exit.Exhaustion
import TauCeti.Topology.Compactness.SigmaCompact

/-!
# Harmonic functions at the exit of Brownian motion from a bounded domain

Let `W` be a Brownian motion in a finite-dimensional real inner product space `E`, let `D` be a
bounded open set and let `f` be a function with values in a Banach space that is continuous on the
closure of `D` and harmonic in `D`. Then the mean of `f` at the position where `x + W` leaves `D` is
`f x`. No regularity of the boundary is assumed.

The exit time from `D` is `Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0`. If `x` is outside `D`,
it is zero almost surely, and the statement is trivial.

If `E` is nontrivial, the exit time is finite almost surely. So a solution of the Dirichlet problem
in `D` is determined by its boundary values, and for `x` in `D` its value at `x` is their mean over
the exit law from `x`. This fails if `E` is a single point and `D` is all of `E`: the boundary is
empty, and the path never leaves `D`. The theorem still holds in that case, but only because the
stopped value at an infinite time is a position of the path, and the path is constantly `x`.

In an open set `U` whose closure lies in `D`, the function `f` agrees with a `C²` function of
compact support on the whole space, and Dynkin's formula shows that the mean of `f` at the time
`min t τ` is `f x`, where `τ` is the exit time from `U`. The theorem follows by exhausting `D` by
such sets, since the exit times converge.

## Main results

* `TauCeti.Probability.IsBrownian.integral_comp_stoppedValue_hittingAfter_compl_of_harmonicOnNhd`:
  the mean of a harmonic function at the exit position is its value at the starting point.

## References

* S. Kakutani, *Two-dimensional Brownian motion and harmonic functions*, Proceedings of the Imperial
  Academy 20 (1944), 706–714.
* P. Mörters, Y. Peres, *Brownian Motion*, Cambridge University Press, 2010, Theorem 3.12.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

variable {Ω E F : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {W : ℝ≥0 → Ω → E} {D U : Set E} {f : E → F} {x : E}

/-- If `f` is harmonic near the compact closure of the open set `U` and `x ∈ U`, then the mean of
`f` at the position of `x + W` at time `min t τ` is `f x`, where `τ` is the exit time from `U`. -/
private theorem integrable_and_integral_comp_stoppedProcess [CompleteSpace F]
    (hW : IsBrownian W P) (hWm : ∀ t, StronglyMeasurable (W t)) (hWc : ∀ ω, Continuous (W · ω))
    (hW0 : ∀ ω, W 0 ω = 0) (hD : IsOpen D) (hU : IsOpen U) (hUc : IsCompact (closure U))
    (hUD : closure U ⊆ D) (hf : HarmonicOnNhd f D) (hx : x ∈ U) (t : ℝ≥0) :
    Integrable (fun ω ↦ f (stoppedProcess (fun t ω ↦ x + W t ω)
        (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Uᶜ 0) t ω)) P ∧
      ∫ ω, f (stoppedProcess (fun t ω ↦ x + W t ω)
        (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Uᶜ 0) t ω) ∂P = f x := by
  have := hW.isProbabilityMeasure
  let X : ℝ≥0 → Ω → E := fun t ω ↦ x + W t ω
  let τ : Ω → WithTop ℝ≥0 := fun ω ↦ Function.hittingAfter (X · ω) Uᶜ 0
  have hXc (ω : Ω) : Continuous (X · ω) := continuous_const.add (hWc ω)
  have hFW := hW.toIsPreBrownian.isFilteredPreBrownian_natural hWm
  have hτ : IsStoppingTime (Filtration.natural W hWm) τ :=
    Adapted.isStoppingTime_hittingAfter_compl_of_isOpen (X := X)
      (fun t ↦ (hFW.adapted t).const_add x) hXc hU 0
  -- Up to the exit time the path is in the closure of `U`, near which `f` is equal to `g`.
  have hstart (ω : Ω) : X 0 ω ∈ closure U := subset_closure (by simpa [X, hW0] using hx)
  obtain ⟨g, hg, hgc, -, -, hgf⟩ :=
    ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact (n := 2) hf.contDiffOn hUc hD hUD
  have hstop (ω : Ω) : f (stoppedProcess X τ t ω) = g (x + stoppedProcess W τ t ω) :=
    (hgf _ ((hXc ω).stoppedProcess_hittingAfter_compl_mem_closure (X := X) (hstart ω)
      zero_le)).self_of_nhds.symm
  have hint : Integrable (fun ω ↦ g (x + stoppedProcess W τ t ω)) P := by
    obtain ⟨M, hM⟩ := hg.continuous.bounded_above_of_compact_support hgc
    exact .of_bound ((hg.continuous.comp (continuous_const_add x)).comp_stronglyMeasurable
      ((hFW.adapted.stronglyAdapted.isStronglyProgressive_of_continuous
        hWc).stronglyMeasurable_stoppedProcess hτ t)).aestronglyMeasurable M
      (.of_forall fun _ ↦ hM _)
  refine ⟨hint.congr (.of_forall fun ω ↦ (hstop ω).symm),
    (integral_congr_ae (.of_forall hstop)).trans ?_⟩
  rw [hFW.integral_comp_add_stoppedProcess_of_hasCompactSupport
    (.of_forall fun ω ↦ (hWc ω).isRightContinuous) hτ hg hgc x t]
  have hzero (ω : Ω) :
      ∫ s in {s | s ≤ t ∧ (s : WithTop ℝ≥0) ≤ τ ω}, Δ g (x + W s ω) ∂nnvolume = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
    have hs := (hXc ω).mem_closure_of_le_hittingAfter_compl (X := X) (hstart ω) zero_le hs.2
    exact (laplacian_congr_nhds (hgf _ hs)).self_of_nhds.trans (hf _ (hUD hs)).2.self_of_nhds
  simp only [hzero, integral_zero, smul_zero, add_zero, (hgf x (subset_closure hx)).self_of_nhds]

/-- **Kakutani's theorem.** Let `W` be a Brownian motion in a finite-dimensional real inner product
space, and `D` a bounded open set. If `f` is continuous on the closure of `D` and harmonic in `D`,
with values in a Banach space, then for every `x` the mean of `f` at the position of `x + W` at its
first exit time from `D` is `f x`.

If `E` is nontrivial, this time is finite almost surely, and the position is a boundary point of `D`
for `x` in `D`. If `E` is a single point and `D` is all of `E`, the time is infinite, the stopped
value is `x` by convention, and the statement carries no information about boundary values. -/
theorem IsBrownian.integral_comp_stoppedValue_hittingAfter_compl_of_harmonicOnNhd [CompleteSpace F]
    (hW : IsBrownian W P) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hfc : ContinuousOn f (closure D)) (hf : HarmonicOnNhd f D) (x : E) :
    ∫ ω, f (stoppedValue (fun t ω ↦ x + W t ω)
      (fun ω ↦ Function.hittingAfter (fun t ↦ x + W t ω) Dᶜ 0) ω) ∂P = f x := by
  have := hW.isProbabilityMeasure
  rcases subsingleton_or_nontrivial E with _ | _
  · simp [Subsingleton.elim _ x]
  obtain ⟨V, hVm, hVc, hV0, hV, hVW⟩ := hW.exists_stronglyMeasurable_continuous_indist
  rw [integral_congr_ae (g := fun ω ↦ f (stoppedValue (fun t ω ↦ x + V t ω)
      (fun ω ↦ Function.hittingAfter (fun t ↦ x + V t ω) Dᶜ 0) ω))
    (hVW.mono fun ω hω ↦ by simp only [stoppedValue, hω])]
  have hXc (ω : Ω) : Continuous fun t ↦ x + V t ω := continuous_const.add (hVc ω)
  by_cases hx : x ∈ D
  swap
  · have hτ (ω : Ω) : Function.hittingAfter (fun t ↦ x + V t ω) Dᶜ 0 = (0 : ℝ≥0) :=
      Function.hittingAfter_eq_start (by simpa [hV0] using hx)
    simp [stoppedValue, hτ, hV0]
  have := hD.locallyCompactSpace
  obtain ⟨U, hU, hUc, hUD, hUmono, hUn⟩ := hD.exists_iUnion_isOpen_isCompact_closure
  -- The mean of `f` at the time `min n (τ n)` is `f x` for large `n`, where `τ n` is the exit time
  -- from `U n`. These positions stay in the compact closure of `D` and converge to the exit
  -- position from `D`.
  obtain ⟨N, hN⟩ := mem_iUnion.1 (hUn.symm ▸ hx)
  have hstop {n : ℕ} (hn : N ≤ n) := integrable_and_integral_comp_stoppedProcess hV hVm hVc hV0 hD
    (hU n) (hUc n) (hUD n) hf (hUmono hn hN) n
  obtain ⟨C, hC⟩ := hDb.isCompact_closure.exists_bound_of_continuousOn hfc
  have hmem {n : ℕ} (hn : N ≤ n) (ω : Ω) : stoppedProcess (fun t ω ↦ x + V t ω)
      (fun ω ↦ Function.hittingAfter (fun t ↦ x + V t ω) (U n)ᶜ 0) n ω ∈ closure D :=
    subset_closure (hUD n ((hXc ω).stoppedProcess_hittingAfter_compl_mem_closure
      (X := fun t ω ↦ x + V t ω) (subset_closure (by simpa [hV0] using hUmono hn hN)) zero_le))
  refine tendsto_nhds_unique (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    ((eventually_ge_atTop N).mono fun n hn ↦ (hstop hn).1.aestronglyMeasurable)
    ((eventually_ge_atTop N).mono fun n hn ↦ .of_forall fun ω ↦ hC _ (hmem hn ω))
    (integrable_const C) ?_)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun n hn ↦ (hstop hn).2.symm))
  filter_upwards [hV.toIsPreBrownian.ae_hittingAfter_compl_ne_top hDb x] with ω hω
  have hτ := (hXc ω).tendsto_hittingAfter_compl_iUnion (X := fun t ω ↦ x + V t ω) hU hUmono
  rw [hUn] at hτ
  have hmin := ((WithTop.tendsto_coe_atTop (ι := ℝ≥0)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ≥0))).min hτ
  rw [top_inf_eq] at hmin
  have hlim := ((hXc ω).tendsto _).comp ((WithTop.tendsto_untopA hω).comp hmin)
  have hev := (eventually_ge_atTop N).mono fun n hn ↦ hmem hn ω
  exact (hfc _ (isClosed_closure.mem_of_tendsto hlim hev)).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, hev⟩)

end TauCeti.Probability
