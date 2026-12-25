/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence of Riemann sums over finite partitions

Let `(A_{k,i})_i` be finite measurable partitions of a measure space, one for each index `k`, with
a value `c_{k,i}` attached to each piece. The Riemann sum `∑ᵢ μ(A_{k,i}) c_{k,i}` is the integral
of the step function equal to `c_{k,i}` on `A_{k,i}`. So if these step functions converge to `f`
almost everywhere under a common integrable bound, the Riemann sums converge to `∫ f`
(`TauCeti.tendsto_sum_measureReal_smul_of_dominated`).

In the applications `c_{k,i} = f(ξ_{k,i})` for a sample point `ξ_{k,i}` of the piece or near it,
and the pieces shrink to points. The function `f` need not be bounded: the bound only has to
control the value of `f` at the sample point of a piece by an integrable function on that piece,
which allows singularities that the sample points avoid.
-/

public section

open MeasureTheory Filter Set
open scoped Topology Function

namespace TauCeti

variable {X E ι : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {l : Filter ι} {κ : ι → Type*} [∀ k, Fintype (κ k)]

/-- **Dominated convergence of Riemann sums.** Let `(A k i)_i` be finitely many disjoint measurable
sets for each `k`, which eventually contain almost every point, with values `c k i`. If the step
functions equal to `c k i` on `A k i` converge to `f` almost everywhere, and are eventually bounded
almost everywhere by an integrable function, then the sums `∑ᵢ μ(A k i) • c k i` converge to
`∫ f`. -/
theorem tendsto_sum_measureReal_smul_of_dominated [CompleteSpace E] [l.IsCountablyGenerated]
    {A : ∀ k, κ k → Set X} {c : ∀ k, κ k → E} {f : X → E} {bound : X → ℝ}
    (hAm : ∀ k i, NullMeasurableSet (A k i) μ) (hAd : ∀ k, Pairwise (Disjoint on A k))
    (hAc : ∀ᵐ x ∂μ, ∀ᶠ k in l, ∃ i, x ∈ A k i) (hbound : Integrable bound μ)
    (hdom : ∀ᶠ k in l, ∀ᵐ x ∂μ, ∀ i, x ∈ A k i → ‖c k i‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, ∀ U ∈ 𝓝 (f x), ∀ᶠ k in l, ∀ i, x ∈ A k i → c k i ∈ U) :
    Tendsto (fun k => ∑ i, μ.real (A k i) • c k i) l (𝓝 (∫ x, f x ∂μ)) := by
  classical
  -- The step function equal to `c k i` on `A k i`, and its value on a piece.
  set F : ι → X → E := fun k x => ∑ i, (A k i).indicator (fun _ => c k i) x
  have hF {k : ι} {i : κ k} {x : X} (hx : x ∈ A k i) : F k x = c k i := by
    rw [← indicator_of_mem hx fun _ => c k i]
    exact Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem
      (disjoint_right.1 (hAd k hj) hx) _) (by simp)
  have hmeas (k : ι) (i : κ k) :
      AEStronglyMeasurable ((A k i).indicator fun _ => c k i) μ :=
    aestronglyMeasurable_const.indicator₀ (hAm k i)
  -- Each piece with a nonzero value has finite measure, by domination.
  have hint : ∀ᶠ k in l, ∫ x, F k x ∂μ = ∑ i, μ.real (A k i) • c k i := by
    filter_upwards [hdom] with k hk
    have hi (i : κ k) : Integrable ((A k i).indicator fun _ => c k i) μ := by
      refine hbound.norm.mono' (hmeas k i) (hk.mono fun x hx => ?_)
      by_cases h : x ∈ A k i
      · rw [indicator_of_mem h]
        exact (hx i h).trans (le_abs_self _)
      · rw [indicator_of_notMem h, norm_zero]
        exact norm_nonneg _
    rw [integral_finsetSum _ fun i _ => hi i]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_indicator₀ (hAm k i), setIntegral_const]
  refine (tendsto_integral_filter_of_dominated_convergence (fun x => ‖bound x‖)
    (.of_forall fun k => ?_) ?_ hbound.norm ?_).congr' hint
  · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => hmeas k i
  · filter_upwards [hdom] with k hk
    filter_upwards [hk] with x hx
    by_cases h : ∃ i, x ∈ A k i
    · obtain ⟨i, hi⟩ := h
      rw [hF hi]
      exact (hx i hi).trans (le_abs_self _)
    · have h0 : F k x = 0 :=
        Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => h ⟨i, hi⟩) _
      rw [h0, norm_zero]
      exact norm_nonneg _
  · filter_upwards [hAc, hlim] with x hx hU
    refine tendsto_def.2 fun U hU' => ?_
    filter_upwards [hx, hU U hU'] with k ⟨i, hi⟩ hk
    rw [mem_preimage, hF hi]
    exact hk i hi

end TauCeti
