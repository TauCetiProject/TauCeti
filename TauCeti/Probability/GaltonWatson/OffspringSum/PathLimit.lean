/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
public import TauCeti.Topology.ContinuousMap.Interpolate
public import TauCeti.Topology.ContinuousMap.Stopped
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Combinatorics.Tree.Plane.Interpolated.Path
import TauCeti.Data.List.OfFn
import TauCeti.MeasureTheory.Constructions.Pi.Cond
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.StoppedPath
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Limits of the paths of conditioned offspring numbers from their limits before a time `a < 1`

Let `x_1, …, x_n` be independent numbers of law `ν`, conditioned on `x_1 + ⋯ + x_n = n - 1`. Their
Łukasiewicz path `W_k = (x_1 - 1) + ⋯ + (x_k - 1)` is then a discrete bridge, which ends at `-1`.
Before a time `a n`, with `a < 1`, it can be compared with the path of independent numbers. This
file extends limits in distribution obtained in this way from `[0, a]`, for all `a < 1`, to
`[0, 1]`: it proves that if the path, rescaled in any way and interpolated linearly to a continuous
path on `[0, 1]`, converges in distribution to some random path when stopped at each `a < 1`, then
it does so without stopping.

The conditioned numbers are exchangeable, so the reversed path `k ↦ W_n - W_{n - k}` has the law of
the path. Its convergence before one positive time shows that the path does not oscillate just
before the time `1`. Nothing else is used: the law `ν` need not be critical or have a variance, and
the limit need not be a bridge.

## Main results

* `MeasureTheory.TendstoInDistribution.interpolate_lukasiewiczPath_of_forall_stopAt`: the statement
  for any random words whose law is invariant under reversal.
* `MeasureTheory.Measure.tendsto_integral_interpolate_lukasiewiczPath_cond_of_forall_stopAt`: the
  statement for conditioned offspring numbers, in terms of bounded continuous test functions.

## References

* T. Duquesne, *A limit theorem for the contour process of conditioned Galton–Watson trees*,
  Ann. Probab. **31** (2003), 996–1027, (36)–(37), p. 1021, for the use of exchangeability to
  control the end of the path.
* T. M. Liggett, *An invariance principle for conditioned sums of independent random variables*,
  J. Math. Mech. **18** (1968), 559–570.
-/

public section

open Filter ProbabilityTheory TauCeti unitInterval
open scoped BoundedContinuousFunction Topology

namespace MeasureTheory

/-- **Limits of the paths of reversible random words.** Let `κ i` be a law on the words of `n i`
natural numbers which is invariant under the reversal of the word, for all `i` large enough along
the filter `l`. Suppose that, for every `a < 1`, the Łukasiewicz path of the word, divided by `c i`,
interpolated and stopped at `a`, converges in distribution to `Z` stopped at `a`. Then the
interpolated path itself converges in distribution to `Z`. -/
theorem TendstoInDistribution.interpolate_lukasiewiczPath_of_forall_stopAt {ι Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι} {n : ι → ℕ}
    {κ : ∀ i, Measure (Fin (n i) → ℕ)} [∀ i, IsProbabilityMeasure (κ i)] {c : ι → ℝ}
    {Z : Ω → C(I, ℝ)}
    (hκ : ∀ᶠ i in l, MeasurePreserving (fun x : Fin (n i) → ℕ ↦ x ∘ Fin.rev) (κ i) (κ i))
    (h : ∀ a < 1, TendstoInDistribution (fun i x ↦ stopAt a (interpolate (n i) fun k ↦
      ((List.ofFn x).lukasiewiczPath k : ℝ) / c i)) l (fun ω ↦ stopAt a (Z ω)) κ P) :
    TendstoInDistribution (fun i x ↦ interpolate (n i) fun k ↦
      ((List.ofFn x).lukasiewiczPath k : ℝ) / c i) l Z κ P := by
  let X (i : ι) (x : Fin (n i) → ℕ) : C(I, ℝ) :=
    interpolate (n i) fun k ↦ ((List.ofFn x).lukasiewiczPath k : ℝ) / c i
  obtain ⟨δ, hδ0, hδ1⟩ := exists_between (zero_lt_one' I)
  -- The path of the reversed word has the same law, and reads the path backwards.
  refine .of_forall_stopAt_of_dist_symm_le (Y := fun i x ↦ X i (x ∘ Fin.rev)) hδ0 h
    ((h δ hδ1).congr_map (fun _ ↦ .of_discrete) (h δ hδ1).aemeasurable_limit ?_ rfl)
    (.of_forall fun i ↦ .of_forall fun x s t ↦ ?_)
  · filter_upwards [hκ] with i hi
    conv_lhs => rw [← hi.map_eq]
    exact Measure.map_map .of_discrete .of_discrete
  · have hrev (s : I) : X i (x ∘ Fin.rev) s = X i x 1 - X i x (σ s) := by
      simpa only [X, List.reverse_ofFn, List.length_ofFn] using
        interpolate_lukasiewiczPath_reverse_apply (List.ofFn x) (c i) s
    simpa only [hrev, dist_sub_left] using le_refl (dist (X i x (σ s)) (X i x (σ t)))

/-- **Limits of the paths of conditioned offspring numbers.** Let `ν` be any measure on `ℕ`.
Consider `n i` independent numbers of law `ν`, conditioned on adding up to `n i - 1`, and their
Łukasiewicz path divided by `c i` and interpolated. If, for every `a < 1`, this path stopped at `a`
converges in distribution to `Z` stopped at `a` along the filter `l`, then the path itself converges
in distribution to `Z`. Both convergences are stated with bounded continuous test functions. The
conditioned measure is `0` when the conditioning event has mass `0` or `∞`; the assumption excludes
this for `i` large enough. No measurability of `Z` is assumed. -/
theorem Measure.tendsto_integral_interpolate_lukasiewiczPath_cond_of_forall_stopAt (ν : Measure ℕ)
    {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {l : Filter ι}
    {n : ι → ℕ} {c : ι → ℝ} {Z : Ω → C(I, ℝ)}
    (h : ∀ a < 1, ∀ F : C(I, ℝ) →ᵇ ℝ, Tendsto (fun i ↦ ∫ x, F (stopAt a (interpolate (n i) fun k ↦
        ((List.ofFn x).lukasiewiczPath k : ℝ) / c i))
          ∂(Measure.pi fun _ : Fin (n i) ↦ ν)[|{x | ∑ j, x j + 1 = n i}]) l
      (𝓝 (∫ ω, F (stopAt a (Z ω)) ∂P))) (F : C(I, ℝ) →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, F (interpolate (n i) fun k ↦
        ((List.ofFn x).lukasiewiczPath k : ℝ) / c i)
          ∂(Measure.pi fun _ : Fin (n i) ↦ ν)[|{x | ∑ j, x j + 1 = n i}]) l
      (𝓝 (∫ ω, F (Z ω) ∂P)) := by
  set κ : ∀ i, Measure (Fin (n i) → ℕ) := fun i ↦
    (Measure.pi fun _ : Fin (n i) ↦ ν)[|{x | ∑ j, x j + 1 = n i}]
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  -- The conditioned laws are eventually probability measures: take `F = 1` in the assumption.
  have hprob : ∀ᶠ i in l, IsProbabilityMeasure (κ i) :=
    eventually_isProbabilityMeasure_of_tendsto_measureReal_univ <| by
      simpa using h 0 zero_lt_one (.const _ 1)
  -- Restrict to the indices for which this is the case.
  let S : Set ι := {i | IsProbabilityMeasure (κ i)}
  have hS : Set.range ((↑) : S → ι) ∈ l := by rwa [Subtype.range_coe]
  have (j : S) : IsProbabilityMeasure (κ j) := j.property
  have : (Filter.comap ((↑) : S → ι) l).NeBot := hl.comap_of_range_mem hS
  rw [← tendsto_comap'_iff hS]
  -- The conditioned numbers are exchangeable, so their law is invariant under reversal.
  have hrev (i : ι) : MeasurePreserving (fun x : Fin (n i) → ℕ ↦ x ∘ Fin.rev) (κ i) (κ i) := by
    have hcoe : ⇑(Fin.revPerm : Equiv.Perm (Fin (n i))) = Fin.rev := funext Fin.revPerm_apply
    exact hcoe ▸ Measure.measurePreserving_comp_perm_cond_pi ν Fin.revPerm fun x ↦ by
      simp only [Set.mem_ofPred_eq, Function.comp_apply, Equiv.sum_comp Fin.revPerm x]
  have hlim : TendstoInDistribution (fun (j : S) x ↦ interpolate (n j) fun k ↦
      ((List.ofFn x).lukasiewiczPath k : ℝ) / c j) (Filter.comap (↑) l) Z (fun j ↦ κ j) P :=
    .interpolate_lukasiewiczPath_of_forall_stopAt (.of_forall fun j ↦ hrev j) fun a ha ↦
      tendstoInDistribution_of_forall_integral_tendsto (fun _ ↦ .of_discrete)
        fun G ↦ (h a ha G).comp tendsto_comap
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hlim.forall_aemeasurable
    hlim.aemeasurable_limit).1 hlim F

end MeasureTheory
