/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import TauCeti.Algebra.BigOperators.Finset.FindGreatest
import TauCeti.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Topology.Order.Interval.Grid

/-!
# Step functions on monotone grids

Let `u 0 ≤ u 1 ≤ ⋯ ≤ u k` be a grid in a preorder and let `f` take values in an additive
commutative group. The step function `TauCeti.gridStep f u k b` samples `f` on `[u 0, b]` at the
last of the points `u 0, …, u k` at or before the argument, and vanishes outside `[u 0, b]`. It is
defined as the initial value `f (u 0)` on `[u 0, b]` plus the increments `f (u (i + 1)) - f (u i)`
on the nested tails `[u (i + 1), b]`. This is used to estimate linear operations on functions with
normed values. Suppose that the image of the function equal to `c` on an interval and to zero
elsewhere always has norm at most `C ‖c‖`. Then the image of the step function has norm at most `C`
times the sum of `‖f (u 0)‖` and the variation of `f` along the grid.

## Main results

* `Monotone.gridStep_eq` and `Monotone.gridStep_of_notMem`: the values of the step function.
* `Set.OrdConnected.exists_tendsto_gridStep`: along suitable grids in a nonempty interval `I`, that
  is, an order-connected subset of `ℝ`, the step functions of every function `f` converge to `f` at
  each point of `I` where `f` is continuous within `I`, and to zero outside `I`.
* `LocallyBoundedVariationOn.exists_ae_tendsto_gridStep`: if `f` has locally bounded variation on
  `I`, then the step functions converge almost everywhere to the function equal to `f` on `I` and to
  zero outside `I`, for every measure for which points are null sets. The target is an additive
  commutative group that is also a `WeakPseudoEMetricSpace`, whose topology may be coarser than that
  of its extended distance.

Unlike the uniform sampling `MeasureTheory.intervalStep`, the grids may be arbitrary and the
interval need not be bounded or closed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of 8.3.4, pp. 194–195.
-/

public noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

section Preorder

variable {α E : Type*} [Preorder α] [AddCommGroup E] {u : ℕ → α} {b ξ : α}

/-- The step function on `[u 0, b]` with initial value `f (u 0)` and the increments of `f` along
the grid `u 0, …, u k`, written as a sum over the nested tails `[u (i + 1), b]`. -/
def gridStep (f : α → E) (u : ℕ → α) (k : ℕ) (b : α) : α → E :=
  ((Icc (u 0) b).indicator fun _ ↦ f (u 0)) +
    ∑ i ∈ Finset.range k, (Icc (u (i + 1)) b).indicator fun _ ↦ f (u (i + 1)) - f (u i)

/-- The defining formula for `gridStep`. -/
theorem gridStep_def (f : α → E) (u : ℕ → α) (k : ℕ) (b : α) :
    gridStep f u k b = ((Icc (u 0) b).indicator fun _ ↦ f (u 0)) +
      ∑ i ∈ Finset.range k, (Icc (u (i + 1)) b).indicator fun _ ↦ f (u (i + 1)) - f (u i) := (rfl)

/-- On `[u 0, b]` the step function takes the value of `f` at the last of the grid points
`u 0, …, u k` at or before `ξ`. -/
theorem _root_.Monotone.gridStep_eq [DecidableLE α] (hu : Monotone u) (f : α → E) (k : ℕ)
    (hξ : ξ ∈ Icc (u 0) b) :
    gridStep f u k b ξ = f (u (Nat.findGreatest (fun i ↦ u i ≤ ξ) k)) := by
  rw [← hu.add_sum_ite_sub_eq (fun i ↦ f (u i)) ξ k]
  simp [gridStep_def, indicator_apply, hξ.1, hξ.2]

/-- Outside `[u 0, b]` the step function vanishes. -/
@[simp]
theorem _root_.Monotone.gridStep_of_notMem (hu : Monotone u) (f : α → E) (k : ℕ)
    (hξ : ξ ∉ Icc (u 0) b) : gridStep f u k b ξ = 0 := by
  have h (i : ℕ) : ξ ∉ Icc (u (i + 1)) b := fun h ↦ hξ ⟨(hu (Nat.zero_le _)).trans h.1, h.2⟩
  simp only [gridStep_def, Pi.add_apply, Finset.sum_apply, indicator_of_notMem hξ,
    indicator_of_notMem (h _), Finset.sum_const_zero, add_zero]

/-- Step functions on grids are strongly measurable. -/
@[fun_prop]
theorem stronglyMeasurable_gridStep [TopologicalSpace α] [OrderClosedTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace E]
    (f : α → E) (u : ℕ → α) (k : ℕ) (b : α) : StronglyMeasurable (gridStep f u k b) := by
  -- The step function is simple, so addition on `E` need not be continuous.
  have h : gridStep f u k b = ⇑((SimpleFunc.const α (f (u 0))).restrict (Icc (u 0) b) +
      ∑ i ∈ Finset.range k,
        (SimpleFunc.const α (f (u (i + 1)) - f (u i))).restrict (Icc (u (i + 1)) b)) := by
    ext ξ
    simp [gridStep_def, measurableSet_Icc, ← Function.const_def]
  rw [h]
  exact SimpleFunc.stronglyMeasurable _

end Preorder

section Real

variable {I : Set ℝ}

/-- In a nonempty order-connected set `I` there is a sequence of grids along which the step
functions of every function `f` converge to `f` at all points of `I` where `f` is continuous within
`I`, and to zero at all points outside `I`. -/
theorem _root_.Set.OrdConnected.exists_tendsto_gridStep {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] (hI : I.OrdConnected) (hne : I.Nonempty) :
    ∃ (k : ℕ → ℕ) (u : ℕ → ℕ → ℝ), (∀ n, Monotone (u n)) ∧ (∀ n i, u n i ∈ I) ∧
      ∀ (f : ℝ → E) (ξ : ℝ), (ξ ∈ I → ContinuousWithinAt f I ξ) →
        Tendsto (fun n ↦ gridStep f (u n) (k n) (u n (k n)) ξ) atTop (𝓝 (I.indicator f ξ)) := by
  obtain ⟨k, u, hu, hmem, hmesh, hev⟩ :=
    hI.exists_grids_mesh_le hne (δ := fun n ↦ 1 / ((n : ℝ) + 1)) fun _ ↦ by positivity
  refine ⟨k, u, hu, hmem, fun f ξ hf ↦ ?_⟩
  by_cases hξ : ξ ∈ I
  swap
  · rw [indicator_of_notMem hξ]
    refine tendsto_const_nhds.congr fun n ↦ ((hu n).gridStep_of_notMem f _ fun h ↦ hξ ?_).symm
    exact hI.out (hmem n 0) (hmem n (k n)) h
  -- The last grid point at or before `ξ` tends to `ξ`.
  let j (n : ℕ) : ℕ := Nat.findGreatest (fun i ↦ u n i ≤ ξ) (k n)
  have hdist : ∀ᶠ n : ℕ in atTop, dist (u n (j n)) ξ ≤ 1 / ((n : ℝ) + 1) := by
    filter_upwards [hev ξ hξ] with n hn
    have hj : u n (j n) ≤ ξ :=
      Nat.findGreatest_spec (P := fun i ↦ u n i ≤ ξ) (Nat.zero_le _) hn.1
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hj)]
    rcases (Nat.findGreatest_le (P := fun i ↦ u n i ≤ ξ) (k n)).lt_or_eq with hjk | hjk
    · have hlt : ¬u n (j n + 1) ≤ ξ :=
        Nat.findGreatest_is_greatest (P := fun i ↦ u n i ≤ ξ) (Nat.lt_succ_self _) hjk
      linarith [hmesh n (j n) hjk]
    · have hjk : j n = k n := hjk
      rw [hjk]
      exact (sub_nonpos.2 hn.2).trans (by positivity)
  have hlim : Tendsto (fun n ↦ u n (j n)) atTop (𝓝[I] ξ) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) hdist
        tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n ↦ hmem n _⟩
  rw [indicator_of_mem hξ]
  exact ((hf hξ).tendsto.comp hlim).congr'
    ((hev ξ hξ).mono fun n hn ↦ ((hu n).gridStep_eq f (k n) hn).symm)

/-- Let `f` have locally bounded variation on a nonempty order-connected set `I`. Along suitable
grids in `I` the step functions of `f` converge to the function equal to `f` on `I` and to zero
elsewhere, almost everywhere for a given measure for which points are null sets. -/
theorem _root_.LocallyBoundedVariationOn.exists_ae_tendsto_gridStep {E : Type*}
    [AddCommGroup E] [TopologicalSpace E] [WeakPseudoEMetricSpace E] {f : ℝ → E}
    (hf : LocallyBoundedVariationOn f I) (hI : I.OrdConnected) (hne : I.Nonempty)
    (μ : Measure ℝ) [NullSingletonClass μ] :
    ∃ (k : ℕ → ℕ) (u : ℕ → ℕ → ℝ), (∀ n, Monotone (u n)) ∧ (∀ n i, u n i ∈ I) ∧
      ∀ᵐ ξ ∂μ, Tendsto (fun n ↦ gridStep f (u n) (k n) (u n (k n)) ξ) atTop
        (𝓝 (I.indicator f ξ)) := by
  obtain ⟨k, u, hu, hmem, hlim⟩ := hI.exists_tendsto_gridStep (E := E) hne
  refine ⟨k, u, hu, hmem, ?_⟩
  filter_upwards [hf.countable_not_continuousWithinAt.ae_notMem μ] with ξ hξ
  exact hlim f ξ fun hξI ↦ not_not.1 fun h ↦ hξ ⟨hξI, h⟩

end Real

end TauCeti
