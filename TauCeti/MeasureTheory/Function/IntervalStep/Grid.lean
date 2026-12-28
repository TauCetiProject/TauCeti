/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.EMetricSpace.PartitionVariation
import TauCeti.Topology.Order.Interval.Exhaustion

/-!
# Step functions on monotone grids

Let `u 0 ≤ u 1 ≤ ⋯ ≤ u k` be a grid in a linear order and let `f` take values in an additive
commutative group. The step function `TauCeti.gridStep f u k b` samples `f` on `[u 0, b]` at the
last of the points `u 0, …, u k` before the argument, and vanishes outside `[u 0, b]`. It is defined
as the initial value `f (u 0)` on `[u 0, b]` plus the increments `f (u (i + 1)) - f (u i)` on the
nested tails `[u (i + 1), b]`. A linear operation applied to such a step function is therefore
controlled by the increments of `f` along the grid, that is, by its variation.

## Main results

* `Monotone.add_sum_ite_sub_eq`: along a monotone grid, the increments up to `ξ` add up to the value
  at the last grid point before `ξ`.
* `Monotone.gridStep_eq` and `Monotone.gridStep_of_notMem`: the values of the step function.
* `Set.OrdConnected.exists_grids_mesh_le`: a nonempty interval, that is, an order-connected subset
  of `ℝ`, contains a sequence of finite grids with prescribed mesh bounds, such that every point of
  the interval lies between the endpoints of all but finitely many of them.
* `Set.OrdConnected.exists_tendsto_gridStep`: along suitable grids in a nonempty interval `I`, the
  step functions of every function `f` converge to `f` at each point of `I` where `f` is continuous
  within `I`, and to zero outside `I`.

Unlike the uniform sampling `MeasureTheory.intervalStep`, the grids may be arbitrary and the
interval need not be bounded or closed.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, proof of 8.3.4, pp. 194–195.
-/

public noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

section LinearOrder

variable {α E : Type*} [LinearOrder α] [AddCommGroup E] {u : ℕ → α} {b ξ : α}

/-- Along a monotone grid, the initial value plus the increments up to `ξ` is the value at the last
of the points `u 0, …, u k` that is at most `ξ`, and the initial value if there is none. -/
theorem _root_.Monotone.add_sum_ite_sub_eq (hu : Monotone u) (F : ℕ → E) (ξ : α) (k : ℕ) :
    F 0 + ∑ i ∈ Finset.range k, (if u (i + 1) ≤ ξ then F (i + 1) - F i else 0) =
      F (Nat.findGreatest (fun i ↦ u i ≤ ξ) k) := by
  have hfilter : {i ∈ Finset.range k | u (i + 1) ≤ ξ} =
      Finset.range (Nat.findGreatest (fun i ↦ u i ≤ ξ) k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h ↦ Nat.le_findGreatest h.1 h.2, fun h ↦ ⟨h.trans_le (Nat.findGreatest_le k), ?_⟩⟩
    exact (hu h).trans (Nat.findGreatest_of_ne_zero (P := fun i ↦ u i ≤ ξ) rfl (by omega))
  rw [← Finset.sum_filter, hfilter, ← Finset.eq_sum_range_sub]

/-- The step function on `[u 0, b]` with initial value `f (u 0)` and the increments of `f` along
the grid `u 0, …, u k`, written as a sum over the nested tails `[u (i + 1), b]`. -/
def gridStep (f : α → E) (u : ℕ → α) (k : ℕ) (b : α) : α → E :=
  ((Icc (u 0) b).indicator fun _ ↦ f (u 0)) +
    ∑ i ∈ Finset.range k, (Icc (u (i + 1)) b).indicator fun _ ↦ f (u (i + 1)) - f (u i)

/-- The defining formula for `gridStep`. -/
theorem gridStep_def (f : α → E) (u : ℕ → α) (k : ℕ) (b : α) :
    gridStep f u k b = ((Icc (u 0) b).indicator fun _ ↦ f (u 0)) +
      ∑ i ∈ Finset.range k, (Icc (u (i + 1)) b).indicator fun _ ↦ f (u (i + 1)) - f (u i) := (rfl)

/-- On `[u 0, b]` the step function takes the value of `f` at the last grid point before `ξ`. -/
theorem _root_.Monotone.gridStep_eq (hu : Monotone u) (f : α → E) (k : ℕ) (hξ : ξ ∈ Icc (u 0) b) :
    gridStep f u k b ξ = f (u (Nat.findGreatest (fun i ↦ u i ≤ ξ) k)) := by
  rw [← hu.add_sum_ite_sub_eq (fun i ↦ f (u i)) ξ k]
  simp [gridStep_def, indicator_apply, hξ.1, hξ.2]

/-- Outside `[u 0, b]` the step function vanishes. -/
theorem _root_.Monotone.gridStep_of_notMem (hu : Monotone u) (f : α → E) (k : ℕ)
    (hξ : ξ ∉ Icc (u 0) b) : gridStep f u k b ξ = 0 := by
  have h (i : ℕ) : ξ ∉ Icc (u (i + 1)) b := fun h ↦ hξ ⟨(hu (Nat.zero_le _)).trans h.1, h.2⟩
  simp only [gridStep_def, Pi.add_apply, Finset.sum_apply, indicator_of_notMem hξ,
    indicator_of_notMem (h _), Finset.sum_const_zero, add_zero]

/-- Step functions on grids are strongly measurable. -/
@[fun_prop]
theorem stronglyMeasurable_gridStep [TopologicalSpace α] [OrderClosedTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace E] [ContinuousAdd E]
    (f : α → E) (u : ℕ → α) (k : ℕ) (b : α) : StronglyMeasurable (gridStep f u k b) := by
  rw [gridStep_def]
  exact (stronglyMeasurable_const.indicator measurableSet_Icc).add
    (Finset.stronglyMeasurable_sum _ fun _ _ ↦ stronglyMeasurable_const.indicator measurableSet_Icc)

end LinearOrder

section Real

variable {I : Set ℝ}

/-- For every sequence of positive mesh bounds `δ n`, a nonempty order-connected set `I` contains
grids `u n 0 ≤ ⋯ ≤ u n (k n)` with gaps at most `δ n`, such that every point of `I` lies in all but
finitely many of the intervals `[u n 0, u n (k n)]`. -/
theorem _root_.Set.OrdConnected.exists_grids_mesh_le (hI : I.OrdConnected) (hne : I.Nonempty)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) :
    ∃ (k : ℕ → ℕ) (u : ℕ → ℕ → ℝ), (∀ n, Monotone (u n)) ∧ (∀ n i, u n i ∈ I) ∧
      (∀ n, ∀ i < k n, u n (i + 1) - u n i ≤ δ n) ∧
      ∀ ξ ∈ I, ∀ᶠ n in atTop, ξ ∈ Icc (u n 0) (u n (k n)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := hI.exists_iUnion_Icc_eq hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨N, hN⟩ := mem_iUnion.1 (hab.symm.subset hx)
  -- From the index `N` on, the compact intervals contain `x`, so they are nonempty.
  have hle (n : ℕ) : a (n + N) ≤ b (n + N) :=
    (ha (Nat.le_add_left N n)).trans ((hN.1.trans hN.2).trans (hb (Nat.le_add_left N n)))
  have hgrid (n : ℕ) : ∃ (k : ℕ) (u : ℕ → ℝ), Monotone u ∧ (u 0 = a (n + N) ∧ u k = b (n + N)) ∧
      (∀ i, u i ∈ Icc (a (n + N)) (b (n + N))) ∧ ∀ i < k, u (i + 1) - u i ≤ δ n := by
    obtain ⟨k, u, hu, -, hends, hmem, -, hmesh, -⟩ :=
      exists_nested_grids_tendsto_sum_edist (fun _ ↦ (0 : ℝ)) (hle n) (fun _ ↦ δ n) fun _ ↦ hδ n
    exact ⟨k 0, u 0, hu 0, hends 0, hmem 0, hmesh 0⟩
  choose k u hu hends hmem hmesh using hgrid
  refine ⟨k, u, hu, fun n i ↦ hab.subset (mem_iUnion.2 ⟨n + N, hmem n i⟩), hmesh, fun ξ hξ ↦ ?_⟩
  obtain ⟨K, hK⟩ := mem_iUnion.1 (hab.symm.subset hξ)
  filter_upwards [eventually_ge_atTop K] with n hn
  rw [(hends n).1, (hends n).2]
  exact ⟨(ha (by omega)).trans hK.1, hK.2.trans (hb (by omega))⟩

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
  -- The last grid point before `ξ` tends to `ξ`.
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

end Real

end TauCeti
