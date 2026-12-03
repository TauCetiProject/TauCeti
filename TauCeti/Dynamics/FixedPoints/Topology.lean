/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Nondecreasing orbits on a closed interval

A self-map of a closed interval `[a, b]` of a conditionally complete linear order which moves no
point down has nondecreasing orbits, and each orbit converges to its supremum. When the map is
continuous on `[a, b]`, that limit is a fixed point, so if `b` is the only fixed point in `[a, b]`,
every orbit starting in `[a, b]` converges to `b`.

This is the usual way to prove convergence of a scalar iteration from below, such as the
Newton–Schulz iterations `t ↦ (3t - t³)/2` on `(0, 1]`.

## Main statements

* `Set.MapsTo.monotone_iterate_of_le_map`: if `f` maps `s` to itself and `y ≤ f y` on `s`, the
  orbit of a point of `s` is monotone.
* `Set.MapsTo.tendsto_iterate_of_le_map`: if moreover `s = [a, b]`, `f` is continuous on `s` and
  `b` is the only fixed point of `f` in `s`, the orbit converges to `b`.
-/

public section

open Filter Set Topology

namespace Set.MapsTo

variable {α : Type*} {f : α → α} {x : α}

/-- If `f` maps `s` to itself and moves no point of `s` down, then the orbit of every point of
`s` is monotone. -/
theorem monotone_iterate_of_le_map [Preorder α] {s : Set α} (hf : MapsTo f s s)
    (hle : ∀ y ∈ s, y ≤ f y) (hx : x ∈ s) : Monotone fun n ↦ f^[n] x :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [Function.iterate_succ_apply']
    exact hle _ (hf.iterate n hx)

/-- If `f` maps the closed interval `[a, b]` to itself, moves no point of it down, is continuous
on it, and has `b` as its only fixed point there, then the orbit of every point of `[a, b]`
converges to `b`. -/
theorem tendsto_iterate_of_le_map [ConditionallyCompleteLinearOrder α] [TopologicalSpace α]
    [OrderTopology α] {a b : α} (hf : MapsTo f (Icc a b) (Icc a b))
    (hle : ∀ y ∈ Icc a b, y ≤ f y) (hcont : ContinuousOn f (Icc a b))
    (hfix : ∀ y ∈ Icc a b, f y = y → y = b) (hx : x ∈ Icc a b) :
    Tendsto (fun n ↦ f^[n] x) atTop (𝓝 b) := by
  have hmem (n : ℕ) : f^[n] x ∈ Icc a b := hf.iterate n hx
  have hlim := tendsto_atTop_ciSup (hf.monotone_iterate_of_le_map hle hx)
    ⟨b, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
  have hL : ⨆ n, f^[n] x ∈ Icc a b := isClosed_Icc.mem_of_tendsto hlim (.of_forall hmem)
  -- The shifted orbit tends both to the limit and to its image, so the limit is fixed.
  have hshift : Tendsto (fun n ↦ f (f^[n] x)) atTop (𝓝 (f (⨆ n, f^[n] x))) :=
    (hcont _ hL).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall hmem⟩)
  have hfixed : f (⨆ n, f^[n] x) = ⨆ n, f^[n] x := by
    refine tendsto_nhds_unique hshift ?_
    simpa only [Function.comp_def, Function.iterate_succ_apply'] using
      hlim.comp (tendsto_add_atTop_nat 1)
  rwa [← hfix _ hL hfixed]

end Set.MapsTo
