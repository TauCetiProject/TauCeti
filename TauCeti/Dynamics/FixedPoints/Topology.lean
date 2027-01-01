/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.FixedPoints.Topology
public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Order.Iterate

/-!
# Convergence of orbits to a fixed point

The iterates of a constant map are constant from the first one on, so in any topological space
they converge to its value, which is its only fixed point (`TauCeti.tendsto_iterate_of_forall_eq`).

## Monotone orbits on a closed interval

A self-map of a closed interval `[a, b]` of a conditionally complete linear order which moves no
point down has nondecreasing orbits (`Set.MapsTo.monotone_iterate_of_le_map`), and each orbit
converges to its supremum. When the map is continuous on `[a, b]`, that limit is a fixed point,
so if `b` is the only fixed point in `[a, b]`, every orbit starting in `[a, b]` converges to `b`.
If `a` is fixed as well, the same holds for orbits starting in `(a, b]`. Dually, a self-map of
`[a, b]` which moves no point up has nonincreasing orbits, and if it is continuous on `[a, b]`
and `a` is its only fixed point there, every orbit starting in `[a, b]` converges to `a`.

This is the usual way to prove convergence of a scalar iteration from below or from above, such
as the Newton–Schulz iterations `t ↦ (3t - t³)/2` on `(0, 1]`, which converge from below.

## Main statements

* `TauCeti.tendsto_iterate_of_forall_eq`: if `f` takes the value `c` everywhere, the orbit of
  every point converges to `c`.
* `Set.MapsTo.tendsto_iterate_of_le_map`: if `f` maps `[a, b]` to itself, `y ≤ f y` on
  `[a, b]`, `f` is continuous on `[a, b]` and `b` is its only fixed point there, the orbit of
  every point of `[a, b]` converges to `b`.
* `Set.MapsTo.tendsto_iterate_of_le_map_of_mem_Ioc`: the same conclusion for orbits starting in
  `(a, b]`, when `b` is only assumed to be the only fixed point in `(a, b]`.
* `Set.MapsTo.tendsto_iterate_of_map_le`: the dual statement for maps moving no point up, whose
  orbits converge to the left endpoint `a`.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- If `f` takes the value `c` everywhere, then its iterates from any point converge to `c`. -/
theorem tendsto_iterate_of_forall_eq {X : Type*} [TopologicalSpace X] {f : X → X} {c : X}
    (hf : ∀ x, f x = c) (x : X) : Tendsto (fun n ↦ f^[n] x) atTop (𝓝 c) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_succ_apply', hf]

end TauCeti

namespace Set.MapsTo

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  {f : α → α} {a b x : α}

/-- If `f` maps the closed interval `[a, b]` to itself, moves no point of it down, is continuous
on it, and has `b` as its only fixed point there, then the orbit of every point of `[a, b]`
converges to `b`. -/
theorem tendsto_iterate_of_le_map (hf : MapsTo f (Icc a b) (Icc a b))
    (hle : ∀ y ∈ Icc a b, y ≤ f y) (hcont : ContinuousOn f (Icc a b))
    (hfix : ∀ y ∈ Icc a b, f y = y → y = b) (hx : x ∈ Icc a b) :
    Tendsto (fun n ↦ f^[n] x) atTop (𝓝 b) := by
  have hmem (n : ℕ) : f^[n] x ∈ Icc a b := hf.iterate n hx
  have hlim := tendsto_atTop_ciSup (hf.monotone_iterate_of_le_map hle hx)
    ⟨b, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
  have hL : ⨆ n, f^[n] x ∈ Icc a b := isClosed_Icc.mem_of_tendsto hlim (.of_forall hmem)
  -- The limit is a fixed point of the restriction of `f` to `[a, b]`.
  have hfixed := isFixedPt_of_tendsto_iterate (f := hf.restrict) (x := ⟨x, hx⟩) (y := ⟨_, hL⟩)
    (tendsto_subtype_rng.2 <| by simpa only [hf.coe_iterate_restrict] using hlim)
    (hcont.mapsToRestrict hf).continuousAt
  rwa [← hfix _ hL (congrArg Subtype.val hfixed)]

/-- If `f` maps the closed interval `[a, b]` to itself, moves no point of it down, is continuous
on it, and has no fixed point in `(a, b)`, then the orbit of every point of `(a, b]` converges
to `b`. Unlike `Set.MapsTo.tendsto_iterate_of_le_map`, the endpoint `a` may be fixed. -/
theorem tendsto_iterate_of_le_map_of_mem_Ioc (hf : MapsTo f (Icc a b) (Icc a b))
    (hle : ∀ y ∈ Icc a b, y ≤ f y) (hcont : ContinuousOn f (Icc a b))
    (hfix : ∀ y ∈ Ioc a b, f y = y → y = b) (hx : x ∈ Ioc a b) :
    Tendsto (fun n ↦ f^[n] x) atTop (𝓝 b) := by
  have hsub : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1.le
  refine tendsto_iterate_of_le_map (a := x) (fun y hy ↦ ?_) (fun y hy ↦ hle y (hsub hy))
    (hcont.mono hsub) (fun y hy ↦ hfix y ⟨hx.1.trans_le hy.1, hy.2⟩) ⟨le_rfl, hx.2⟩
  exact ⟨hy.1.trans (hle y (hsub hy)), (hf (hsub hy)).2⟩

/-- If `f` maps the closed interval `[a, b]` to itself, moves no point of it up, is continuous
on it, and has `a` as its only fixed point there, then the orbit of every point of `[a, b]`
converges to `a`. This is `Set.MapsTo.tendsto_iterate_of_le_map` in the order dual. -/
theorem tendsto_iterate_of_map_le (hf : MapsTo f (Icc a b) (Icc a b))
    (hle : ∀ y ∈ Icc a b, f y ≤ y) (hcont : ContinuousOn f (Icc a b))
    (hfix : ∀ y ∈ Icc a b, f y = y → y = a) (hx : x ∈ Icc a b) :
    Tendsto (fun n ↦ f^[n] x) atTop (𝓝 a) :=
  -- In `αᵒᵈ` the interval `[toDual b, toDual a]` is `[a, b]` with its two bounds swapped.
  tendsto_iterate_of_le_map (α := αᵒᵈ) (a := OrderDual.toDual b) (b := OrderDual.toDual a)
    (fun _ hy ↦ ⟨(hf ⟨hy.2, hy.1⟩).2, (hf ⟨hy.2, hy.1⟩).1⟩) (fun y hy ↦ hle y ⟨hy.2, hy.1⟩)
    (hcont.mono fun _ hy ↦ ⟨hy.2, hy.1⟩) (fun y hy ↦ hfix y ⟨hy.2, hy.1⟩) ⟨hx.2, hx.1⟩

end Set.MapsTo
