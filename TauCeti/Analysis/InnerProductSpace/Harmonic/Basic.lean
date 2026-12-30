/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-!
# Sums, differences and locally constant harmonic functions

Mathlib's `InnerProductSpace.HarmonicAt.add` and `InnerProductSpace.HarmonicOnNhd.add` show that
harmonic functions are closed under addition. This file extends this to finite sums, and shows
that two `C²` functions with the same Laplacian near a point differ by a harmonic function there.

A function equal to `0` on an open set `V` and to a constant on a disjoint open set `W` is
locally constant on `V ∪ W`, hence harmonic there.

## Main declarations

* `InnerProductSpace.HarmonicAt.sum`, `InnerProductSpace.HarmonicOnNhd.sum`: a finite sum of
  harmonic functions is harmonic.
* `ContDiffAt.harmonicAt_sub_of_laplacian_eventuallyEq`: two `C²` functions whose Laplacians agree
  near `x` differ by a function harmonic at `x`.
* `InnerProductSpace.harmonicOnNhd_indicator_const`: the indicator of an open set, with a constant
  value, is harmonic on its union with a disjoint open set.
* `ContDiffOn.harmonicOnNhd_of_laplacian_eq_zero`: a `C²` function on an open set with
  vanishing Laplacian there is harmonic on that set.
-/

public section

namespace InnerProductSpace

open Laplacian Filter Topology

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ι → E → F} {u : Finset ι} {x : E}
  {s : Set E}

/-- A finite sum of functions harmonic at `x` is harmonic at `x`. -/
theorem HarmonicAt.sum (h : ∀ i ∈ u, HarmonicAt (f i) x) :
    HarmonicAt (fun y => ∑ i ∈ u, f i y) x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (HarmonicAt · x) (fun _ _ => .add) (harmonicAt_const 0) h

/-- A finite sum of functions harmonic on a neighborhood of `s` is harmonic there. -/
theorem HarmonicOnNhd.sum (h : ∀ i ∈ u, HarmonicOnNhd (f i) s) :
    HarmonicOnNhd (fun y => ∑ i ∈ u, f i y) s :=
  fun x hx => HarmonicAt.sum fun i hi => h i hi x hx

/-- Two functions of class `C²` at `x` whose Laplacians agree near `x` differ by a function
harmonic at `x`. -/
theorem _root_.ContDiffAt.harmonicAt_sub_of_laplacian_eventuallyEq {g h : E → F}
    (hg : ContDiffAt ℝ 2 g x) (hh : ContDiffAt ℝ 2 h x) (hgh : Δ g =ᶠ[𝓝 x] Δ h) :
    HarmonicAt (g - h) x := by
  refine ⟨hg.sub hh, ?_⟩
  filter_upwards [hg.laplacian_sub_nhds hh, hgh] with y hy hy'
  rw [hy, Pi.sub_apply, hy', sub_self, Pi.zero_apply]

/-- If `V` and `W` are disjoint open sets, the function equal to `c` on `W` and to `0` elsewhere
is harmonic on `V ∪ W`, being constant near each of its points. -/
theorem harmonicOnNhd_indicator_const {V W : Set E} (hV : IsOpen V) (hW : IsOpen W)
    (hVW : Disjoint V W) (c : F) : HarmonicOnNhd (W.indicator fun _ ↦ c) (V ∪ W) := by
  rintro x (hx | hx)
  · refine (harmonicAt_congr_nhds (f₂ := fun _ ↦ (0 : F)) ?_).2 (harmonicAt_const _)
    filter_upwards [hV.mem_nhds hx] with y hy
    exact Set.indicator_of_notMem (hVW.notMem_of_mem_left hy) _
  · refine (harmonicAt_congr_nhds (f₂ := fun _ ↦ c) ?_).2 (harmonicAt_const _)
    filter_upwards [hW.mem_nhds hx] with y hy
    exact Set.indicator_of_mem hy _

/-- A function of class `C²` on an open set with vanishing Laplacian there is harmonic on that
set. -/
theorem _root_.ContDiffOn.harmonicOnNhd_of_laplacian_eq_zero {g : E → F}
    (hg : ContDiffOn ℝ 2 g s) (hs : IsOpen s)
    (hΔ : ∀ x ∈ s, Δ g x = 0) : HarmonicOnNhd g s := by
  intro x hx
  refine ⟨hg.contDiffAt (hs.mem_nhds hx), ?_⟩
  filter_upwards [hs.mem_nhds hx] with y hy
  exact hΔ y hy

end InnerProductSpace
