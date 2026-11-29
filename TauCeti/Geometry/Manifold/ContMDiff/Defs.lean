/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The set of points where a map is `C^n`

For `n ≠ ∞`, a map between manifolds is `C^n` at a point if and only if it is `C^n` on a
neighbourhood of that point (`contMDiffAt_iff_contMDiffAt_nhds`), so the set of points where it
is `C^n` is open. This file records that openness and that `C¹` regularity at a point implies
differentiability throughout a neighbourhood.

It also records that the regularity indices `∞` and `ω` are nonzero, as `NeZero` instances, so
that statements about `C^n` manifolds assuming `[NeZero n]` (that is, `n ≠ 0`) apply to smooth
and analytic manifolds.

## Main results

* `TauCeti.isOpen_setOfPred_contMDiffAt`: for `n ≠ ∞`, the set of points where a map is `C^n` is
  open.
* `ContMDiffAt.eventually_mdifferentiableAt`: `C^n` regularity at a point, with `n ≠ 0`,
  implies differentiability throughout a neighbourhood.
* `ContMDiffWithinAt.congr_of_eventuallyEq_insert`: congruence of `C^n` regularity within `s` at
  `x` under eventual equality along `𝓝[insert x s] x`.
* The instances `NeZero (∞ : ℕ∞ω)` and `NeZero (ω : ℕ∞ω)`.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-- The smoothness index `∞` is nonzero, so smooth manifolds are differentiable. -/
instance : NeZero (∞ : ℕ∞ω) :=
  ⟨WithTop.coe_ne_zero.2 ENat.top_ne_zero⟩

/-- The analyticity index `ω` is nonzero, so analytic manifolds are differentiable. -/
instance : NeZero (ω : ℕ∞ω) :=
  ⟨WithTop.top_ne_zero⟩

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω} {f f₁ : M → M'}

/-- For `n ≠ ∞`, the set of points where a map is `C^n` is open.  This fails for `n = ∞`, where
the neighbourhood on which `f` is `C^k` may shrink with `k`. -/
theorem isOpen_setOfPred_contMDiffAt [IsManifold I n M] [IsManifold I' n M'] (hn : n ≠ ∞) :
    IsOpen {x | ContMDiffAt I I' n f x} :=
  isOpen_iff_mem_nhds.2 fun _ hx ↦ (contMDiffAt_iff_contMDiffAt_nhds hn).1 hx

/-- A map between `C¹` manifolds that is `C^n` at a point, with `n ≠ 0`, is differentiable
throughout a neighbourhood of that point. -/
theorem _root_.ContMDiffAt.eventually_mdifferentiableAt [IsManifold I 1 M] [IsManifold I' 1 M']
    {x : M} (hf : ContMDiffAt I I' n f x) (hn : n ≠ 0) :
    ∀ᶠ y in 𝓝 x, MDifferentiableAt I I' f y :=
  ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
    (hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn))).mono fun _ hy ↦
      hy.mdifferentiableAt one_ne_zero

/-- If `f` is `C^n` within `s` at `x` and `f₁` agrees with `f` eventually along `𝓝[insert x s] x`,
then `f₁` is `C^n` within `s` at `x`. -/
theorem _root_.ContMDiffWithinAt.congr_of_eventuallyEq_insert {s : Set M} {x : M}
    (h : ContMDiffWithinAt I I' n f s x) (h₁ : f₁ =ᶠ[𝓝[insert x s] x] f) :
    ContMDiffWithinAt I I' n f₁ s x :=
  h.congr_of_eventuallyEq (h₁.filter_mono (nhdsWithin_mono _ (Set.subset_insert x s)))
    (h₁.self_of_nhdsWithin (Set.mem_insert x s))

/-- A map differentiable at a point to finite or analytic order has a relative chart ball
on which its representative is differentiable to that order and both charts are valid. -/
theorem _root_.ContMDiffAt.exists_contDiffOn_chartBall {x : M}
    (hf : ContMDiffAt I I' n f x) (hn : n ≠ ∞) :
    ∃ R > 0,
      let s := range I ∩ Metric.ball (extChartAt I x x) R
      s ⊆ (extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt I' (f x)).source) ∧
      ContDiffOn 𝕜 n (writtenInExtChartAt I I' x f) s := by
  let z := extChartAt I x x
  have hz : z ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  obtain ⟨hc, hd⟩ := contMDiffAt_iff.1 hf
  obtain ⟨t, ht, htd⟩ := (contDiffWithinAt_iff_contDiffOn_nhds hn).1 hd
  rw [insert_eq_of_mem hz] at ht
  have hpre : (extChartAt I x).symm ⁻¹' (f ⁻¹' (extChartAt I' (f x)).source) ∈ 𝓝[range I] z := by
    rw [← Set.preimage_comp, ← Filter.mem_map, ← Filter.map_map,
      map_extChartAt_symm_nhdsWithin_range]
    exact hc (extChartAt_source_mem_nhds (f x))
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (inter_mem (extChartAt_target_mem_nhdsWithin x) (inter_mem hpre ht))
  exact ⟨R, hR, (fun _ hy ↦
    let h := hsub ⟨hy.2, hy.1⟩
    ⟨h.1, h.2.1⟩), htd.mono fun _ hy ↦ (hsub ⟨hy.2, hy.1⟩).2.2⟩

end TauCeti

end
