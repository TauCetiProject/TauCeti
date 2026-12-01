/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The order along a curve flattened by a slice chart

Let `s` be a subset of a manifold `M` modelled on a real normed space `E`, flattened near a point
`z` of `s` by a chart `q` of the maximal atlas onto a line `L` of `E`
(`TauCeti.IsSliceChart`): near `z`, `s` is a curve, and its tangent space at `z`, the span of the
tangent cone `TauCeti.mtangentConeAt`, is a line. This file shows that functions with positive
derivative along the same tangent vector of `s` at `z` order the points of `s` near `z` alike
(`TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos`): a point `w` of `s` close to `z`
lies above `z` for one of them exactly when it lies above `z` for the other.

The points of `s` near `z` are read in the chart as `q z + t • u`, where `u` is the image of the
tangent vector under the derivative of `q`, which spans `L`. Along this line each function has
derivative its derivative along the tangent vector at `t = 0`, so it lies above its value at `z`
exactly for `t > 0`.

This is the coherence condition of orientations of one-dimensional spaces by local coordinates
(`TauCeti.IsOrientingCoordinates`): coordinates whose derivatives are positive along the
positive tangent vectors of an oriented curve orient it. It applies to the one-dimensional
intersections of stable and unstable manifolds in Morse theory, whose tangent lines are oriented
pointwise.

## Main results

* `TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos`: two functions with positive
  derivative along a tangent vector of a curve flattened by a slice chart induce the same order
  near the point.
* `TauCeti.IsSliceChart.injOn_comp`: a linear form nonzero on the line, read in the slice chart,
  is injective along the curve.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] {n : ℕ∞ω} {q : OpenPartialHomeomorph M E} {z : M}

/-- A function differentiable at a point `z` of the source of a chart `q` of the maximal atlas,
read in `q`, is differentiable at `q z`, and its derivative there, applied to the image `u` of a
tangent vector `τ` under the derivative of `q`, is its derivative along `τ`. -/
private theorem mvfderiv_apply_eq_fderiv_comp_symm (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) (hz : z ∈ q.source) {g : M → ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g z) {τ : TangentSpace 𝓘(ℝ, E) z} {u : E}
    (hu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z τ = u) :
    DifferentiableAt ℝ (g ∘ q.symm) (q z) ∧
      mvfderiv 𝓘(ℝ, E) g z τ = fderiv ℝ (g ∘ q.symm) (q z) u := by
  have hqd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) q z :=
    (contMDiffAt_of_mem_maximalAtlas hq hz).mdifferentiableAt hn
  have hsd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) q.symm (q z) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hq (q.map_source hz)).mdifferentiableAt hn
  have hGd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g ∘ q.symm) (q z) :=
    hg.comp_of_eq (x := q z) hsd (q.left_inv hz)
  have hloc : g =ᶠ[𝓝 z] (g ∘ q.symm) ∘ q := by
    filter_upwards [q.open_source.mem_nhds hz] with w hw
    simp [q.left_inv hw]
  refine ⟨mdifferentiableAt_iff_differentiableAt.1 hGd, ?_⟩
  rw [hloc.mvfderiv_eq, mvfderiv_comp_apply z hGd hqd, mvfderiv_eq_fderiv_apply, hu]

/-- Along the line `t ↦ q z + t • u` of the chart `q`, with `u` the image of a tangent vector `τ`
under the derivative of `q`, a function with positive derivative along `τ` lies above its value at
`z` exactly for `t > 0`, near `t = 0`. -/
private theorem eventually_lt_comp_symm_iff (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) (hz : z ∈ q.source) {g : M → ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g z) {τ : TangentSpace 𝓘(ℝ, E) z} {u : E}
    (hu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z τ = u) (hgτ : 0 < mvfderiv 𝓘(ℝ, E) g z τ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (g z < g (q.symm (q z + t • u)) ↔ 0 < t) := by
  obtain ⟨hGd, hgu⟩ := mvfderiv_apply_eq_fderiv_comp_symm hn hq hz hg hu
  set h : ℝ → ℝ := fun t ↦ g (q.symm (q z + t • u))
  have hline : HasDerivAt (fun t : ℝ ↦ q z + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (q z)
  have hh : HasDerivAt h (fderiv ℝ (g ∘ q.symm) (q z) u) 0 :=
    hGd.hasFDerivAt.comp_hasDerivAt_of_eq (x := 0) hline (by simp)
  have hh0 : h 0 = g z := by simp [h, q.left_inv hz]
  have hd : deriv (fun t ↦ h t - h 0) 0 > 0 := by
    rw [(hh.sub_const (h 0)).deriv, ← hgu]
    exact hgτ
  filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos hd (sub_self _)] with t ht
  rw [sub_zero] at ht
  rw [← hh0, ← sub_pos, ← sign_eq_one_iff, ← sign_eq_one_iff (a := t), ht]

/-- **Functions with positive derivative along a tangent vector order a curve alike.** Let a chart
`q` of the maximal atlas flatten `s` onto a line `L` near a point `z` of `s`, and let `g` and `g'`
be real functions differentiable at `z` whose derivatives are positive on a tangent vector `τ` of
`s` at `z`. Then, near `z`, a point `w` of `s` lies above `z` for `g` exactly when it lies above `z`
for `g'`. -/
theorem IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos [IsManifold 𝓘(ℝ, E) n M] (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {L : Submodule ℝ E} {s : Set M}
    (hs : IsSliceChart q (L : Set E) s) (hL : Module.finrank ℝ L = 1) (hz : z ∈ q.source)
    (hzs : z ∈ s) {g g' : M → ℝ} (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g z)
    (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z) {τ : TangentSpace 𝓘(ℝ, E) z}
    (hτ : τ ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) s z))
    (hgτ : 0 < mvfderiv 𝓘(ℝ, E) g z τ) (hg'τ : 0 < mvfderiv 𝓘(ℝ, E) g' z τ) :
    ∀ᶠ w in 𝓝[s] z, (g z < g w ↔ g' z < g' w) := by
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_eq_succ hL
  obtain ⟨u, hu⟩ : ∃ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z τ = u := ⟨_, rfl⟩
  -- The image `u` of `τ` in the chart is a nonzero vector of the line `L`.
  have huL : u ∈ L := by
    rw [hs.span_mtangentConeAt_eq_comap hn hq (Submodule.isClosed_of_finiteDimensional L) hz
      hzs] at hτ
    rw [← hu]
    exact hτ
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [(mvfderiv_apply_eq_fderiv_comp_symm hn hq hz hg hu).2, map_zero] at hgτ
    exact hgτ.false
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu0
  -- Near `z`, the points of `s` are read in the chart as `q z + t • u` with `t = ℓ (q w - q z)`.
  have hpar : ∀ w ∈ q.source, w ∈ s → q.symm (q z + ℓ (q w - q z) • u) = w := by
    intro w hw hws
    have hd : q w - q z ∈ L :=
      L.sub_mem ((isSliceChart_iff.1 hs w hw).1 hws) ((isSliceChart_iff.1 hs z hz).1 hzs)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨u, huL⟩ : L)
      (by simpa using hu0)).1 hL ⟨_, hd⟩
    have hc' : c • u = q w - q z := congrArg Subtype.val hc
    have hcℓ : ℓ (q w - q z) = c := by rw [← hc', map_smul, hℓ, smul_eq_mul, mul_one]
    rw [hcℓ, hc', add_sub_cancel, q.left_inv hw]
  have ht : Tendsto (fun w ↦ ℓ (q w - q z)) (𝓝 z) (𝓝 0) := by
    have hc : ContinuousAt (fun w ↦ ℓ (q w - q z)) z :=
      ℓ.continuous.continuousAt.comp ((q.continuousAt hz).sub continuousAt_const)
    simpa using hc.tendsto
  filter_upwards [nhdsWithin_le_nhds (ht.eventually ((eventually_lt_comp_symm_iff hn hq hz hg hu
    hgτ).and (eventually_lt_comp_symm_iff hn hq hz hg' hu hg'τ))),
    nhdsWithin_le_nhds (q.open_source.mem_nhds hz), self_mem_nhdsWithin] with w ⟨h₁, h₂⟩ hw hws
  rw [hpar w hw hws] at h₁ h₂
  rw [h₁, h₂]

omit [ChartedSpace E M] in
/-- **A linear form nonzero on the line is injective along the curve.** If a chart `q` flattens `s`
onto a line `L`, a linear form `ℓ` that does not vanish on `L` is injective on the points of `s` in
the source of `q`, read in `q`. -/
theorem IsSliceChart.injOn_comp {L : Submodule ℝ E} {s : Set M}
    (hs : IsSliceChart q (L : Set E) s) (hL : Module.finrank ℝ L = 1) {ℓ : E →L[ℝ] ℝ} {u : E}
    (huL : u ∈ L) (hℓu : ℓ u ≠ 0) : InjOn (ℓ ∘ q) (q.source ∩ s) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hℓu (map_zero ℓ)
  rintro w ⟨hw, hws⟩ w' ⟨hw', hws'⟩ hww'
  have hd : q w - q w' ∈ L :=
    L.sub_mem ((isSliceChart_iff.1 hs w hw).1 hws) ((isSliceChart_iff.1 hs w' hw').1 hws')
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨u, huL⟩ : L)
    (by simpa using hu0)).1 hL ⟨_, hd⟩
  have hc' : c • u = q w - q w' := congrArg Subtype.val hc
  have hc0 : c = 0 := by
    have h := congrArg ℓ hc'
    rw [comp_apply, comp_apply] at hww'
    rw [map_smul, map_sub, sub_eq_zero.2 hww', smul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_right hℓu
  rw [hc0, zero_smul, eq_comm, sub_eq_zero] at hc'
  exact q.injOn hw hw' hc'

end TauCeti
