/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.OrientingCoordinates
public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Geometry.Manifold.IsManifold.Prod
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The order along a curve flattened by a slice chart

Let `s` be a subset of a manifold `M` modelled on a real normed space `E`, flattened near a point
`z` of `s` by a chart `q` of the maximal atlas onto a line `L` of `E`
(`TauCeti.IsSliceChart`): near `z`, `s` is a curve, and its tangent space at `z`, the span of the
tangent cone `TauCeti.mtangentConeAt`, is a line. This file shows that functions with positive
derivative along the same tangent vector of `s` at `z` order the points of `s` near `z` alike
(`TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos`): a point `w` of `s` close to `z`
lies above `z` for one of them exactly when it lies above `z` for the other. With signs, `ε κ`
orders the curve as `g'` does whenever `κ` orders it as a function `G` with `ε G` increasing along
the same tangent vector (`TauCeti.IsSliceChart.eventually_mul_lt_iff_and_of_mvfderiv_pos`).

The points of `s` near `z` are read in the chart as `q z + t • u`, where `u` is the image of the
tangent vector under the derivative of `q`, which spans `L`. Along this line each function has
derivative its derivative along the tangent vector at `t = 0`, so it lies above its value at `z`
exactly for `t > 0`.

This is the coherence condition of orientations of one-dimensional spaces by local coordinates
(`TauCeti.IsOrientingCoordinates`): coordinates whose derivatives are positive along the
positive tangent vectors of an oriented curve orient it
(`TauCeti.isOrientingCoordinates_of_mvfderiv_pos`), and so do they orient a part `s` of a curve `t`,
such as the part `0 ≤ λ ≤ 1` of a curve transverse to the levels of `λ`, when the charts flatten `t`
(`TauCeti.isOrientingCoordinates_of_mvfderiv_pos_of_subset`). Such coordinates exist at each point:
a linear form taking the value `1` on the image `u` of a nonzero tangent vector, read in the slice
chart, is injective along the curve and increases along the tangent vector
(`TauCeti.IsSliceChart.exists_injOn_comp_mvfderiv_pos`). This applies to the one-dimensional
intersections of stable and unstable manifolds in Morse theory, whose tangent lines are oriented
pointwise.

A real function `g`, `C¹` at `z`, whose derivative along a tangent vector of `s` at `z` is nonzero,
parametrizes `s` near `z` by its values: near `z`, the points of `s` are the images of an open set
`T` of values containing `g z` under a continuous map `c` with `g ∘ c = id` on `T`
(`TauCeti.IsSliceChart.exists_inter_eq_image_of_mvfderiv_ne_zero`). Along the line
`t ↦ q z + t • u` the function has nonzero strict derivative at `t = 0`, so the inverse function
theorem in dimension one inverts it near `0`.

## Main results

* `TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos`: two functions with positive
  derivative along a tangent vector of a curve flattened by a slice chart induce the same order
  near the point.
* `TauCeti.IsSliceChart.eventually_mul_lt_iff_and_of_mvfderiv_pos`: the signed version, for a
  function `κ` ordering the curve as `G` does, with `ε G` increasing along the tangent vector.
* `TauCeti.IsSliceChart.exists_injOn_comp_mvfderiv_pos`: a linear form read in a slice chart is a
  coordinate of the curve with positive derivative along a given nonzero tangent vector.
* `TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos_prod`,
  `TauCeti.IsSliceChart.eventually_mul_lt_iff_and_of_mvfderiv_pos_prod`,
  `TauCeti.IsSliceChart.exists_injOn_comp_mvfderiv_pos_prod`: the same three results for curves in
  a product `M' × M`, with its product model `𝓘(ℝ, E').prod 𝓘(ℝ, E)`.
* `TauCeti.IsSliceChart.exists_inter_eq_image_of_mvfderiv_ne_zero`: a function with nonzero
  derivative along the curve parametrizes it near the point by its values.
* `TauCeti.isOrientingCoordinates_of_mvfderiv_pos`: functions with positive derivatives along a
  common tangent vector at each point of a curve orient it.
* `TauCeti.isOrientingCoordinates_of_mvfderiv_pos_of_subset`: the same for a part of a curve.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] {n : ℕ∞ω} {q : OpenPartialHomeomorph M E} {z : M}

/-- Along the line `t ↦ q z + t • u` of the chart `q`, with `u` the image of a tangent vector `τ`
under the derivative of `q`, a function with positive derivative along `τ` lies above its value at
`z` exactly for `t > 0`, near `t = 0`. -/
private theorem eventually_lt_comp_symm_iff (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) (hz : z ∈ q.source) {g : M → ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g z) {τ : TangentSpace 𝓘(ℝ, E) z} {u : E}
    (hu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z τ = u) (hgτ : 0 < mvfderiv 𝓘(ℝ, E) g z τ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (g z < g (q.symm (q z + t • u)) ↔ 0 < t) := by
  have hq₁ := IsManifold.maximalAtlas_subset_of_le (ENat.one_le_iff_ne_zero_withTop.2 hn) hq
  have hGd : DifferentiableAt ℝ (g ∘ q.symm) (q z) :=
    mdifferentiableAt_iff_differentiableAt.1 <| hg.comp_of_eq (x := q z)
      (mdifferentiableAt_symm_of_mem_maximalAtlas hq₁ (q.map_source hz)) (q.left_inv hz)
  have hgu := mvfderiv_apply_eq_fderiv_comp_symm hq₁ hz g τ
  rw [hu] at hgu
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
  have huL : u ∈ L :=
    hu ▸ hs.mfderiv_mem_of_mem_span hn hq (Submodule.isClosed_of_finiteDimensional L) hz hzs hτ
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mvfderiv_apply_eq_fderiv_comp_symm
      (IsManifold.maximalAtlas_subset_of_le (ENat.one_le_iff_ne_zero_withTop.2 hn) hq)
      hz g τ, hu, map_zero] at hgτ
    exact hgτ.false
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu0
  -- Near `z`, the points of `s` are read in the chart as `q z + t • u` with `t = ℓ (q w - q z)`.
  have hpar : ∀ w ∈ q.source, w ∈ s → q.symm (q z + ℓ (q w - q z) • u) = w := by
    intro w hw hws
    obtain ⟨c, hc⟩ := hs.exists_sub_eq_smul hL huL hu0 ⟨hw, hws⟩ ⟨hz, hzs⟩
    rw [hc, map_smul, hℓ, smul_eq_mul, mul_one, ← hc, add_sub_cancel, q.left_inv hw]
  have ht : Tendsto (fun w ↦ ℓ (q w - q z)) (𝓝 z) (𝓝 0) := by
    have hc : ContinuousAt (fun w ↦ ℓ (q w - q z)) z :=
      ℓ.continuous.continuousAt.comp ((q.continuousAt hz).sub continuousAt_const)
    simpa using hc.tendsto
  filter_upwards [nhdsWithin_le_nhds (ht.eventually ((eventually_lt_comp_symm_iff hn hq hz hg hu
    hgτ).and (eventually_lt_comp_symm_iff hn hq hz hg' hu hg'τ))),
    nhdsWithin_le_nhds (q.open_source.mem_nhds hz), self_mem_nhdsWithin] with w ⟨h₁, h₂⟩ hw hws
  rw [hpar w hw hws] at h₁ h₂
  rw [h₁, h₂]

/-- **Signed orders along a curve.** Let a chart `q` of the maximal atlas flatten `s` onto a line
`L` near a point `z` of `s`, and `τ` a tangent vector of `s` at `z` along which a function `g'`
increases and `ε G` increases, `ε = ± 1`. If near `z` the function `κ` orders `s` as `G` does, then
near `z`, `ε κ` orders `s` as `g'` does, on both sides of `z`. -/
theorem IsSliceChart.eventually_mul_lt_iff_and_of_mvfderiv_pos [IsManifold 𝓘(ℝ, E) n M]
    (hn : n ≠ 0) (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {L : Submodule ℝ E} {s : Set M}
    (hs : IsSliceChart q (L : Set E) s) (hL : Module.finrank ℝ L = 1) (hz : z ∈ q.source)
    (hzs : z ∈ s) {G g' κ : M → ℝ} (hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) G z)
    (hg' : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g' z) {τ : TangentSpace 𝓘(ℝ, E) z}
    (hτ : τ ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) s z)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hGτ : 0 < (ε : ℝ) * mvfderiv 𝓘(ℝ, E) G z τ) (hg'τ : 0 < mvfderiv 𝓘(ℝ, E) g' z τ)
    (hκ : ∀ᶠ w in 𝓝[s] z, (κ z < κ w ↔ G z < G w) ∧ (κ w < κ z ↔ G w < G z)) :
    ∀ᶠ w in 𝓝[s] z,
      ((ε : ℝ) * κ z < ε * κ w ↔ g' z < g' w) ∧ ((ε : ℝ) * κ w < ε * κ z ↔ g' w < g' z) := by
  -- Derivatives of negated functions along negated vectors.
  have hneg (k : M → ℝ) (u : TangentSpace 𝓘(ℝ, E) z) :
      mvfderiv 𝓘(ℝ, E) (-k) z u = -mvfderiv 𝓘(ℝ, E) k z u := by
    rw [mvfderiv_neg, neg_apply]
  -- The opposite tangent vector, stated in the tangent space so that its negation is the one of
  -- the tangent space rather than of `E`.
  set τ' : TangentSpace 𝓘(ℝ, E) z := -τ
  have hτ' : τ' ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) s z) := neg_mem hτ
  have hnegτ (k : M → ℝ) : mvfderiv 𝓘(ℝ, E) k z τ' = -mvfderiv 𝓘(ℝ, E) k z τ := map_neg _ _
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul] at hGτ ⊢
    have E₁ := hs.eventually_lt_iff_lt_of_mvfderiv_pos hn hq hL hz hzs hG hg' hτ hGτ hg'τ
    have E₂ := hs.eventually_lt_iff_lt_of_mvfderiv_pos hn hq hL hz hzs hG.neg hg'.neg
      hτ' (by rw [hneg, hnegτ, neg_neg]; exact hGτ)
      (by rw [hneg, hnegτ, neg_neg]; exact hg'τ)
    filter_upwards [E₁, E₂, hκ] with w h₁ h₂ h₃
    refine ⟨h₃.1.trans h₁, h₃.2.trans ?_⟩
    simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₂
  · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_one_mul, neg_lt_neg_iff] at hGτ ⊢
    have E₁ := hs.eventually_lt_iff_lt_of_mvfderiv_pos hn hq hL hz hzs hG.neg hg' hτ
      (by rw [hneg]; exact hGτ) hg'τ
    have E₂ := hs.eventually_lt_iff_lt_of_mvfderiv_pos hn hq hL hz hzs hG hg'.neg hτ'
      (by rw [hnegτ]; exact hGτ) (by rw [hneg, hnegτ, neg_neg]; exact hg'τ)
    filter_upwards [E₁, E₂, hκ] with w h₁ h₂ h₃
    refine ⟨h₃.2.trans ?_, h₃.1.trans ?_⟩
    · simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₁
    · simpa only [Pi.neg_apply, neg_lt_neg_iff] using h₂

/-- **A linear form read in a slice chart is a coordinate of the curve.** Let a chart `q` of the
maximal atlas flatten `s` onto a line `L` near a point `z` of `s`, and let `τ` be a nonzero tangent
vector of `s` at `z`. Then some continuous linear form `ℓ` makes `ℓ ∘ q` injective along `s` on the
source of `q`, with positive derivative along `τ`. -/
theorem IsSliceChart.exists_injOn_comp_mvfderiv_pos [IsManifold 𝓘(ℝ, E) n M] (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {L : Submodule ℝ E} {s : Set M}
    (hs : IsSliceChart q (L : Set E) s) (hL : Module.finrank ℝ L = 1) (hz : z ∈ q.source)
    (hzs : z ∈ s) {τ : TangentSpace 𝓘(ℝ, E) z}
    (hτ : τ ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) s z)) (hτ0 : τ ≠ 0) :
    ∃ ℓ : E →L[ℝ] ℝ, InjOn (ℓ ∘ q) (q.source ∩ s) ∧ 0 < mvfderiv 𝓘(ℝ, E) (ℓ ∘ q) z τ := by
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_eq_succ hL
  have hq₁ := IsManifold.maximalAtlas_subset_of_le (ENat.one_le_iff_ne_zero_withTop.2 hn) hq
  -- Read in the chart, `τ` is a nonzero vector `u` of the line `L`.
  obtain ⟨u, hu⟩ : ∃ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z τ = u := ⟨_, rfl⟩
  have huL : u ∈ L :=
    hu ▸ hs.mfderiv_mem_of_mem_span hn hq (Submodule.isClosed_of_finiteDimensional L) hz hzs hτ
  have hu0 : u ≠ 0 := hu ▸ (map_ne_zero_iff _ (isInvertible_mfderiv_chart hq₁ hz).injective).2 hτ0
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu0
  refine ⟨ℓ, ContinuousLinearMap.coe_coe ℓ ▸ hs.injOn_comp (ℓ := (ℓ : E →ₗ[ℝ] ℝ)) hL huL
    (by rw [ContinuousLinearMap.coe_coe, hℓ]; exact one_ne_zero), ?_⟩
  rw [ℓ.mvfderiv_comp_apply ((contMDiffAt_of_mem_maximalAtlas hq hz).mdifferentiableAt hn) τ,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, hu, hℓ]
  exact one_pos

/-- Along the line `t ↦ q z + t • u` of the chart `q`, with `u` the image of a tangent vector `τ`
under the derivative of `q`, a function `C¹` at `z` has strict derivative at `t = 0` its derivative
along `τ`. -/
private theorem hasStrictDerivAt_comp_symm (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) (hz : z ∈ q.source) {g : M → ℝ}
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g z) {τ : TangentSpace 𝓘(ℝ, E) z} {u : E}
    (hu : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z τ = u) :
    HasStrictDerivAt (fun t : ℝ ↦ g (q.symm (q z + t • u))) (mvfderiv 𝓘(ℝ, E) g z τ) 0 := by
  have hq₁ := IsManifold.maximalAtlas_subset_of_le (ENat.one_le_iff_ne_zero_withTop.2 hn) hq
  have hG : ContDiffAt ℝ 1 (g ∘ q.symm) (q z) :=
    contMDiffAt_iff_contDiffAt.1 <| hg.comp_of_eq (x := q z)
      (contMDiffAt_symm_of_mem_maximalAtlas hq₁ (q.map_source hz)) (q.left_inv hz)
  have hG' : HasStrictFDerivAt (g ∘ q.symm) (fderiv ℝ (g ∘ q.symm) (q z)) (q z + (0 : ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact hG.hasStrictFDerivAt_fderiv one_ne_zero
  have hline : HasStrictDerivAt (fun t : ℝ ↦ q z + t • u) u 0 := by
    simpa using ((hasStrictDerivAt_id (0 : ℝ)).smul_const u).const_add (q z)
  rw [mvfderiv_apply_eq_fderiv_comp_symm hq₁ hz g τ, hu]
  exact hG'.comp_hasStrictDerivAt (0 : ℝ) hline

/-- **A function with nonzero derivative along a curve parametrizes it.** Let a chart `q` of the
maximal atlas flatten `s` onto a line `L` near a point `z` of `s`, and let `g` be a real function,
`C¹` at `z`, whose derivative along a tangent vector `τ` of `s` at `z` is nonzero. Then near `z` the
points of `s` are parametrized by their values under `g`: there are an open neighbourhood `U` of
`z`, an open set `T` of reals containing `g z` and a map `c`, continuous on `T` with `g (c t) = t`
for `t ∈ T`, such that `s ∩ U` is the image of `T` under `c`. -/
theorem IsSliceChart.exists_inter_eq_image_of_mvfderiv_ne_zero [IsManifold 𝓘(ℝ, E) n M]
    (hn : n ≠ 0) (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {L : Submodule ℝ E} {s : Set M}
    (hs : IsSliceChart q (L : Set E) s) (hL : Module.finrank ℝ L = 1) (hz : z ∈ q.source)
    (hzs : z ∈ s) {g : M → ℝ} (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 g z)
    {τ : TangentSpace 𝓘(ℝ, E) z} (hτ : τ ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) s z))
    (hgτ : mvfderiv 𝓘(ℝ, E) g z τ ≠ 0) :
    ∃ (U : Set M) (T : Set ℝ) (c : ℝ → M), IsOpen U ∧ z ∈ U ∧ IsOpen T ∧ g z ∈ T ∧
      ContinuousOn c T ∧ (∀ t ∈ T, g (c t) = t) ∧ s ∩ U = c '' T := by
  have : FiniteDimensional ℝ L := Module.finite_of_finrank_eq_succ hL
  -- Read in the chart, `τ` is a vector `u` of the line `L`, nonzero since `g` varies along it.
  obtain ⟨u, hu⟩ : ∃ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z τ = u := ⟨_, rfl⟩
  have huL : u ∈ L :=
    hu ▸ hs.mfderiv_mem_of_mem_span hn hq (Submodule.isClosed_of_finiteDimensional L) hz hzs hτ
  have hh := hasStrictDerivAt_comp_symm hn hq hz hg hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hgτ (hh.hasDerivAt.unique (by simpa using hasDerivAt_const (0 : ℝ) (g (q.symm (q z)))))
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hu0
  -- The inverse function theorem in dimension one, on the part of the line inside the chart.
  have hO : IsOpen {t : ℝ | q z + t • u ∈ q.target} :=
    q.open_target.preimage (continuous_const.add (continuous_id.smul continuous_const))
  set φ := ((hh.hasStrictFDerivAt_equiv hgτ).toOpenPartialHomeomorph _).restrOpen _ hO
  have h0 : (0 : ℝ) ∈ φ.source :=
    ⟨(hh.hasStrictFDerivAt_equiv hgτ).mem_toOpenPartialHomeomorph_source, by simp [q.map_source hz]⟩
  set c : ℝ → M := fun t ↦ q.symm (q z + φ.symm t • u)
  have hc : ∀ t ∈ φ.target, c t ∈ q.source ∧ q (c t) = q z + φ.symm t • u := fun t ht ↦
    ⟨q.map_target (φ.map_target ht).2, q.right_inv (φ.map_target ht).2⟩
  refine ⟨q.source ∩ q ⁻¹' ((fun y ↦ ℓ (y - q z)) ⁻¹' φ.source), φ.target, c,
    q.isOpen_inter_preimage (φ.open_source.preimage (ℓ.continuous.comp
      (continuous_id.sub continuous_const))), ⟨hz, by simpa using h0⟩, φ.open_target,
    by simpa [φ, q.left_inv hz] using φ.map_source h0, ?_, fun t ht ↦ φ.right_inv ht, ?_⟩
  · exact q.continuousOn_symm.comp (continuousOn_const.add
      (φ.continuousOn_symm.smul continuousOn_const)) fun t ht ↦ (φ.map_target ht).2
  -- Near `z` the points of `s` are `q.symm (q z + σ • u)`, with `σ = ℓ (q w - q z)`.
  ext w
  refine ⟨fun ⟨hws, hw, hwℓ⟩ ↦ ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := hs.exists_sub_eq_smul hL huL hu0 ⟨hw, hws⟩ ⟨hz, hzs⟩
    have hσs : ℓ (q w - q z) ∈ φ.source := hwℓ
    rw [hσ, map_smul, hℓ, smul_eq_mul, mul_one] at hσs
    refine ⟨φ σ, φ.map_source hσs, ?_⟩
    simp only [c, φ.left_inv hσs, ← hσ, add_sub_cancel, q.left_inv hw]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨hcq, hqc⟩ := hc t ht
    refine ⟨(isSliceChart_iff.1 hs _ hcq).2 ?_, hcq, ?_⟩
    · rw [hqc]
      exact L.add_mem ((isSliceChart_iff.1 hs z hz).1 hzs) (L.smul_mem _ huL)
    · simpa [hqc, hℓ] using φ.map_target ht

/-- **Functions increasing along a common tangent vector orient a part of a curve.** Let `s` be a
subset of a set `t` which is flattened onto a line near each point of `s` by a chart of the maximal
atlas, as the part `0 ≤ λ ≤ 1` of a curve transverse to the levels of `λ`. For each `x ∈ s` let
`g x` be a function differentiable on an open neighbourhood `V x` of `x` and injective along `s`
there. If at each point `z` of `s` some tangent vector `τ` of `t` at `z` has positive derivative
under every `g x` defined at `z`, then the functions `g x` orient `s` by local coordinates
(`TauCeti.IsOrientingCoordinates`). -/
theorem isOrientingCoordinates_of_mvfderiv_pos_of_subset [IsManifold 𝓘(ℝ, E) n M] (hn : n ≠ 0)
    {s t : Set M} (hst : s ⊆ t)
    (ht : ∀ z ∈ s, ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, z ∈ q.source ∧
      ∃ L : Submodule ℝ E, IsSliceChart q (L : Set E) t ∧ Module.finrank ℝ L = 1)
    {V : s → Set M} {g : s → M → ℝ} (hV : ∀ x, IsOpen (V x)) (hxV : ∀ x : s, (x : M) ∈ V x)
    (hg : ∀ x, ∀ z ∈ V x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g x) z)
    (hinj : ∀ x, InjOn (g x) (V x ∩ s))
    (hτ : ∀ z ∈ s, ∃ τ ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) t z),
      ∀ x, z ∈ V x → 0 < mvfderiv 𝓘(ℝ, E) (g x) z τ) :
    IsOrientingCoordinates (fun x ↦ Subtype.val ⁻¹' V x) (fun x z ↦ g x z) := by
  refine ⟨fun x ↦ (hV x).preimage continuous_subtypeVal, hxV, fun x ↦ ?_, fun x ↦ ?_,
    fun x y z hz ↦ ?_⟩
  · exact continuousOn_of_forall_continuousAt fun z hz ↦
      (hg x z hz).continuousAt.comp continuous_subtypeVal.continuousAt
  · exact fun z hz z' hz' hzz' ↦ Subtype.ext (hinj x ⟨hz, z.property⟩ ⟨hz', z'.property⟩ hzz')
  · obtain ⟨q, hq, hzq, L, htL, hL⟩ := ht z z.property
    obtain ⟨τ, hτt, hpos⟩ := hτ z z.property
    -- The two coordinates order `t` alike near `z`, hence also its part `s`.
    exact (eventually_nhds_subtype_iff s z (fun w ↦ g x z < g x w ↔ g y z < g y w)).2
      (nhdsWithin_mono _ hst (htL.eventually_lt_iff_lt_of_mvfderiv_pos hn hq hL hzq
        (hst z.property) (hg x z hz.1) (hg y z hz.2) hτt (hpos x hz.1) (hpos y hz.2)))

/-- **Functions increasing along a common tangent vector orient a curve.** Let `s` be flattened
onto a line near each of its points by a chart of the maximal atlas, and for each `x ∈ s` let
`g x` be a function differentiable on an open neighbourhood `V x` of `x` and injective along `s`
there. If at each point `z` of `s` some tangent vector `τ` of `s` at `z` has positive derivative
under every `g x` defined at `z`, then the functions `g x` orient `s` by local coordinates
(`TauCeti.IsOrientingCoordinates`). -/
theorem isOrientingCoordinates_of_mvfderiv_pos [IsManifold 𝓘(ℝ, E) n M] (hn : n ≠ 0)
    {s : Set M} (hs : ∀ z ∈ s, ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, z ∈ q.source ∧
      ∃ L : Submodule ℝ E, IsSliceChart q (L : Set E) s ∧ Module.finrank ℝ L = 1)
    {V : s → Set M} {g : s → M → ℝ} (hV : ∀ x, IsOpen (V x)) (hxV : ∀ x : s, (x : M) ∈ V x)
    (hg : ∀ x, ∀ z ∈ V x, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g x) z)
    (hinj : ∀ x, InjOn (g x) (V x ∩ s))
    (hτ : ∀ z ∈ s, ∃ τ ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) s z),
      ∀ x, z ∈ V x → 0 < mvfderiv 𝓘(ℝ, E) (g x) z τ) :
    IsOrientingCoordinates (fun x ↦ Subtype.val ⁻¹' V x) (fun x z ↦ g x z) :=
  isOrientingCoordinates_of_mvfderiv_pos_of_subset hn subset_rfl hs hV hxV hg hinj hτ

/-! ### Curves in a product `M' × M`

The product manifold `M' × M` is modelled on `E' × E` by `𝓘(ℝ, E').prod 𝓘(ℝ, E)`, not by
`𝓘(ℝ, E' × E)` as the results above need. The two models agree (`modelWithCornersSelf_prod`) once
`M' × M` is read in the product charts with values in `E' × E` (`TauCeti.chartedSpaceProd`). -/

section Prod

variable {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M']
  [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E') n M'] [IsManifold 𝓘(ℝ, E) n M]
  {Q : OpenPartialHomeomorph (M' × M) (E' × E)} {x : M' × M}

/-- **Functions with positive derivative along a tangent vector order a curve of `M' × M` alike**:
`TauCeti.IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos` for the product model
`𝓘(ℝ, E').prod 𝓘(ℝ, E)` of `M' × M`. -/
theorem IsSliceChart.eventually_lt_iff_lt_of_mvfderiv_pos_prod (hn : n ≠ 0)
    (hQ : Q ∈ IsManifold.maximalAtlas (𝓘(ℝ, E').prod 𝓘(ℝ, E)) n (M' × M))
    {L : Submodule ℝ (E' × E)} {s : Set (M' × M)} (hs : IsSliceChart Q (L : Set (E' × E)) s)
    (hL : Module.finrank ℝ L = 1)
    (hx : x ∈ Q.source) (hxs : x ∈ s) {g g' : M' × M → ℝ}
    (hg : MDifferentiableAt (𝓘(ℝ, E').prod 𝓘(ℝ, E)) 𝓘(ℝ) g x)
    (hg' : MDifferentiableAt (𝓘(ℝ, E').prod 𝓘(ℝ, E)) 𝓘(ℝ) g' x)
    {τ : TangentSpace (𝓘(ℝ, E').prod 𝓘(ℝ, E)) x}
    (hτ : τ ∈ Submodule.span ℝ (mtangentConeAt (𝓘(ℝ, E').prod 𝓘(ℝ, E)) s x))
    (hgτ : 0 < mvfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, E)) g x τ)
    (hg'τ : 0 < mvfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, E)) g' x τ) :
    ∀ᶠ w in 𝓝[s] x, (g x < g w ↔ g' x < g' w) := by
  let _ := chartedSpaceProd E' E M' M
  have : IsManifold 𝓘(ℝ, E' × E) n (M' × M) := isManifold_chartedSpaceProd
  rw [← modelWithCornersSelf_prod] at hQ hg hg' hτ hgτ hg'τ
  exact hs.eventually_lt_iff_lt_of_mvfderiv_pos hn hQ hL hx hxs hg hg' hτ hgτ hg'τ

/-- **Signed orders along a curve of `M' × M`**:
`TauCeti.IsSliceChart.eventually_mul_lt_iff_and_of_mvfderiv_pos` for the product model
`𝓘(ℝ, E').prod 𝓘(ℝ, E)` of `M' × M`. -/
theorem IsSliceChart.eventually_mul_lt_iff_and_of_mvfderiv_pos_prod (hn : n ≠ 0)
    (hQ : Q ∈ IsManifold.maximalAtlas (𝓘(ℝ, E').prod 𝓘(ℝ, E)) n (M' × M))
    {L : Submodule ℝ (E' × E)} {s : Set (M' × M)} (hs : IsSliceChart Q (L : Set (E' × E)) s)
    (hL : Module.finrank ℝ L = 1) (hx : x ∈ Q.source) (hxs : x ∈ s) {G g' κ : M' × M → ℝ}
    (hG : MDifferentiableAt (𝓘(ℝ, E').prod 𝓘(ℝ, E)) 𝓘(ℝ) G x)
    (hg' : MDifferentiableAt (𝓘(ℝ, E').prod 𝓘(ℝ, E)) 𝓘(ℝ) g' x)
    {τ : TangentSpace (𝓘(ℝ, E').prod 𝓘(ℝ, E)) x}
    (hτ : τ ∈ Submodule.span ℝ (mtangentConeAt (𝓘(ℝ, E').prod 𝓘(ℝ, E)) s x)) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (hGτ : 0 < (ε : ℝ) * mvfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, E)) G x τ)
    (hg'τ : 0 < mvfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, E)) g' x τ)
    (hκ : ∀ᶠ w in 𝓝[s] x, (κ x < κ w ↔ G x < G w) ∧ (κ w < κ x ↔ G w < G x)) :
    ∀ᶠ w in 𝓝[s] x,
      ((ε : ℝ) * κ x < ε * κ w ↔ g' x < g' w) ∧ ((ε : ℝ) * κ w < ε * κ x ↔ g' w < g' x) := by
  let _ := chartedSpaceProd E' E M' M
  have : IsManifold 𝓘(ℝ, E' × E) n (M' × M) := isManifold_chartedSpaceProd
  rw [← modelWithCornersSelf_prod] at hQ hG hg' hτ hGτ hg'τ
  exact hs.eventually_mul_lt_iff_and_of_mvfderiv_pos hn hQ hL hx hxs hG hg' hτ hε hGτ hg'τ hκ

/-- **A linear form read in a slice chart is a coordinate of a curve of `M' × M`**:
`TauCeti.IsSliceChart.exists_injOn_comp_mvfderiv_pos` for the product model
`𝓘(ℝ, E').prod 𝓘(ℝ, E)` of `M' × M`, together with the smoothness of the coordinate on the source
of the chart. -/
theorem IsSliceChart.exists_injOn_comp_mvfderiv_pos_prod (hn : n ≠ 0)
    (hQ : Q ∈ IsManifold.maximalAtlas (𝓘(ℝ, E').prod 𝓘(ℝ, E)) n (M' × M))
    {L : Submodule ℝ (E' × E)} {s : Set (M' × M)} (hs : IsSliceChart Q (L : Set (E' × E)) s)
    (hL : Module.finrank ℝ L = 1)
    (hx : x ∈ Q.source) (hxs : x ∈ s) {τ : TangentSpace (𝓘(ℝ, E').prod 𝓘(ℝ, E)) x}
    (hτ : τ ∈ Submodule.span ℝ (mtangentConeAt (𝓘(ℝ, E').prod 𝓘(ℝ, E)) s x)) (hτ0 : τ ≠ 0) :
    ∃ ℓ : E' × E →L[ℝ] ℝ, InjOn (ℓ ∘ Q) (Q.source ∩ s) ∧
      0 < mvfderiv (𝓘(ℝ, E').prod 𝓘(ℝ, E)) (ℓ ∘ Q) x τ ∧
      ∀ y ∈ Q.source, ContMDiffAt (𝓘(ℝ, E').prod 𝓘(ℝ, E)) 𝓘(ℝ) n (ℓ ∘ Q) y := by
  let _ := chartedSpaceProd E' E M' M
  have : IsManifold 𝓘(ℝ, E' × E) n (M' × M) := isManifold_chartedSpaceProd
  rw [← modelWithCornersSelf_prod] at hQ hτ
  obtain ⟨ℓ, hinj, hpos⟩ := hs.exists_injOn_comp_mvfderiv_pos hn hQ hL hx hxs hτ hτ0
  have hG (y : M' × M) (hy : y ∈ Q.source) : ContMDiffAt 𝓘(ℝ, E' × E) 𝓘(ℝ) n (ℓ ∘ Q) y :=
    ℓ.contDiff.contMDiff.contMDiffAt.comp y (contMDiffAt_of_mem_maximalAtlas hQ hy)
  rw [modelWithCornersSelf_prod] at hG hpos
  exact ⟨ℓ, hinj, hpos, hG⟩

end Prod

end TauCeti
