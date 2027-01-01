/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import TauCeti.Analysis.Normed.Operator.FiniteDimensional
public import TauCeti.Topology.MetricSpace.Antilipschitz.Basic
public import Mathlib.Topology.UnitInterval
import TauCeti.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Quantitative embeddings of compact sets

An injective map with continuous derivative on a compact convex set is bounded below on chords
if its derivatives are uniformly bounded below on the directions of those chords. The bound
can deteriorate between distant points, but remains positive. Only directions parallel to the
set matter, so the result applies to lower-dimensional simplices in barycentric coordinates.

This is the separation estimate used to preserve injectivity under small Lipschitz errors in
secant approximations; compare Munkres, *Elementary Differential Topology*, Chapter II, §9.
It rests on the uniform first-order approximation of such a map by its derivative at nearby
points, `IsCompact.exists_pos_forall_norm_image_sub_sub_le`.
Without convexity, a map that is C¹ near a compact set, injective on the set, and has
injective derivatives there is antilipschitz on it
(`IsCompact.exists_antilipschitzWith_of_contDiffOn_injOn`): short chords lie in small convex
balls, where the chord bound below applies.

Locally, no compactness is needed: if the derivatives of `f` within a convex set `s` stay within
`C` of a fixed linear map `φ`, and `φ` stretches a chord `y - x` of `s` by at least `c`, then `f`
stretches it by at least `c - C`, that is `(c - C) ‖y - x‖ ≤ ‖f y - f x‖`
(`Convex.mul_norm_sub_le_norm_image_sub_of_norm_hasFDerivWithin_sub_le`).

With one point held fixed, differentiability at that point alone suffices. At a point `x` where
`f` has an antilipschitz derivative, such as an injective derivative on a finite-dimensional
space, `dist x y ≤ K * dist (f x) (f y)` for `y` near `x`
(`HasFDerivWithinAt.exists_eventually_dist_le_mul_dist`,
`HasFDerivAt.exists_eventually_dist_le_mul_dist`). If moreover `f` is continuous on a compact set
`s` on which `x` is the only point with image `f x`, and the derivative is taken within `s`, the
bound holds for every `y ∈ s`
(`IsCompact.exists_forall_dist_le_mul_dist_of_hasFDerivWithinAt`). This is the global self-point
floor at an injective regular point of a map, in the sense of `TauCeti.AntilipschitzWithFrom`.

Conversely, a bound `dist x y ≤ C * dist (f x) (f y)` for `y` near `x` makes the derivative at
`x` antilipschitz with the same constant
(`HasFDerivAt.antilipschitzWith_of_eventually_dist_le_mul_dist`): along each line through `x` the
difference quotients of `f` are stretched by at least `C⁻¹`, and so is their limit.

Such a bound also transports derivatives to the image: if `dist x y ≤ K * dist (f x) (f y)` for
every `y ∈ s` (for instance, when `f` is antilipschitz on `s` and `x ∈ s`), `f` is differentiable
within `s` at `x` with derivative `f'`, and `g ∘ f` has derivative `B` within `s` at `x`, then `g`
has derivative `D` within `f '' s` at `f x` whenever `D ∘L f' = B`
(`HasFDerivWithinAt.hasFDerivWithinAt_image_of_comp`). This identifies derivatives along
bi-Lipschitz parametrizations of rectifiable sets.
-/

public section

open Asymptotics Filter Set Metric
open scoped NNReal Topology

namespace IsCompact

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set V}

/-- A map with a continuous derivative within a compact convex set is uniformly approximated to
first order by its derivative: for every `ε > 0`, the error at nearby points is at most `ε` times
their distance. The derivative need only exist within the set. -/
theorem exists_pos_forall_norm_image_sub_sub_le (hs : IsCompact s) (hconv : Convex ℝ s)
    {F : V → E} {F' : V → V →L[ℝ] E} (hF : ∀ x ∈ s, HasFDerivWithinAt F (F' x) s x)
    (hF' : ContinuousOn F' s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y ∈ s, ‖y - x‖ < δ → ‖F y - F x - F' x (y - x)‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.uniformContinuousOn_of_continuous hF') ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  let T := s ∩ closedBall x ‖y - x‖
  have hderiv : ∀ z ∈ T, HasFDerivWithinAt F (F' z) T z :=
    fun z hz => (hF z hz.1).mono inter_subset_left
  have hnear : ∀ z ∈ T, ‖F' z - F' x‖ ≤ ε := fun z hz => by
    rw [← dist_eq_norm]
    exact (hclose z hz.1 x hx ((mem_closedBall.mp hz.2).trans_lt hxy)).le
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hderiv hnear
    (hconv.inter (convex_closedBall x _)) ⟨hx, by simp⟩ ⟨hy, by simp [dist_eq_norm]⟩

/-- An injective map on a compact convex set whose continuous derivative is uniformly bounded
below on chord directions is antilipschitz on that set. The derivative
need only exist within the set, and need not be injective on the whole ambient space. -/
theorem exists_antilipschitzWith_of_hasFDerivWithinAt (hs : IsCompact s) (hconv : Convex ℝ s)
    {F : V → E} {F' : V → V →L[ℝ] E}
    (hF : ∀ x ∈ s, HasFDerivWithinAt F (F' x) s x) (hF' : ContinuousOn F' s)
    (hinj : InjOn F s) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, c * ‖y - z‖ ≤ ‖F' x (y - z)‖) :
    ∃ K > 0, AntilipschitzWith K (s.domRestrict F) := by
  obtain ⟨δ, hδ, hest⟩ := hs.exists_pos_forall_norm_image_sub_sub_le hconv hF hF' (half_pos hc)
  refine hs.exists_antilipschitzWith_of_locally (fun x hx => (hF x hx).continuousWithinAt) hinj
    (half_pos hc) hδ fun x hx y hy hxy => ?_
  rw [dist_comm, dist_eq_norm] at hxy
  have hest := hest x hx y hy hxy
  have hlower := hbound x hx y hy x hx
  have htriangle := norm_sub_norm_le (F' x (y - x)) (F y - F x)
  rw [norm_sub_rev (F' x (y - x))] at htriangle
  simp only [dist_eq_norm, norm_sub_rev x y, norm_sub_rev (F x) (F y)]
  nlinarith

end IsCompact

namespace Convex

variable {𝕜 E G : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A lower bound on chords from a nearly constant derivative.** If `f` has derivatives `f' x`
within a convex set `s` with `‖f' x - φ‖ ≤ C` on `s`, and `c ‖y - x‖ ≤ ‖φ (y - x)‖` for
`x, y ∈ s`, then `(c - C) ‖y - x‖ ≤ ‖f y - f x‖`. -/
theorem mul_norm_sub_le_norm_image_sub_of_norm_hasFDerivWithin_sub_le {f : E → G}
    {f' : E → E →L[𝕜] G} {φ : E →L[𝕜] G} {s : Set E} {c C : ℝ} {x y : E}
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (bound : ∀ x ∈ s, ‖f' x - φ‖ ≤ C)
    (hs : Convex ℝ s) (xs : x ∈ s) (ys : y ∈ s) (hφ : c * ‖y - x‖ ≤ ‖φ (y - x)‖) :
    (c - C) * ‖y - x‖ ≤ ‖f y - f x‖ := by
  have hmv := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf bound xs ys
  have := norm_sub_norm_le (φ (y - x)) (f y - f x)
  rw [norm_sub_rev (φ (y - x))] at this
  linarith

end Convex

namespace IsCompact

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set V}

/-- A map that is C¹ on a neighborhood of a compact set, injective on the set, and has
injective derivatives there is antilipschitz on that set. The domain is any finite-dimensional
real normed space; neither the compact set nor its neighborhood need be convex. -/
theorem exists_antilipschitzWith_of_contDiffOn_injOn [FiniteDimensional ℝ V]
    (hs : IsCompact s) {f : V → E} {U : Set V} (hU : IsOpen U)
    (hsU : s ⊆ U) (hf : ContDiffOn ℝ 1 f U)
    (hi : InjOn f s) (hD : ∀ x ∈ s, Function.Injective (fderiv ℝ f x)) :
    ∃ L : ℝ≥0, AntilipschitzWith L (s.domRestrict f) := by
  have hDf := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hd x (hx : x ∈ U) :=
    ((hf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨c, hc, hbound⟩ := hs.exists_pos_forall_mul_norm_le (hDf.mono hsU) hD
  obtain ⟨r, hr, hrU⟩ := hs.exists_cthickening_subset_open hU hsU
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (hs.cthickening.uniformContinuousOn_of_continuous (hDf.mono hrU)) (c / 2) (half_pos hc)
  obtain ⟨L, _, hL⟩ := hs.exists_antilipschitzWith_of_locally (hf.continuousOn.mono hsU) hi
    (half_pos hc) (lt_min hr hδ) (δ := min r δ) fun x hx y _hy hxy ↦ by
      -- Short chords lie in a convex ball inside the neighborhood where the derivative is uniform.
      let B := closedBall x ‖y - x‖
      have hxy' : ‖y - x‖ < min r δ := by rwa [dist_comm, dist_eq_norm] at hxy
      have hBs : B ⊆ cthickening r s :=
        (closedBall_subset_closedBall (hxy'.le.trans (min_le_left _ _))).trans
          (closedBall_subset_cthickening hx r)
      have hnear : ∀ z ∈ B, ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ c / 2 := fun z hz ↦ by
        rw [← dist_eq_norm]
        exact (hclose z (hBs hz) x (self_subset_cthickening s hx)
          ((mem_closedBall.mp hz).trans_lt (hxy'.trans_le (min_le_right _ _)))).le
      have hest := Convex.mul_norm_sub_le_norm_image_sub_of_norm_hasFDerivWithin_sub_le
        (fun z hz ↦ (hd z (hrU (hBs hz))).hasFDerivWithinAt) hnear (convex_closedBall x _)
        (by simp [B] : x ∈ B) (by simp [B, dist_eq_norm] : y ∈ B) (hbound x hx (y - x))
      simp only [dist_eq_norm, norm_sub_rev x y, norm_sub_rev (f x) (f y)]
      linarith
  exact ⟨L, hL⟩

end IsCompact

section Pointwise

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {f' : E →L[𝕜] F}
  {s : Set E} {x : E} {C : ℝ≥0}

/-- At a point where a map has an antilipschitz derivative within a set, the points of the set
near `x` are separated from `x` by their images: `dist x y ≤ K * dist (f x) (f y)` for some `K`. -/
theorem HasFDerivWithinAt.exists_eventually_dist_le_mul_dist (h : HasFDerivWithinAt f f' s x)
    (hf' : AntilipschitzWith C f') :
    ∃ K : ℝ≥0, ∀ᶠ y in 𝓝[s] x, dist x y ≤ K * dist (f x) (f y) := by
  -- As in Mathlib's `HasFDerivWithinAt.tendsto_nhdsWithin_nhdsNE`: `y - x` is `O(f' (y - x))`,
  -- which is asymptotically equivalent to `f y - f x`.
  have A : (fun y ↦ y - x) =O[𝓝[s] x] fun y ↦ f' (y - x) := isBigO_iff.2
    ⟨C, .of_forall fun y ↦ by
      simpa only [dist_zero_right, map_zero] using hf'.le_mul_dist (y - x) 0⟩
  have B : (fun y ↦ f y - f x) ~[𝓝[s] x] fun y ↦ f' (y - x) := h.isLittleO.trans_isBigO A
  obtain ⟨c, hc⟩ := (A.trans B.isBigO_symm).bound
  refine ⟨c.toNNReal, hc.mono fun y hy ↦ ?_⟩
  rw [dist_comm x, dist_comm (f x), dist_eq_norm, dist_eq_norm]
  exact hy.trans (by gcongr; exact Real.le_coe_toNNReal c)

/-- At a point where a map has an antilipschitz derivative, nearby points are separated from `x`
by their images: `dist x y ≤ K * dist (f x) (f y)` for `y` near `x`, for some `K`. -/
theorem HasFDerivAt.exists_eventually_dist_le_mul_dist (h : HasFDerivAt f f' x)
    (hf' : AntilipschitzWith C f') : ∃ K : ℝ≥0, ∀ᶠ y in 𝓝 x, dist x y ≤ K * dist (f x) (f y) := by
  simpa only [nhdsWithin_univ] using
    (h.hasFDerivWithinAt (s := univ)).exists_eventually_dist_le_mul_dist hf'

/-- **A lower distance bound at a point passes to the derivative.** If
`dist x y ≤ C * dist (f x) (f y)` for every `y` near `x`, then the derivative of `f` at `x` is
antilipschitz with constant `C`, and in particular injective. This is the converse of
`HasFDerivAt.exists_eventually_dist_le_mul_dist`. -/
theorem HasFDerivAt.antilipschitzWith_of_eventually_dist_le_mul_dist (h : HasFDerivAt f f' x)
    (hC : ∀ᶠ y in 𝓝 x, dist x y ≤ C * dist (f x) (f y)) : AntilipschitzWith C f' := by
  refine f'.antilipschitz_of_bound fun v ↦ ?_
  -- Along the line `t ↦ x + t • v`, the difference quotients of `f` tend to `f' v`.
  have hline : HasDerivAt (fun t : 𝕜 ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const v).const_add x
  have hslope : Tendsto (slope (fun t : 𝕜 ↦ f (x + t • v)) 0) (𝓝[≠] 0) (𝓝 (f' v)) :=
    hasDerivAt_iff_tendsto_slope.1 (HasFDerivAt.comp_hasDerivAt_of_eq (0 : 𝕜) h hline (by simp))
  -- Each of these quotients is stretched by at least `C⁻¹` relative to `v`.
  have hx : Tendsto (fun t : 𝕜 ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using hline.continuousAt.tendsto
  have hle : ∀ᶠ t in 𝓝[≠] (0 : 𝕜), ‖v‖ ≤ C * ‖slope (fun t : 𝕜 ↦ f (x + t • v)) 0 t‖ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hx.eventually hC)]
      with t (ht : t ≠ 0) hy
    have ht' : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
    rw [dist_self_add_right, norm_smul, dist_eq_norm, norm_sub_rev] at hy
    have hs : ‖slope (fun t : 𝕜 ↦ f (x + t • v)) 0 t‖ = ‖t‖⁻¹ * ‖f (x + t • v) - f x‖ := by
      simp [slope_def_module, norm_smul]
    calc ‖v‖ = ‖t‖⁻¹ * (‖t‖ * ‖v‖) := by field_simp
      _ ≤ ‖t‖⁻¹ * (C * ‖f (x + t • v) - f x‖) := by gcongr
      _ = C * ‖slope (fun t : 𝕜 ↦ f (x + t • v)) 0 t‖ := by rw [hs]; ring
  exact ge_of_tendsto (hslope.norm.const_mul (C : ℝ)) hle

/-- **A lower bound on increments passes to the derivative.** If
`‖y - x‖ ≤ Λ * ‖f y - f x‖` for all `y` near `x`, then `‖v‖ ≤ Λ * ‖f' v‖` for every vector `v`.
The constant `Λ` is an arbitrary real number; when `Λ < 0` the hypothesis forces every vector to
vanish. -/
theorem HasFDerivAt.norm_le_mul_norm_apply_of_eventually (h : HasFDerivAt f f' x) {Λ : ℝ}
    (hbound : ∀ᶠ y in 𝓝 x, ‖y - x‖ ≤ Λ * ‖f y - f x‖) (v : E) :
    ‖v‖ ≤ Λ * ‖f' v‖ := by
  have hC : ∀ᶠ y in 𝓝 x, dist x y ≤ Λ.toNNReal * dist (f x) (f y) := by
    filter_upwards [hbound] with y hy
    rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]
    exact hy.trans (by gcongr; exact Real.le_coe_toNNReal Λ)
  have hv := (h.antilipschitzWith_of_eventually_dist_le_mul_dist hC).le_mul_dist v 0
  rw [dist_zero_right, map_zero, dist_zero_right] at hv
  rcases le_or_gt 0 Λ with hΛ | hΛ
  · rwa [Real.coe_toNNReal _ hΛ] at hv
  · rw [Real.toNNReal_of_nonpos hΛ.le, NNReal.coe_zero, zero_mul, norm_le_zero_iff] at hv
    simp [hv]

/-- Let `f` be continuous on a compact set `s`, with an antilipschitz derivative within `s` at
`x`, and let `x` be the only point of `s` with image `f x`. Then
`dist x y ≤ K * dist (f x) (f y)` for every `y ∈ s`, for some `K`. -/
theorem IsCompact.exists_forall_dist_le_mul_dist_of_hasFDerivWithinAt (hs : IsCompact s)
    (hf : ContinuousOn f s) (hinj : ∀ y ∈ s, f y = f x → y = x) (h : HasFDerivWithinAt f f' s x)
    (hf' : AntilipschitzWith C f') : ∃ K : ℝ≥0, ∀ y ∈ s, dist x y ≤ K * dist (f x) (f y) :=
  have ⟨_, hK⟩ := h.exists_eventually_dist_le_mul_dist hf'
  hs.exists_forall_dist_le_mul_dist_of_eventually hf hinj hK

/-- **Derivatives along an antilipschitz image.** Let `f` have derivative `f'` within `s` at
`x`, and let `dist x y ≤ K * dist (f x) (f y)` for every `y ∈ s`; this holds, for instance, when
`f` is antilipschitz on `s` and `x ∈ s`. If `g ∘ f` has derivative `B` within `s` at `x`, then `g`
has derivative `D` within the image `f '' s` at `f x`, for every `D` with `D ∘L f' = B`. Nothing
is assumed about `g` off `f '' s`. -/
theorem HasFDerivWithinAt.hasFDerivWithinAt_image_of_comp {G : Type*} [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {g : F → G} {B : E →L[𝕜] G} {D : F →L[𝕜] G} {K : ℝ}
    (hf : HasFDerivWithinAt f f' s x) (hK : ∀ y ∈ s, dist x y ≤ K * dist (f x) (f y))
    (hgf : HasFDerivWithinAt (g ∘ f) B s x) (hD : D ∘L f' = B) :
    HasFDerivWithinAt g D (f '' s) (f x) := by
  refine .of_isLittleO <| isLittleO_iff.2 fun ε hε ↦ ?_
  set M : ℝ := max K 0 + 1
  have hM : 0 < M := by positivity
  -- Both remainders in the parameter are small compared with `ε / (2 M (‖D‖ + 1))`.
  set η : ℝ := ε / (2 * M * (‖D‖ + 1))
  have hη : 0 < η := by positivity
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhdsWithin_iff.1
    ((isLittleO_iff.1 hgf.isLittleO hη).and (isLittleO_iff.1 hf.isLittleO hη))
  refine Metric.mem_nhdsWithin_iff.2 ⟨δ / M, by positivity, ?_⟩
  rintro _ ⟨hz, u, hu, rfl⟩
  -- On `s`, the parameter distance is controlled by the image distance.
  have hdu : ‖u - x‖ ≤ M * ‖f u - f x‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm, dist_comm (f u)]
    exact (hK u hu).trans (by gcongr; linarith [le_max_left K 0])
  have hlt : dist u x < δ :=
    (dist_eq_norm u x ▸ hdu).trans_lt ((lt_div_iff₀' hM).1 (by simpa [dist_eq_norm] using hz))
  obtain ⟨h₁, h₂⟩ := hδs ⟨mem_ball.2 hlt, hu⟩
  simp only [mem_ofPred_eq, Function.comp_apply] at h₁ h₂ ⊢
  calc ‖g (f u) - g (f x) - D (f u - f x)‖
      = ‖(g (f u) - g (f x) - B (u - x)) - D (f u - f x - f' (u - x))‖ := by
        rw [← hD]; simp only [ContinuousLinearMap.comp_apply, map_sub]; abel_nf
    _ ≤ η * ‖u - x‖ + ‖D‖ * (η * ‖u - x‖) :=
        (norm_sub_le _ _).trans (add_le_add h₁ ((D.le_opNorm _).trans (by gcongr)))
    _ = η * (‖D‖ + 1) * ‖u - x‖ := by ring
    _ ≤ η * (‖D‖ + 1) * (M * ‖f u - f x‖) := by gcongr
    _ = ε / 2 * ‖f u - f x‖ := by simp only [η]; field_simp
    _ ≤ ε * ‖f u - f x‖ := by gcongr; linarith

end Pointwise

open Filter Asymptotics
open scoped Topology

/- The straight-line comparison is adapted from ComplexClassDifferentiableInvariance:
   https://github.com/Paul-Lez/HodgeConjecture/blob/2ead713179628a3c738197d5996f51c8a9c886ac/HodgeConjecture/Lemmas/AlgebraicTopology/LocalHomology/ComplexClassDifferentiableInvariance.lean -/

namespace ContinuousLinearMap

section Linearization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near a point with an antilipschitz derivative, the segment from the affine approximation
to the map avoids the value at that point, except at the point itself. -/
theorem exists_open_linearization_ne (f : E → F) (f' : E →L[ℝ] F) (x : E)
    (hf' : HasFDerivAt f f' x) {K : ℝ≥0} (hK : AntilipschitzWith K f') :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ (t : unitInterval) (z : E), z ∈ U → z ≠ x →
      f x + f' (z - x) + (t : ℝ) • (f z - (f x + f' (z - x))) ≠ f x := by
  obtain ⟨ε, hε, hKε⟩ := exists_pos_mul_lt one_pos (K : ℝ)
  have herr : ∀ᶠ z in 𝓝 x, ‖f z - f x - f' (z - x)‖ ≤ ε * ‖z - x‖ :=
    (isLittleO_iff.1 hf'.isLittleO) hε
  obtain ⟨U, hUsub, hUopen, hxU⟩ := _root_.mem_nhds_iff.mp herr
  refine ⟨U, hUopen, hxU, ?_⟩
  intro t z hzU hzx
  have hne : f' (z - x) + (t : ℝ) • (f z - f x - f' (z - x)) ≠ 0 := by
    refine f'.apply_add_ne_zero_of_forall_norm_le (f'.bound_of_antilipschitz hK)
      hKε (sub_ne_zero.mpr hzx) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (hUsub hzU)
  have hsub : f x + f' (z - x) + (t : ℝ) • (f z - (f x + f' (z - x))) - f x =
      f' (z - x) + (t : ℝ) • (f z - f x - f' (z - x)) := by
    rw [sub_add_eq_sub_sub]
    abel
  rw [← hsub] at hne
  exact sub_ne_zero.mp hne

/-- At a zero with an antilipschitz derivative, the straight line from the derivative to the map
avoids zero on a punctured open neighborhood. -/
theorem exists_open_linearization_ne_zero {f : E → F} (f' : E →L[ℝ] F)
    (hf0 : f 0 = 0) (hf' : HasFDerivAt f f' 0) {K : ℝ≥0} (hK : AntilipschitzWith K f') :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧ ∀ (t : unitInterval) (z : E),
      z ∈ U → z ≠ 0 → f' z + (t : ℝ) • (f z - f' z) ≠ 0 := by
  simpa only [hf0, sub_zero, zero_add] using f'.exists_open_linearization_ne f 0 hf' hK

end Linearization

section InjectiveLinearization

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An injective derivative on a finite-dimensional domain gives punctured-neighborhood
avoidance for the straight-line homotopy. -/
theorem exists_open_linearization_ne_zero_of_injective [FiniteDimensional ℝ E]
    {f : E → F} (f' : E →L[ℝ] F)
    (hf0 : f 0 = 0) (hf' : HasFDerivAt f f' 0) (hinj : Function.Injective f') :
    ∃ U : Set E, IsOpen U ∧ 0 ∈ U ∧ ∀ (t : unitInterval) (z : E),
      z ∈ U → z ≠ 0 → f' z + (t : ℝ) • (f z - f' z) ≠ 0 := by
  obtain ⟨K, _, hK⟩ := f'.toLinearMap.injective_iff_antilipschitz.mp hinj
  have hK' : AntilipschitzWith K f' := by
    simpa only [ContinuousLinearMap.coe_coe] using hK
  exact f'.exists_open_linearization_ne_zero hf0 hf' hK'

end InjectiveLinearization

end ContinuousLinearMap
