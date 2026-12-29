/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Extreme points of images with conical germs

Let `f : X → E` be a map to a real topological vector space, and suppose that `f` maps the
neighbourhood filter of a point `x` onto the neighbourhood filter of `f x` within `f x + C`, for a
set `C` closed under multiplication by positive reals: near `f x`, the images of the small
neighbourhoods of `x` look like the cone `f x + C`. Moment maps of torus actions have this property,
by their local normal forms. If `f x` is an extreme point of the image of `f`, then `C` contains no
line through `0` (`TauCeti.eq_zero_of_mem_extremePoints_range_of_map_nhds_eq`). Conversely, the
image of a small neighbourhood of `x` contains no extreme point of the image other than possibly
`f x`, since every other point of the cone is the midpoint of a segment of its ray. So if `X` is
compact and `f` has conical germs at all points, then its image has only finitely many extreme
points (`TauCeti.finite_extremePoints_range_of_map_nhds_eq`). A functional which is nonnegative on
`C` has a local minimum along `f` at `x` (`TauCeti.isLocalMin_apply_of_map_nhds_eq`).

## Main results

* `TauCeti.eq_zero_of_mem_extremePoints_range_of_map_nhds_eq`: the local cone at an extreme point
  contains no line.
* `TauCeti.eventually_eq_of_mem_extremePoints_range_of_map_nhds_eq`: near `x`, the only possible
  extreme value is `f x`.
* `TauCeti.isLocalMin_apply_of_map_nhds_eq`: a functional nonnegative on the local cone has a local
  minimum along `f` at `x`.
* `TauCeti.finite_extremePoints_range_of_map_nhds_eq`: on a compact space, there are finitely many
  extreme values.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace TauCeti

variable {X E : Type*} [TopologicalSpace X] [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousAdd E] [ContinuousSMul ℝ E] {f : X → E} {x : X} {C : Set E}

/-- **The local cone at an extreme point contains no line.** If `f` maps the neighbourhood filter of
`x` onto that of `f x` within `f x + C`, the value `f x` is an extreme point of the image of `f`,
and `C` contains the line through `c`, then `c = 0`. -/
theorem eq_zero_of_mem_extremePoints_range_of_map_nhds_eq
    (h : map f (𝓝 x) = 𝓝[f x +ᵥ C] (f x)) (hx : f x ∈ (range f).extremePoints ℝ) {c : E}
    (hc : ∀ t : ℝ, t • c ∈ C) : c = 0 := by
  have hrange : range f ∈ 𝓝[f x +ᵥ C] (f x) := h ▸ range_mem_map
  -- Both points `f x ± t c` lie in the image for small `t > 0`.
  have key (d : E) (hd : ∀ t : ℝ, t • d ∈ C) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f x + t • d ∈ range f := by
    have ht : Tendsto (fun t : ℝ ↦ f x + t • d) (𝓝[>] 0) (𝓝[f x +ᵥ C] (f x)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds, .of_forall fun t ↦ ⟨t • d, hd t, rfl⟩⟩
    exact ht.eventually hrange
  obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ := (((key c hc).and (key (-c) fun t ↦ by
    simpa using hc (-t))).and self_mem_nhdsWithin).exists
  have := (mem_extremePoints.1 hx).2 _ h₁ _ h₂
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  exact (smul_eq_zero.1 (add_eq_left.1 this.1)).resolve_left (mem_Ioi.1 ht).ne'

/-- **Near a point with conical germ, the only possible extreme value is the value there.** If `f`
maps the neighbourhood filter of `x` onto that of `f x` within `f x + C`, for a set `C` closed under
multiplication by positive reals, then `f y = f x` for all `y` near `x` whose value is an extreme
point of the image of `f`. -/
theorem eventually_eq_of_mem_extremePoints_range_of_map_nhds_eq
    (h : map f (𝓝 x) = 𝓝[f x +ᵥ C] (f x)) (hC : ∀ c ∈ C, ∀ t : ℝ, 0 < t → t • c ∈ C) :
    ∀ᶠ y in 𝓝 x, f y ∈ (range f).extremePoints ℝ → f y = f x := by
  have hrange : range f ∈ 𝓝[f x +ᵥ C] (f x) := h ▸ range_mem_map
  obtain ⟨W, hW, hxW, hWf⟩ := mem_nhdsWithin.1 hrange
  have hnear : f ⁻¹' (W ∩ (f x +ᵥ C)) ∈ 𝓝 x := by
    rw [← mem_map, h]
    exact inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW)) self_mem_nhdsWithin
  filter_upwards [hnear] with y ⟨hyW, c, hc, hcy⟩ hy
  -- `f y = f x + c` is the midpoint of `f x + (1 ± ε) c`, which lie in the image.
  simp only [vadd_eq_add] at hcy
  have key : ∀ᶠ t in 𝓝 (1 : ℝ), f x + t • c ∈ range f := by
    have ht : Tendsto (fun t : ℝ ↦ f x + t • c) (𝓝 1) (𝓝 (f y)) :=
      Continuous.tendsto' (by fun_prop) 1 _ (by simp [hcy])
    filter_upwards [ht.eventually (hW.mem_nhds hyW), lt_mem_nhds one_pos] with t htW ht0
    exact hWf ⟨htW, t • c, hC c hc t ht0, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 key
  have h₁ := hball (y := 1 + ε / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h₂ := hball (y := 1 - ε / 2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have := (mem_extremePoints.1 hy).2 _ h₁ _ h₂
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [← hcy]; module⟩
  have h0 : (ε / 2) • c = 0 := by
    have := this.1.trans hcy.symm
    rw [add_smul, one_smul] at this
    simpa using this
  rw [← hcy, (smul_eq_zero.1 h0).resolve_left (by positivity), add_zero]

omit [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- **Minima at a conical germ.** If `f` maps the neighbourhood filter of `x` onto that of `f x`
within `f x + C`, then the composite with `f` of a linear functional which is nonnegative on `C` has
a local minimum at `x`. -/
theorem isLocalMin_apply_of_map_nhds_eq (h : map f (𝓝 x) = 𝓝[f x +ᵥ C] (f x)) (ℓ : E →ₗ[ℝ] ℝ)
    (hC : ∀ c ∈ C, 0 ≤ ℓ c) : IsLocalMin (fun y ↦ ℓ (f y)) x := by
  have hnear : ∀ᶠ e in 𝓝[f x +ᵥ C] (f x), ℓ (f x) ≤ ℓ e := by
    filter_upwards [self_mem_nhdsWithin]
    rintro _ ⟨c, hc, rfl⟩
    simpa only [vadd_eq_add, map_add, le_add_iff_nonneg_right] using hC c hc
  rwa [← h, eventually_map] at hnear

/-- **Maps with conical germs have finitely many extreme values.** Let `X` be compact and let `f`
map the neighbourhood filter of every point `x` onto that of `f x` within `f x + C x`, for a set
`C x` closed under multiplication by positive reals. Then the image of `f` has finitely many extreme
points. -/
theorem finite_extremePoints_range_of_map_nhds_eq [CompactSpace X] {C : X → Set E}
    (h : ∀ x, map f (𝓝 x) = 𝓝[f x +ᵥ C x] (f x))
    (hC : ∀ x, ∀ c ∈ C x, ∀ t : ℝ, 0 < t → t • c ∈ C x) :
    ((range f).extremePoints ℝ).Finite := by
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover _ fun x ↦
    eventually_eq_of_mem_extremePoints_range_of_map_nhds_eq (h x) (hC x)
  refine (s.finite_toSet.image f).subset fun v hv ↦ ?_
  obtain ⟨y, rfl⟩ := extremePoints_subset hv
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hs.ge (mem_univ y))
  exact ⟨x, hx, (hy hv).symm⟩

end TauCeti
