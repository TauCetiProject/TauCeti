/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.GlobalTurning
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Polygon.ShortTurn
public import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.UnboundedEdge
import TauCeti.Analysis.Complex.Conformal.SchwarzChristoffel.Polygon.Boundary
import TauCeti.Analysis.Complex.PlaneSeparation.Segment
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TurningChain
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic

/-!
# Separation of Schwarz--Christoffel sides from the closing side

With the total exponent `-2`, the two unbounded pieces of the Schwarz--Christoffel boundary both
run in the positive real direction (`schwarzChristoffelBoundary_lt_vertexAtInfinity` and
`schwarzChristoffelVertexAtInfinity_lt_boundary`): the last finite vertex, the vertex at infinity
and the first finite vertex lie on one horizontal line in this order.

Under the classical convex-polygon hypotheses (strictly ordered prevertices and exponents in
`(-1, 0)`), every other finite vertex lies strictly above that line.  The bounded side vectors have
arguments strictly increasing in `(-2π, 0)`, so the heights of the vertices first increase and then
decrease; since the first and last vertices have equal heights, all intermediate heights are
larger.

Consequently a bounded side meets the closing line at most in an endpoint shared with the closing
side, and nonadjacent bounded and closing polygon sides are disjoint.  Together with the separation
of nonadjacent bounded sides, this is the input for global simplicity of the Schwarz--Christoffel
polygon.

## Main results

* `TauCeti.im_schwarzChristoffelVertex_zero_lt` -- every finite vertex other than the first and
  the last lies strictly above the closing line.
* `TauCeti.disjoint_schwarzChristoffelPolygon_edgeSet_last_prevertex` and
  `TauCeti.disjoint_schwarzChristoffelPolygon_edgeSet_last` -- bounded sides are disjoint from the
  nonadjacent closing sides.

## References

* L. Ahlfors, *Complex Analysis*, Ch. 6, Section 2.
* T. Driscoll and L. Trefethen, *Schwarz--Christoffel Mapping*, Ch. 2.
-/

public section

noncomputable section

open Complex Set UpperHalfPlane
open scoped ComplexOrder

namespace TauCeti

variable {n : ℕ}

/-- The closing side runs from the last finite vertex through the vertex at infinity to the first
finite vertex, horizontally and in the positive real direction. The prevertices may coincide, and
only the total exponents at these two prevertices have to be greater than `-1`. -/
theorem schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : Monotone a)
    (h0 : -1 < ∑ i with a i = a 0, e i) (hlast : -1 < ∑ i with a i = a (Fin.last n), e i)
    (hsum : ∑ k, e k = -2) :
    schwarzChristoffelVertex a e z₀ (Fin.last n) < schwarzChristoffelVertexAtInfinity a e z₀ ∧
      schwarzChristoffelVertexAtInfinity a e z₀ < schwarzChristoffelVertex a e z₀ 0 := by
  have hr := schwarzChristoffelBoundary_lt_vertexAtInfinity a e z₀ hlast
    (fun l _ ↦ ha l.le_last) (by rw [hsum]; norm_num)
  have hl := schwarzChristoffelVertexAtInfinity_lt_boundary a e z₀ h0 (fun l _ ↦ ha l.zero_le) hsum
  rw [schwarzChristoffelBoundary_apply_prevertex a e z₀ _] at hr hl
  exact ⟨hr, hl⟩

/-- **The vertex at infinity lies on the closing line.** Its imaginary part equals that of the
first finite vertex. -/
@[simp]
theorem im_schwarzChristoffelVertexAtInfinity_eq_im_zero
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : StrictMono a)
    (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0) (hsum : ∑ k, e k = -2) :
    (schwarzChristoffelVertexAtInfinity a e z₀).im =
      (schwarzChristoffelVertex a e z₀ 0).im := by
  exact (Complex.lt_def.mp
    (schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero a e z₀ ha.monotone
      (lt_sum_filter_eq_apply_of_injective ha.injective (fun k ↦ (he k).1) _)
      (lt_sum_filter_eq_apply_of_injective ha.injective (fun k ↦ (he k).1) _) hsum).2).2

/-- **The first and last finite vertices lie on the same closing line.** Their imaginary parts
agree. -/
@[simp]
theorem im_schwarzChristoffelVertex_last_eq_im_zero
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : StrictMono a)
    (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0) (hsum : ∑ k, e k = -2) :
    (schwarzChristoffelVertex a e z₀ (Fin.last n)).im =
      (schwarzChristoffelVertex a e z₀ 0).im := by
  obtain ⟨hr, hl⟩ :=
    schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero a e z₀ ha.monotone
      (lt_sum_filter_eq_apply_of_injective ha.injective (fun k ↦ (he k).1) _)
      (lt_sum_filter_eq_apply_of_injective ha.injective (fun k ↦ (he k).1) _) hsum
  exact (Complex.lt_def.mp hr).2.trans (Complex.lt_def.mp hl).2

/-- The height increment along a bounded side is its positive length times the sine of its edge
angle. -/
private lemma exists_im_schwarzChristoffelVertex_succ_sub (a e : Fin (n + 1) → ℝ)
    (z₀ : UpperHalfPlane) (ha : StrictMono a) (hfinite : ∀ k, -1 < ∑ l with a l = a k, e l)
    (i : Fin n) :
    ∃ d : ℝ, 0 < d ∧ (schwarzChristoffelVertex a e z₀ i.succ).im -
        (schwarzChristoffelVertex a e z₀ i.castSucc).im =
      d * Real.sin (schwarzChristoffelEdgeAngle a e (a i.castSucc)) := by
  refine ⟨‖schwarzChristoffelVertex a e z₀ i.succ - schwarzChristoffelVertex a e z₀ i.castSucc‖,
    norm_pos_iff.mpr (sub_ne_zero.mpr ?_), ?_⟩
  · refine (schwarzChristoffelVertex_ne a e z₀ (ha i.castSucc_lt_succ) ?_ (hfinite _)
      (hfinite _)).symm
    intro k _ hk
    have hik := Fin.lt_def.mp ((ha.lt_iff_lt).mp hk.1)
    have hki := Fin.lt_def.mp ((ha.lt_iff_lt).mp hk.2)
    simp only [Fin.val_castSucc, Fin.val_succ] at hik hki
    omega
  · rw [← Complex.sub_im]
    conv_lhs => rw [schwarzChristoffelVertex_succ_sub_eq_norm_mul a e z₀ ha.monotone i
      (hfinite _) (hfinite _)]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.exp_ofReal_mul_I_im]

/-- **The finite vertices lie above the closing line.**  For strictly ordered prevertices with
exponents in `(-1, 0)` summing to `-2`, every finite Schwarz--Christoffel vertex other than the
first and the last lies strictly above the horizontal line through the first vertex, which also
contains the last vertex and the vertex at infinity. -/
theorem im_schwarzChristoffelVertex_zero_lt (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane)
    (ha : StrictMono a) (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0) (hsum : ∑ k, e k = -2)
    {k : Fin (n + 1)} (hk₀ : k ≠ 0) (hkn : k ≠ Fin.last n) :
    (schwarzChristoffelVertex a e z₀ 0).im < (schwarzChristoffelVertex a e z₀ k).im := by
  have hfinite := lt_sum_filter_eq_apply_of_injective ha.injective fun k ↦ (he k).1
  set θ : Fin (n + 1) → ℝ := fun l ↦ schwarzChristoffelEdgeAngle a e (a l)
  have hθmono : StrictMono θ :=
    schwarzChristoffelEdgeAngle_comp_strictMono a e ha fun l ↦ (he l).2
  have hθlow (l : Fin (n + 1)) : -2 * Real.pi < θ l :=
    (schwarzChristoffelEdgeAngle_mem_Ioc a e (fun l ↦ (he l).2) hsum l).1
  have hθlast : θ (Fin.last n) = 0 :=
    schwarzChristoffelEdgeAngle_eq_zero_of_last_le a e ha.monotone le_rfl
  -- The first and last vertices have equal heights.
  have hends : (schwarzChristoffelVertex a e z₀ (Fin.last n)).im =
      (schwarzChristoffelVertex a e z₀ 0).im :=
    im_schwarzChristoffelVertex_last_eq_im_zero a e z₀ ha he hsum
  -- Telescope the heights along the natural-number indices.
  let W : ℕ → ℝ := fun m ↦ if hm : m < n + 1 then (schwarzChristoffelVertex a e z₀ ⟨m, hm⟩).im
    else 0
  have hW (l : Fin (n + 1)) : W l = (schwarzChristoffelVertex a e z₀ l).im := by
    simp only [W, l.isLt, ↓reduceDIte, Fin.eta]
  have hstep (l : ℕ) (hl : l < n) : ∃ d : ℝ, 0 < d ∧
      W (l + 1) - W l = d * Real.sin (θ ⟨l, by omega⟩) := by
    obtain ⟨d, hd, h⟩ := exists_im_schwarzChristoffelVertex_succ_sub a e z₀ ha hfinite ⟨l, hl⟩
    refine ⟨d, hd, ?_⟩
    have h1 := hW ⟨l + 1, by omega⟩
    have h0 := hW ⟨l, by omega⟩
    rw [Fin.val_mk] at h1 h0
    rw [h1, h0]
    simpa only [Fin.succ_mk, Fin.castSucc_mk] using h
  have hkval : 0 < k.val := Fin.pos_iff_ne_zero.mpr hk₀
  have hkn' : k.val < n := by
    simpa only [Fin.lt_def, Fin.val_last] using Fin.lt_last_iff_ne_last.mpr hkn
  rw [← hW, ← hW]
  simp only [Fin.val_zero]
  by_cases hθk : θ k ≤ -Real.pi
  · exact height_lt_of_monotone_turning_of_le_neg_pi W θ hθmono hθlow hkval hθk hstep
  · have hWn : W n = W 0 := by
      have h1 := hW (Fin.last n)
      have h0 := hW 0
      rw [Fin.val_last] at h1
      rw [Fin.val_zero] at h0
      rw [h1, h0, hends]
    exact height_lt_of_monotone_turning_of_neg_pi_lt W θ hθmono hθlast hkn' (not_le.1 hθk) hstep
      hWn

/-- **Every finite Schwarz--Christoffel vertex lies on or above the closing line.** The line is
identified by the imaginary part of the first finite vertex. -/
@[grind .]
theorem im_schwarzChristoffelVertex_zero_le (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane)
    (ha : StrictMono a) (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0) (hsum : ∑ k, e k = -2)
    (k : Fin (n + 1)) :
    (schwarzChristoffelVertex a e z₀ 0).im ≤ (schwarzChristoffelVertex a e z₀ k).im := by
  rcases eq_or_ne k 0 with rfl | hk₀
  · exact le_rfl
  rcases eq_or_ne k (Fin.last n) with rfl | hkn
  · exact (im_schwarzChristoffelVertex_last_eq_im_zero a e z₀ ha he hsum).ge
  · exact (im_schwarzChristoffelVertex_zero_lt a e z₀ ha he hsum hk₀ hkn).le

/-- A point of a bounded side lying no higher than the closing line is the endpoint `V k` of that
side, provided the other endpoint `V k'` is neither the first nor the last vertex. -/
private lemma eq_of_mem_segment_schwarzChristoffelVertex_of_im_le (a e : Fin (n + 1) → ℝ)
    (z₀ : UpperHalfPlane) (ha : StrictMono a) (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0)
    (hsum : ∑ k, e k = -2) (k : Fin (n + 1)) {k' : Fin (n + 1)} (hk₀ : k' ≠ 0)
    (hkn : k' ≠ Fin.last n) {z : ℂ}
    (hz : z ∈ segment ℝ (schwarzChristoffelVertex a e z₀ k) (schwarzChristoffelVertex a e z₀ k'))
    (hzh : z.im ≤ (schwarzChristoffelVertex a e z₀ 0).im) :
    z = schwarzChristoffelVertex a e z₀ k := by
  have hk := im_schwarzChristoffelVertex_zero_le a e z₀ ha he hsum k
  have hk' := im_schwarzChristoffelVertex_zero_lt a e z₀ ha he hsum hk₀ hkn
  exact eq_left_of_mem_segment_of_im_le_of_lt hk hk' hz hzh

/-- **A bounded side misses the nonadjacent right-hand closing side.**  Under the classical
convex-polygon hypotheses, the bounded side from vertex `i` to vertex `i + 1`, where `i + 1` is not
the last finite vertex, is disjoint from the polygon side joining the last finite vertex to the
vertex at infinity. -/
theorem disjoint_schwarzChristoffelPolygon_edgeSet_last_prevertex (a e : Fin (n + 1) → ℝ)
    (z₀ : UpperHalfPlane) (ha : StrictMono a) (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0)
    (hsum : ∑ k, e k = -2) (i : Fin n) (hi : i.val + 1 < n) :
    Disjoint ((schwarzChristoffelPolygon a e z₀).edgeSet ℝ i.castSucc.castSucc)
      ((schwarzChristoffelPolygon a e z₀).edgeSet ℝ (Fin.last n).castSucc) := by
  obtain ⟨hr, hl⟩ := schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero
      a e z₀ ha.monotone
      (lt_sum_filter_eq_apply_of_injective ha.injective (fun k ↦ (he k).1) _)
      (lt_sum_filter_eq_apply_of_injective ha.injective (fun k ↦ (he k).1) _) hsum
  rw [schwarzChristoffelPolygon_edgeSet_castSucc_castSucc,
    schwarzChristoffelPolygon_edgeSet_last_prevertex, Set.disjoint_left]
  intro z hzi hzc
  -- The closing side is horizontal at the height of the first vertex and ends left of it.
  obtain ⟨hz₁, hz₂⟩ := segment_subset_Icc hr.le hzc
  have hzim : z.im = (schwarzChristoffelVertex a e z₀ 0).im :=
    ((Complex.le_def.mp hz₁).2.symm.trans (Complex.lt_def.mp hr).2).trans
      (Complex.lt_def.mp hl).2
  have hsucc : i.succ ≠ Fin.last n := by
    rw [Ne, Fin.ext_iff, Fin.val_succ, Fin.val_last]
    omega
  have hzeq := eq_of_mem_segment_schwarzChristoffelVertex_of_im_le a e z₀ ha he hsum _
    (Fin.succ_ne_zero i) hsucc hzi hzim.le
  rcases eq_or_ne i.castSucc 0 with h0 | h0
  · rw [hzeq, h0] at hz₂
    exact (Complex.le_def.mp hz₂).1.not_gt (Complex.lt_def.mp hl).1
  · have hlt := im_schwarzChristoffelVertex_zero_lt a e z₀ ha he hsum h0
      (Fin.castSucc_lt_last i).ne
    rw [← hzeq, hzim] at hlt
    exact hlt.false

/-- **A bounded side misses the nonadjacent left-hand closing side.**  Under the classical
convex-polygon hypotheses, the bounded side from vertex `i` to vertex `i + 1`, where `i` is not the
first finite vertex, is disjoint from the polygon side joining the vertex at infinity to the first
finite vertex. -/
theorem disjoint_schwarzChristoffelPolygon_edgeSet_last (a e : Fin (n + 1) → ℝ)
    (z₀ : UpperHalfPlane) (ha : StrictMono a) (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0)
    (hsum : ∑ k, e k = -2) (i : Fin n) (hi : 0 < i.val) :
    Disjoint ((schwarzChristoffelPolygon a e z₀).edgeSet ℝ i.castSucc.castSucc)
      ((schwarzChristoffelPolygon a e z₀).edgeSet ℝ (Fin.last (n + 1))) := by
  obtain ⟨hr, hl⟩ := schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero
      a e z₀ ha.monotone
      (lt_sum_filter_eq_apply_of_injective ha.injective (fun k ↦ (he k).1) _)
      (lt_sum_filter_eq_apply_of_injective ha.injective (fun k ↦ (he k).1) _) hsum
  rw [schwarzChristoffelPolygon_edgeSet_castSucc_castSucc,
    schwarzChristoffelPolygon_edgeSet_last, Set.disjoint_left]
  intro z hzi hzc
  -- The closing side is horizontal at the height of the first vertex and starts right of the
  -- last vertex.
  obtain ⟨hz₁, -⟩ := segment_subset_Icc hl.le hzc
  have hzim : z.im = (schwarzChristoffelVertex a e z₀ 0).im :=
    (Complex.le_def.mp hz₁).2.symm.trans (Complex.lt_def.mp hl).2
  have hcast : i.castSucc ≠ 0 := by
    rw [Ne, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero]
    omega
  have hzeq := eq_of_mem_segment_schwarzChristoffelVertex_of_im_le a e z₀ ha he hsum _
    hcast (Fin.castSucc_lt_last i).ne (by rwa [segment_symm] at hzi) hzim.le
  rcases eq_or_ne i.succ (Fin.last n) with hn | hn
  · rw [hzeq, hn] at hz₁
    exact (Complex.le_def.mp hz₁).1.not_gt (Complex.lt_def.mp hr).1
  · have hlt := im_schwarzChristoffelVertex_zero_lt a e z₀ ha he hsum (Fin.succ_ne_zero i) hn
    rw [← hzeq, hzim] at hlt
    exact hlt.false

/-- The bounded Schwarz--Christoffel boundary arc lies strictly above the closing line,
except at its first and last prevertices. -/
theorem im_schwarzChristoffelBoundary_first_lt (a e : Fin (n + 1) → ℝ)
    (z₀ : UpperHalfPlane) (ha : StrictMono a) (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0)
    (hsum : ∑ k, e k = -2) {x : ℝ} (hx : x ∈ Ioo (a 0) (a (Fin.last n))) :
    (schwarzChristoffelBoundary a e z₀ (a 0)).im <
      (schwarzChristoffelBoundary a e z₀ x).im := by
  have hfinite := lt_sum_filter_eq_apply_of_injective ha.injective fun k ↦ (he k).1
  have hn : 2 ≤ n := by
    by_contra! hn
    interval_cases n
    · have hsum' : e 0 = -2 := by simpa using hsum
      linarith [(he 0).1]
    · have hsum' : e 0 + e 1 = -2 := by simpa [Fin.sum_univ_succ] using hsum
      linarith [(he 0).1, (he 1).1]
  have hn' : n ≠ 0 := by omega
  obtain ⟨i, hxi⟩ := exists_mem_Icc_castSucc_succ a hn'
    ⟨hx.1.le, hx.2.le⟩
  have hfree : ∀ k, e k ≠ 0 → a k ∉ Ioo (a i.castSucc) (a i.succ) :=
    fun k _ ↦ notMem_Ioo_castSucc_succ a ha.monotone i k
  have hmem : schwarzChristoffelBoundary a e z₀ x ∈
      segment ℝ (schwarzChristoffelVertex a e z₀ i.castSucc)
        (schwarzChristoffelVertex a e z₀ i.succ) := by
    rw [← schwarzChristoffelBoundary_image_Icc_prevertex a e z₀
      (ha.monotone i.castSucc_le_succ) hfree (hfinite _) (hfinite _)]
    exact ⟨x, hxi, rfl⟩
  rw [schwarzChristoffelBoundary_apply_prevertex a e z₀ 0]
  by_contra! hle
  have hinj := schwarzChristoffelBoundary_injOn_Icc a e z₀ hfree (hfinite _) (hfinite _)
  by_cases hi : i.castSucc = 0
  · have hisucc : i.succ ≠ Fin.last n := by
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_zero] at hi
      rw [Ne, Fin.ext_iff, Fin.val_succ, Fin.val_last]
      omega
    have heq := eq_of_mem_segment_schwarzChristoffelVertex_of_im_le a e z₀ ha he hsum _
      (Fin.succ_ne_zero i) hisucc hmem hle
    rw [← schwarzChristoffelBoundary_apply_prevertex a e z₀ _] at heq
    have hxeq := hinj hxi ⟨le_rfl, (ha i.castSucc_lt_succ).le⟩ heq
    rw [hi] at hxeq
    exact hx.1.ne' hxeq
  · have heq := eq_of_mem_segment_schwarzChristoffelVertex_of_im_le a e z₀ ha he hsum _
      hi (Fin.castSucc_lt_last i).ne (by rwa [segment_symm] at hmem) hle
    by_cases hiend : i.succ = Fin.last n
    · rw [← schwarzChristoffelBoundary_apply_prevertex a e z₀ _] at heq
      have hxeq := hinj hxi ⟨(ha i.castSucc_lt_succ).le, le_rfl⟩ heq
      rw [hiend] at hxeq
      exact hx.2.ne hxeq
    · have hlt := im_schwarzChristoffelVertex_zero_lt a e z₀ ha he hsum
        (Fin.succ_ne_zero i) hiend
      rw [← heq] at hlt
      exact hle.not_gt hlt

/-- The bounded open arc lies strictly above the line through the vertex at infinity. -/
theorem im_schwarzChristoffelVertexAtInfinity_lt_im_boundary
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : StrictMono a)
    (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0) (hsum : ∑ k, e k = -2) {x : ℝ}
    (hx : x ∈ Ioo (a 0) (a (Fin.last n))) :
    (schwarzChristoffelVertexAtInfinity a e z₀).im < (schwarzChristoffelBoundary a e z₀ x).im := by
  rw [(Complex.lt_def.mp (schwarzChristoffelVertexAtInfinity_lt_boundary_of_le_first a e z₀ ha
    (he 0).1 hsum le_rfl)).2]
  exact im_schwarzChristoffelBoundary_first_lt a e z₀ ha he hsum hx

/-- The boundary never meets the vertex at infinity at a finite parameter. -/
theorem schwarzChristoffelBoundary_ne_vertexAtInfinity
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : StrictMono a)
    (he : ∀ k, e k ∈ Ioo (-1 : ℝ) 0) (hsum : ∑ k, e k = -2) (x : ℝ) :
    schwarzChristoffelBoundary a e z₀ x ≠ schwarzChristoffelVertexAtInfinity a e z₀ := by
  by_cases hx₀ : x ≤ a 0
  · exact (schwarzChristoffelVertexAtInfinity_lt_boundary_of_le_first a e z₀ ha
      (he 0).1 hsum hx₀).ne'
  by_cases hxn : a (Fin.last n) ≤ x
  · exact (schwarzChristoffelBoundary_lt_vertexAtInfinity_of_last_le a e z₀ ha
      (he (Fin.last n)).1 (by rw [hsum]; norm_num) hxn).ne
  · intro h
    have hi := im_schwarzChristoffelVertexAtInfinity_lt_im_boundary a e z₀ ha he hsum
      ⟨lt_of_not_ge hx₀, lt_of_not_ge hxn⟩
    rw [h] at hi
    exact hi.false

/-- Under the closing-side hypotheses, the unbounded piece of the boundary leaving the last bounded
vertex points along the positive real axis. -/
lemma schwarzChristoffelVertexAtInfinity_sub_vertex_last_eq_norm
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : StrictMono a) (he : ∀ k, -1 < e k)
    (hsum : ∑ k, e k = -2) :
    schwarzChristoffelVertexAtInfinity a e z₀ - schwarzChristoffelVertex a e z₀ (Fin.last n) =
      (‖schwarzChristoffelVertexAtInfinity a e z₀ -
        schwarzChristoffelVertex a e z₀ (Fin.last n)‖ : ℂ) :=
  Complex.eq_coe_norm_of_nonneg <| sub_nonneg.mpr
    (schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero a e z₀ ha.monotone
      (lt_sum_filter_eq_apply_of_injective ha.injective he _)
      (lt_sum_filter_eq_apply_of_injective ha.injective he _) hsum).1.le

/-- Under the closing-side hypotheses, the unbounded piece of the boundary arriving at the first
bounded vertex points along the positive real axis. -/
lemma schwarzChristoffelVertex_zero_sub_vertexAtInfinity_eq_norm
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : StrictMono a) (he : ∀ k, -1 < e k)
    (hsum : ∑ k, e k = -2) :
    schwarzChristoffelVertex a e z₀ 0 - schwarzChristoffelVertexAtInfinity a e z₀ =
      (‖schwarzChristoffelVertex a e z₀ 0 - schwarzChristoffelVertexAtInfinity a e z₀‖ : ℂ) :=
  Complex.eq_coe_norm_of_nonneg <| sub_nonneg.mpr
    (schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero a e z₀ ha.monotone
      (lt_sum_filter_eq_apply_of_injective ha.injective he _)
      (lt_sum_filter_eq_apply_of_injective ha.injective he _) hsum).2.le

/-- Both pieces incident to infinity point along the positive real axis when the total exponent
is `-2`, so their sum, rotated by `-θ` with `θ ∈ (-π, 0)`, has strictly positive height. -/
lemma im_exp_neg_mul_schwarzChristoffelVertex_zero_sub_last_pos
    (a e : Fin (n + 1) → ℝ) (z₀ : UpperHalfPlane) (ha : StrictMono a) (he : ∀ k, -1 < e k)
    (hsum : ∑ k, e k = -2) (θ : ℝ) (hθ₀ : θ < 0) (hθπ : -Real.pi < θ) :
    0 < (Complex.exp (-θ * Complex.I) *
      (schwarzChristoffelVertex a e z₀ 0 - schwarzChristoffelVertex a e z₀ (Fin.last n))).im := by
  have hlt := schwarzChristoffelVertex_last_lt_vertexAtInfinity_lt_vertex_zero a e z₀ ha.monotone
      (lt_sum_filter_eq_apply_of_injective ha.injective he _)
      (lt_sum_filter_eq_apply_of_injective ha.injective he _) hsum
  rw [← sub_add_sub_cancel (schwarzChristoffelVertex a e z₀ 0)
    (schwarzChristoffelVertexAtInfinity a e z₀) (schwarzChristoffelVertex a e z₀ (Fin.last n)),
    schwarzChristoffelVertex_zero_sub_vertexAtInfinity_eq_norm a e z₀ ha he hsum,
    schwarzChristoffelVertexAtInfinity_sub_vertex_last_eq_norm a e z₀ ha he hsum, mul_add,
    Complex.add_im,
    ← Complex.ofReal_neg θ]
  simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rw [← mul_add, mul_comm]
  exact mul_pos
    (add_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hlt.2.ne'))
      (norm_pos_iff.mpr (sub_ne_zero.mpr hlt.1.ne')))
    (Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hθ₀) (by linarith))

end TauCeti
