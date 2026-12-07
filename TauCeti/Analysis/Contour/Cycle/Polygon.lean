/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
public import TauCeti.Analysis.Green.Polygonal.Geometry
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds
import TauCeti.Analysis.Green.Polygonal.Fan
import TauCeti.GroupTheory.Perm.Cycle.Enumeration

/-!
# Polygons and balanced families of segments as contour cycles

A polygon `poly : Polygon ℂ n` with `n ≠ 0` vertices is a cyclic list of points of the plane. Its
edges, traversed in order, form a closed polygonal curve: on `[k, k + 1]` it runs along the edge
from vertex `k` to vertex `k + 1`, the last edge returning to vertex `0`. This file packages that
curve as a one-generator contour cycle and computes its invariants edge by edge: its trace is the
boundary of the polygon, and its cycle integral and its winding numbers are the sums over the
edges of the corresponding segment quantities.

More generally, a finite family of oriented segments in which every point ends as many segments
as it starts assembles into a contour cycle. Choosing at each point a matching of the segments
ending there with those starting there gives a permutation of the segments, and each of its
orbits is a closed polygon. The sum of these polygon cycles has the sum of the segment integrals
and segment winding numbers as its integrals and winding numbers. This is how the boundary edges
of a union of grid squares around a compact set, left after the cancellation of shared edges,
become a contour cycle.

## Main definitions

* `Polygon.contourCurve poly`: the closed polygonal curve of `poly` on `[0, n]`, given by the
  boundary parametrization `Polygon.boundaryParam`.
* `Polygon.contourCycle poly`: the corresponding one-generator contour cycle.

## Main results

* `Polygon.trace_contourCycle`: the trace is the boundary of the polygon.
* `Polygon.integral_contourCycle_eq_integral_boundaryParam`: the cycle integral of any function
  equals the raw contour integral along `Polygon.boundaryParam` over `[0, n]`.
* `Polygon.integral_contourCycle`: the integral of a function continuous on the boundary is the
  sum of its integrals along the edges.
* `Polygon.windingNumber_contourCycle`: off the boundary, the winding number is the sum of the
  winding numbers of the edges.
* `Polygon.windingNumber_contourCycle_eq_one_of_forall_triangleDet_pos`,
  `Polygon.windingNumber_contourCycle_eq_neg_one_of_forall_triangleDet_neg`: a quadrilateral winds
  once, positively or negatively, around a point strictly on the same side of each of its edges.
* `TauCeti.Contour.Cycle.exists_windingNumber_integral_eq_sum_segments`: a balanced finite family
  of oriented segments is a contour cycle, with the sums of the segment winding numbers and
  segment integrals as its winding numbers and integrals.
* `TauCeti.Contour.Cycle.integral_eq_sum_segments_complex`: lowers the universe level of a
  segment-sum integration formula from `Type u`-valued continuous functions to `ℂ`-valued ones.

## References

* W. Rudin, *Real and Complex Analysis*, third edition, Theorem 13.5.
* J. B. Conway, *Functions of One Complex Variable I*, second edition, Proposition VIII.1.1.
-/

public section

noncomputable section

open Set MeasureTheory Function Fin.NatCast

open scoped Finset

universe u

namespace TauCeti.Contour

variable {n : ℕ} [NeZero n] (poly : Polygon ℂ n)

/-- The boundary parametrization reaches the end point of edge `i` at time `i + 1`. -/
private theorem boundaryParam_natCast_add_one (i : Fin n) :
    poly.boundaryParam ((i : ℕ) + 1) = poly (finRotate n i) := by
  simpa [Polygon.edgePath] using poly.boundaryParam_natCast_add i (s := 1) ⟨zero_le_one, le_rfl⟩

/-- On each cell `[i, i + 1]` the boundary parametrization is the affine interpolation of its
values at the end points, in the form used by polygonal curves. -/
private theorem boundaryParam_eq_of_mem_cell (i : Fin n) (t : ℝ)
    (ht : t ∈ Icc (((i.castSucc : Fin (n + 1)) : ℕ) : ℝ) ((i.succ : Fin (n + 1)) : ℕ)) :
    poly.boundaryParam t = poly.boundaryParam (i.castSucc : Fin (n + 1)) +
      ((t - (i.castSucc : Fin (n + 1))) /
        ((i.succ : Fin (n + 1)) - (i.castSucc : Fin (n + 1)))) •
        (poly.boundaryParam (i.succ : Fin (n + 1)) -
          poly.boundaryParam (i.castSucc : Fin (n + 1))) := by
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ] at ht ⊢
  rw [← add_sub_cancel ((i : ℕ) : ℝ) t,
    poly.boundaryParam_natCast_add i ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    poly.boundaryParam_natCast, boundaryParam_natCast_add_one]
  simp [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]

/-- On the cell `[i, i + 1]` the boundary parametrization runs along edge `i`. -/
private theorem boundaryParam_eq_edgePath_sub (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc ((i : ℕ) : ℝ) ((i : ℕ) + 1)) :
    poly.boundaryParam t = poly.edgePath ℝ i (t - (i : ℕ)) := by
  rw [← poly.boundaryParam_natCast_add i ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    add_sub_cancel]

/-- On the open cell `(i, i + 1)` the boundary parametrization has the edge vector of edge `i`
as its derivative. -/
private theorem hasDerivAt_boundaryParam (i : Fin n) {t : ℝ}
    (ht : t ∈ Ioo ((i : ℕ) : ℝ) ((i : ℕ) + 1)) :
    HasDerivAt poly.boundaryParam (poly (finRotate n i) - poly i) t := by
  have hderiv : HasDerivAt (fun u : ℝ ↦ (u - (i : ℕ)) • (poly (finRotate n i) - poly i) + poly i)
      (poly (finRotate n i) - poly i) t := by
    simpa using (((hasDerivAt_id t).sub_const ((i : ℕ) : ℝ)).smul_const
      (poly (finRotate n i) - poly i)).add_const (poly i)
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
  rw [boundaryParam_eq_edgePath_sub poly i hu, Polygon.edgePath, AffineMap.lineMap_apply_module']

/-- The boundary parametrization is polygonal on `[0, n]`, with the integers as vertices. -/
theorem _root_.Polygon.isPolygonalOnInterval_boundaryParam :
    IsPolygonalOnInterval poly.boundaryParam 0 n :=
  ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), fun j ↦ ((j : ℕ) : ℝ), fun _ _ hjk ↦ Nat.cast_lt.2 hjk,
    by simp, by simp, boundaryParam_eq_of_mem_cell poly⟩

/-- The image of the parameter interval under the boundary parametrization is the boundary of the
polygon. -/
theorem _root_.Polygon.image_boundaryParam :
    poly.boundaryParam '' uIcc 0 n = poly.boundary ℝ := by
  refine ((image_subset_range _ _).trans poly.range_boundaryParam.subset).antisymm fun z hz ↦ ?_
  obtain ⟨t, ht, rfl⟩ := poly.exists_mem_Ico_boundaryParam_eq hz
  rw [uIcc_of_le (Nat.cast_nonneg n)]
  exact mem_image_of_mem _ (Ico_subset_Icc_self ht)

/-- The closed polygonal curve of a polygon `poly` with `n ≠ 0` vertices, on the parameter
interval `[0, n]`: on `[k, k + 1]` it runs along the edge from vertex `k` to vertex `k + 1`, and
the last edge returns to vertex `0`. It is the boundary parametrization `poly.boundaryParam`
restricted to `[0, n]`. -/
def _root_.Polygon.contourCurve : AbsolutelyContinuousClosedCurve :=
  AbsolutelyContinuousClosedCurve.of poly.boundaryParam
    poly.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
    (by simpa using (poly.periodic_boundaryParam 0).symm)

/-- The polygonal curve of a polygon is its boundary parametrization, bundled on `[0, n]`. -/
theorem _root_.Polygon.contourCurve_def :
    poly.contourCurve = AbsolutelyContinuousClosedCurve.of poly.boundaryParam
      poly.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
      (by simpa using (poly.periodic_boundaryParam 0).symm) := (rfl)

/-- The polygonal curve starts at the parameter `0`. -/
@[simp]
theorem _root_.Polygon.contourCurve_a : poly.contourCurve.a = 0 := by
  rw [Polygon.contourCurve, AbsolutelyContinuousClosedCurve.of_a]

/-- The polygonal curve ends at the parameter `n`. -/
@[simp]
theorem _root_.Polygon.contourCurve_b : poly.contourCurve.b = n := by
  rw [Polygon.contourCurve, AbsolutelyContinuousClosedCurve.of_b]

/-- On `[0, n]` the polygonal curve is the boundary parametrization of the polygon. -/
theorem _root_.Polygon.contourCurve_apply {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) :
    poly.contourCurve t = poly.boundaryParam t := by
  rw [Polygon.contourCurve, AbsolutelyContinuousClosedCurve.of_apply _ _ _
    (by rwa [uIcc_of_le (Nat.cast_nonneg n)])]

/-- The closed polygonal curve of a polygon `poly` with `n ≠ 0` vertices, as a one-generator
contour cycle. -/
def _root_.Polygon.contourCycle : Cycle :=
  FreeAddCommGroup.of poly.contourCurve

/-- The cycle of a polygon is the single generator given by its polygonal curve. -/
theorem _root_.Polygon.contourCycle_def :
    poly.contourCycle = FreeAddCommGroup.of poly.contourCurve := (rfl)

/-- The trace of the cycle of a polygon is the boundary of the polygon. -/
@[simp]
theorem _root_.Polygon.trace_contourCycle : Cycle.trace poly.contourCycle = poly.boundary ℝ := by
  rw [Polygon.contourCycle, Polygon.contourCurve, Cycle.trace_of_raw, Polygon.image_boundaryParam]

/-- Integrating over the contour cycle of a polygon equals the raw contour integral along its
boundary parametrization on `[0, n]`. -/
theorem _root_.Polygon.integral_contourCycle_eq_integral_boundaryParam {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : ℂ → E) :
    Cycle.integral f poly.contourCycle =
      ∫ t in (0 : ℝ)..n, deriv poly.boundaryParam t • f (poly.boundaryParam t) := by
  rw [Polygon.contourCycle, Polygon.contourCurve, Cycle.integral_of_raw]

/-- **The integral over a polygon** of a function continuous on its boundary is the sum over the
edges `[v, w]` of `(w - v) • ∫ t in 0..1, f (v + t (w - v))`. -/
theorem _root_.Polygon.integral_contourCycle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} (hf : ContinuousOn f (poly.boundary ℝ)) :
    Cycle.integral f poly.contourCycle =
      ∑ i, (poly (finRotate n i) - poly i) • ∫ t in (0 : ℝ)..1, f (poly.edgePath ℝ i t) := by
  have hγ := poly.isPolygonalOnInterval_boundaryParam.absolutelyContinuousOnInterval
  have hint := hγ.intervalIntegrable_deriv_smul_comp_of_mapsTo hf
    (mapsTo_iff_image_subset.2 poly.image_boundaryParam.subset)
  rw [poly.integral_contourCycle_eq_integral_boundaryParam]
  -- Split the integral over `[0, n]` into the integrals over the cells `[i, i + 1]`.
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
    (n := n) (μ := volume) (f := fun t ↦ deriv poly.boundaryParam t • f (poly.boundaryParam t))
    fun k hk ↦ hint.mono_set (uIcc_subset_uIcc
      (by rw [uIcc_of_le (Nat.cast_nonneg n)]; exact ⟨Nat.cast_nonneg k, by exact_mod_cast hk.le⟩)
      (by rw [uIcc_of_le (Nat.cast_nonneg n)]
          exact ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩))
  simp only [Nat.cast_zero] at hsplit
  rw [← hsplit, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- On the open cell, the curve is the affine edge `i`, with constant derivative.
  rw [Nat.cast_succ, intervalIntegral.integral_congr_uIoo (g := fun t ↦
    (poly (finRotate n i) - poly i) • f (poly.edgePath ℝ i (t - (i : ℕ)))) fun t ht ↦ ?_,
    intervalIntegral.integral_smul,
    intervalIntegral.integral_comp_sub_right (fun t ↦ f (poly.edgePath ℝ i t)), sub_self,
    add_sub_cancel_left]
  rw [uIoo_of_le (by linarith)] at ht
  simp only
  rw [(hasDerivAt_boundaryParam poly i ht).deriv,
    boundaryParam_eq_edgePath_sub poly i (Ioo_subset_Icc_self ht)]

/-- **The winding number of a polygon** about a point off its boundary is the sum of the winding
numbers of its edges. -/
theorem _root_.Polygon.windingNumber_contourCycle {z : ℂ} (hz : z ∉ poly.boundary ℝ) :
    Cycle.windingNumber z poly.contourCycle = ∑ i, windingNumber (poly.edgePath ℝ i) 0 1 z := by
  rw [Polygon.contourCycle, Polygon.contourCurve, Cycle.windingNumber_of_raw]
  rw [TauCeti.Green.windingNumber_eq_sum_polygon_segments
    (s := fun j : Fin (n + 1) ↦ ((j : ℕ) : ℝ)) (fun _ _ hjk ↦ Nat.cast_lt.2 hjk)
    (by simp) (by simp) (boundaryParam_eq_of_mem_cell poly) (by rwa [Polygon.image_boundaryParam])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_succ]
  rw [poly.boundaryParam_natCast, boundaryParam_natCast_add_one]
  congr 1
  ext t
  simp [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]

omit [NeZero n] in
/-- An edge path of a polygon is the segment parametrization from one vertex to the next. -/
private theorem edgePath_eq_segment (i : Fin n) :
    ⇑(poly.edgePath ℝ i) = fun t : ℝ ↦ poly i + t • (poly (finRotate n i) - poly i) := by
  funext t
  rw [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]

omit [NeZero n] in
/-- A point off the line of every edge lies off the boundary of the polygon. -/
private theorem notMem_boundary_of_forall_triangleDet_ne_zero {z : ℂ}
    (h : ∀ i, Green.triangleDet (poly i) (poly (finRotate n i)) z ≠ 0) :
    z ∉ poly.boundary ℝ := by
  simp only [Polygon.mem_boundary_iff, edgePath_eq_segment]
  rintro ⟨i, t, -, rfl⟩
  refine h i ?_
  simp only [Green.triangleDet_def, add_sub_cancel_left, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  ring

/-- Off the boundary, the winding number of a polygon is an integer, and its real part is the sum
of the real parts of the winding numbers of the edges. -/
private theorem exists_int_windingNumber_contourCycle {z : ℂ} (hz : z ∉ poly.boundary ℝ) :
    ∃ m : ℤ, Cycle.windingNumber z poly.contourCycle = m ∧
      (m : ℝ) = ∑ i, (windingNumber (poly.edgePath ℝ i) 0 1 z).re := by
  obtain ⟨m, hm⟩ := Cycle.exists_int_windingNumber_of_not_mem_trace poly.contourCycle
    (by rwa [Polygon.trace_contourCycle])
  refine ⟨m, hm, ?_⟩
  rw [← Complex.intCast_re, ← hm, poly.windingNumber_contourCycle hz, Complex.re_sum]

/-- **A quadrilateral winds once around a point strictly to the left of each of its edges.** -/
theorem _root_.Polygon.windingNumber_contourCycle_eq_one_of_forall_triangleDet_pos
    (quad : Polygon ℂ 4) {z : ℂ}
    (h : ∀ i, 0 < Green.triangleDet (quad i) (quad (finRotate 4 i)) z) :
    Cycle.windingNumber z quad.contourCycle = 1 := by
  -- Each edge contributes a real part in `(0, 1/2)`.
  have hedge (i : Fin 4) : (windingNumber (quad.edgePath ℝ i) 0 1 z).re ∈ Ioo 0 (1 / 2) := by
    rw [edgePath_eq_segment]
    exact windingNumber_segment_re_mem_Ioo (Green.im_div_sub_pos_of_triangleDet_pos (h i))
  -- The winding number is an integer in `(0, 2)`.
  obtain ⟨m, hm, hre⟩ := exists_int_windingNumber_contourCycle quad
    (notMem_boundary_of_forall_triangleDet_ne_zero quad fun i ↦ (h i).ne')
  rw [Fin.sum_univ_four] at hre
  have hpos : (0 : ℤ) < m := by
    have : (0 : ℝ) < m := by linarith [(hedge 0).1, (hedge 1).1, (hedge 2).1, (hedge 3).1]
    exact_mod_cast this
  have hlt : m < 2 := by
    have : (m : ℝ) < 2 := by linarith [(hedge 0).2, (hedge 1).2, (hedge 2).2, (hedge 3).2]
    exact_mod_cast this
  rw [hm, show m = 1 by omega, Int.cast_one]

/-- **A quadrilateral winds once negatively around a point strictly to the right of each of its
edges.** -/
theorem _root_.Polygon.windingNumber_contourCycle_eq_neg_one_of_forall_triangleDet_neg
    (quad : Polygon ℂ 4) {z : ℂ}
    (h : ∀ i, Green.triangleDet (quad i) (quad (finRotate 4 i)) z < 0) :
    Cycle.windingNumber z quad.contourCycle = -1 := by
  -- Each edge contributes a real part in `(-1/2, 0)`.
  have hedge (i : Fin 4) :
      (windingNumber (quad.edgePath ℝ i) 0 1 z).re ∈ Ioo (-(1 / 2)) 0 := by
    have hv : quad (finRotate 4 i) - quad i ≠ 0 := fun hv ↦ by
      have := h i
      rw [Green.triangleDet_def, hv] at this
      simp at this
    rw [edgePath_eq_segment]
    refine windingNumber_segment_re_mem_Ioo_of_im_neg ?_
    rw [Green.im_div_sub_eq_triangleDet]
    exact div_neg_of_neg_of_pos (h i) (Complex.normSq_pos.2 hv)
  -- The winding number is an integer in `(-2, 0)`.
  obtain ⟨m, hm, hre⟩ := exists_int_windingNumber_contourCycle quad
    (notMem_boundary_of_forall_triangleDet_ne_zero quad fun i ↦ (h i).ne)
  rw [Fin.sum_univ_four] at hre
  have hneg : m < 0 := by
    have : (m : ℝ) < 0 := by linarith [(hedge 0).2, (hedge 1).2, (hedge 2).2, (hedge 3).2]
    exact_mod_cast this
  have hgt : (-2 : ℤ) < m := by
    have : (-2 : ℝ) < m := by linarith [(hedge 0).1, (hedge 1).1, (hedge 2).1, (hedge 3).1]
    exact_mod_cast this
  rw [hm, show m = -1 by omega, Int.cast_neg, Int.cast_one]

namespace Cycle

/-- **The cycle of a balanced family of segments.** Let `E` be a finite set of oriented segments,
the pair `e` standing for the segment from `e.1` to `e.2`, such that every point ends as many
segments of `E` as it starts. Then the segments of `E` assemble into a contour cycle: its trace
lies in the union of the segments, its winding number about every point off that union is the sum
of the winding numbers of the segments, and its integral of every function continuous on that
union is the sum of the integrals along the segments. -/
theorem exists_windingNumber_integral_eq_sum_segments {E : Finset (ℂ × ℂ)}
    (hE : ∀ x, #{e ∈ E | e.2 = x} = #{e ∈ E | e.1 = x}) :
    ∃ Γ : Cycle, trace Γ ⊆ ⋃ e ∈ E, segment ℝ e.1 e.2 ∧
      (∀ z ∉ ⋃ e ∈ E, segment ℝ e.1 e.2, windingNumber z Γ =
        ∑ e ∈ E, Contour.windingNumber (AffineMap.lineMap (k := ℝ) e.1 e.2) 0 1 z) ∧
      ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F},
        ContinuousOn f (⋃ e ∈ E, segment ℝ e.1 e.2) → integral f Γ =
          ∑ e ∈ E, (e.2 - e.1) • ∫ t in (0 : ℝ)..1, f (AffineMap.lineMap e.1 e.2 t) := by
  classical
  -- Pair the segments ending at each point with those starting there: this gives a permutation
  -- `σ` of the segments such that `σ e` starts where `e` ends.
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm E, ∀ e, (σ e : ℂ × ℂ).1 = (e : ℂ × ℂ).2 := by
    have hcard (p : ℂ × ℂ → Prop) [DecidablePred p] :
        Fintype.card {e : E // p e} = #{e ∈ E | p e} := by
      simp [Fintype.card_subtype, Finset.filter_attach]
    have hfib (x : ℂ) : {e : E // (e : ℂ × ℂ).2 = x} ≃ {e : E // (e : ℂ × ℂ).1 = x} :=
      Fintype.equivOfCardEq (by rw [hcard (fun e ↦ e.2 = x), hcard (fun e ↦ e.1 = x), hE x])
    exact ⟨Equiv.ofFiberEquiv hfib, fun e ↦ Equiv.ofFiberEquiv_map hfib e⟩
  have hk (e : E) : NeZero (minimalPeriod σ e) :=
    ⟨(minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts e)).ne'⟩
  -- Each orbit of `σ` is a closed walk through consecutive segments: a polygon.
  let P (e : E) : Polygon ℂ (minimalPeriod σ e) := ⟨fun i ↦ ((σ^[i] e : E) : ℂ × ℂ).1⟩
  have hP (e : E) (i : Fin (minimalPeriod σ e)) : P e i = ((σ^[i] e : E) : ℂ × ℂ).1 := rfl
  have hPsucc (e : E) (i : Fin (minimalPeriod σ e)) :
      P e (finRotate _ i) = ((σ^[i] e : E) : ℂ × ℂ).2 := by
    have hval : ((i + 1 : Fin (minimalPeriod σ e)) : ℕ) = ((i : ℕ) + 1) % minimalPeriod σ e := by
      simp [Fin.val_add]
    rw [hP, finRotate_apply, hval, iterate_mod_minimalPeriod_eq, iterate_succ_apply', hσ]
  have hedge (e : E) (i : Fin (minimalPeriod σ e)) : (P e).edgePath ℝ i =
      AffineMap.lineMap ((σ^[i] e : E) : ℂ × ℂ).1 ((σ^[i] e : E) : ℂ × ℂ).2 := by
    rw [Polygon.edgePath, hP, hPsucc]
  have hbd (e : E) : (P e).boundary ℝ ⊆ ⋃ e ∈ E, segment ℝ e.1 e.2 := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [Polygon.edgeSet_eq_image_edgePath, hedge, ← segment_eq_image_lineMap] at hi
    exact mem_biUnion (σ^[i] e).property hi
  -- The cycle is the sum of the polygons of the orbits; sums over the segments are computed orbit
  -- by orbit.
  refine ⟨∑ q : Quotient (Equiv.Perm.SameCycle.setoid σ), (P q.out).contourCycle,
    (trace_sum_subset _ _).trans (iUnion₂_subset fun q _ ↦ ?_), fun z hz ↦ ?_, fun hf ↦ ?_⟩
  · rw [Polygon.trace_contourCycle]
    exact hbd _
  · rw [map_sum, ← Finset.sum_coe_sort E, ← Equiv.Perm.sum_quotient_sameCycle_sum_range σ]
    simp only [Equiv.Perm.coe_pow]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Polygon.windingNumber_contourCycle _ fun h ↦ hz (hbd _ h), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hedge]
  · rw [map_sum, ← Finset.sum_coe_sort E, ← Equiv.Perm.sum_quotient_sameCycle_sum_range σ]
    simp only [Equiv.Perm.coe_pow]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Polygon.integral_contourCycle _ (hf.mono (hbd _)), ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hedge, hPsucc, hP]

/-- Lowering the universe level of the segment-sum integration formula of a cycle to scalar
`ℂ`-valued integrands: if `Γ` integrates every continuous function into a `Type u` complex normed
space as the sum of its segment integrals over `E`, the same formula holds for `ℂ`-valued
functions. -/
theorem integral_eq_sum_segments_complex {E : Finset (ℂ × ℂ)} {Γ : Cycle}
    (hint : ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → F},
      ContinuousOn f (⋃ e ∈ E, segment ℝ e.1 e.2) → integral f Γ =
        ∑ e ∈ E, (e.2 - e.1) • ∫ t in (0 : ℝ)..1, f (AffineMap.lineMap e.1 e.2 t))
    {g : ℂ → ℂ} (hg : ContinuousOn g (⋃ e ∈ E, segment ℝ e.1 e.2)) :
    integral g Γ = ∑ e ∈ E, (e.2 - e.1) • ∫ t in (0 : ℝ)..1, g (AffineMap.lineMap e.1 e.2 t) := by
  let v : PUnit.{u + 1} → ℂ := fun _ ↦ 1
  have h := hint (F := PUnit.{u + 1} → ℂ) (f := fun z ↦ g z • v) (hg.smul continuousOn_const)
  rw [integral_smul_const] at h
  have h0 := congr_fun h PUnit.unit
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply, v] at h0
  rw [h0]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [intervalIntegral.integral_smul_const]
  simp

end Cycle

end TauCeti.Contour
