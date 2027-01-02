/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Width
public import TauCeti.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Euclidean.IntegralGeometry.CauchyPerimeter

/-!
# The Reuleaux triangle

Let `a, b, c` be the vertices of an equilateral triangle with side `r` in a plane. The *Reuleaux
triangle* is the intersection of the three closed discs of radius `r` about the vertices. It has
width `r` in every direction (`widthFunction_reuleauxTriangle`), although it is not a disc
(`reuleauxTriangle_ne_closedBall`). By Barbier's theorem its boundary has length `π r`
(`euclideanHausdorffMeasure_frontier_reuleauxTriangle`). This is the length of the three circular
arcs of radius `r` and angle `π / 3` that bound it, and the perimeter of the disc of diameter `r`.

The width is computed as follows. Up to sign, a unit vector `u` in the plane lies in the angle
of the triangle at one of the vertices, say at `a`. All points of the Reuleaux triangle then lie in
the strip `0 ≤ ⟪x - a, u⟫ ≤ r`, and both values are attained, at `a` and at the point `a + r u` of
the arc opposite to `a`.

## References

* H. L. Resnikoff, *On curves and surfaces of constant width*, arXiv:1504.06733, §2.2.2.
-/

public section

open Bornology MeasureTheory Metric Module Set
open scoped RealInnerProductSpace

namespace TauCeti.Examples.ReuleauxTriangle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b c : E} {r : ℝ}

/-- The intersection of the closed balls of radius `r` about `a`, `b` and `c`. In a plane, if the
three points are at distance `r` from each other, this is the Reuleaux triangle of width `r`. -/
def reuleauxTriangle (a b c : E) (r : ℝ) : Set E :=
  closedBall a r ∩ closedBall b r ∩ closedBall c r

omit [InnerProductSpace ℝ E] in
/-- A point lies in the Reuleaux triangle when its distance to each vertex is at most `r`. -/
@[simp] theorem mem_reuleauxTriangle {x : E} :
    x ∈ reuleauxTriangle a b c r ↔ dist x a ≤ r ∧ dist x b ≤ r ∧ dist x c ≤ r := by
  simp [reuleauxTriangle, and_assoc]

omit [InnerProductSpace ℝ E] in
/-- Rotating the vertices does not change the Reuleaux triangle. -/
private theorem reuleauxTriangle_rotate : reuleauxTriangle b c a r = reuleauxTriangle a b c r := by
  ext x
  simp only [mem_reuleauxTriangle]
  tauto

/-- The Reuleaux triangle is convex. -/
theorem convex_reuleauxTriangle : Convex ℝ (reuleauxTriangle a b c r) :=
  ((convex_closedBall a r).inter (convex_closedBall b r)).inter (convex_closedBall c r)

omit [InnerProductSpace ℝ E] in
/-- The Reuleaux triangle is bounded. -/
theorem isBounded_reuleauxTriangle : IsBounded (reuleauxTriangle a b c r) :=
  isBounded_closedBall.subset fun _ hx ↦ hx.1.1

/-- For two sides `v, w` of length `r` with `‖v - w‖ = r`, the inner product is `r² / 2`. -/
private theorem inner_eq_of_norm_eq {v w : E} (hv : ‖v‖ = r) (hw : ‖w‖ = r) (hvw : ‖v - w‖ = r) :
    ⟪v, w⟫ = r ^ 2 / 2 := by
  have h := norm_sub_sq_real v w
  rw [hv, hw, hvw] at h
  linarith

/-- A point at distance at most `r` from `b`, where `‖b - a‖ = r`, lies on the same side as `b` of
the line through `a` orthogonal to `b - a`. -/
private theorem inner_sub_nonneg_of_dist_le {x : E} (hab : dist a b = r) (hx : dist x b ≤ r) :
    0 ≤ ⟪x - a, b - a⟫ := by
  have h := norm_sub_sq_real (x - a) (b - a)
  rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm b a, dist_comm b a, hab] at h
  have := pow_le_pow_left₀ dist_nonneg hx 2
  nlinarith [sq_nonneg ‖x - a‖]

/-- Let `v, w` be sides of length `r` of an equilateral triangle. If the unit vector
`u = s v + t w` has nonnegative coefficients, then `r u` is at distance at most `r` from `v`. -/
private theorem norm_smul_sub_le {v w u : E} {s t : ℝ} (hr : 0 < r) (hv : ‖v‖ = r) (hw : ‖w‖ = r)
    (hvw : ‖v - w‖ = r) (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : s • v + t • w = u) (hu1 : ‖u‖ = 1) :
    ‖r • u - v‖ ≤ r := by
  have hin := inner_eq_of_norm_eq hv hw hvw
  have huv : ⟪u, v⟫ = r ^ 2 * (s + t / 2) := by
    rw [← hu, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm, hin, hv]
    ring
  have hone : (r * s) ^ 2 + (r * s) * (r * t) + (r * t) ^ 2 = 1 := by
    have h := norm_add_sq_real (s • v) (t • w)
    rw [hu, hu1, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hin, hv, hw,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
    linarith
  have hS : 0 ≤ r * s := by positivity
  have hT : 0 ≤ r * t := by positivity
  -- With `S = r s` and `T = r t`, `(2 S + T)² = 4 - 3 T² ≥ 1` since `T² ≤ 1`.
  have hge : 1 ≤ 2 * (r * s) + r * t := by nlinarith [mul_nonneg hS hT, sq_nonneg (r * s)]
  refine le_of_sq_le_sq ?_ hr.le
  rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, huv, hu1, hv, Real.norm_eq_abs,
    abs_of_pos hr]
  nlinarith [mul_le_mul_of_nonneg_left hge (sq_nonneg r)]

/-- The width of the Reuleaux triangle in the direction of a unit vector in the angle at `a`. -/
private theorem widthFunction_of_nonneg {u : E} {s t : ℝ} (hr : 0 < r) (hab : dist a b = r)
    (hbc : dist b c = r) (hca : dist c a = r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hu : s • (b - a) + t • (c - a) = u) (hu1 : ‖u‖ = 1) :
    widthFunction (reuleauxTriangle a b c r) u = r := by
  have hv : ‖b - a‖ = r := by rw [← dist_eq_norm, dist_comm, hab]
  have hw : ‖c - a‖ = r := by rw [← dist_eq_norm, hca]
  have hvw : ‖b - a - (c - a)‖ = r := by rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hbc]
  have hbdd (v : E) := (isBounded_reuleauxTriangle (a := a) (b := b) (c := c) (r := r)
    |>.image_inner v).bddAbove
  have ha : a ∈ reuleauxTriangle a b c r :=
    mem_reuleauxTriangle.2 ⟨by simp [hr.le], hab.le, by rw [dist_comm, hca]⟩
  have hau : a + r • u ∈ reuleauxTriangle a b c r := by
    refine mem_reuleauxTriangle.2 ⟨by simp [norm_smul, hu1, abs_of_pos hr], ?_, ?_⟩
    · rw [dist_eq_norm, show a + r • u - b = r • u - (b - a) by abel]
      exact norm_smul_sub_le hr hv hw hvw hs ht hu hu1
    · rw [dist_eq_norm, show a + r • u - c = r • u - (c - a) by abel]
      exact norm_smul_sub_le hr hw hv (by rwa [norm_sub_rev]) ht hs (by rwa [add_comm]) hu1
  -- The maximum of `⟪·, u⟫` is attained at `a + r u`, and the minimum at `a`.
  have hmax : realSupportFunction (reuleauxTriangle a b c r) u = ⟪a, u⟫ + r := by
    refine le_antisymm ((realSupportFunction_le_iff ⟨a, ha⟩ (hbdd u)).2 fun x hx ↦ ?_) ?_
    · have h := real_inner_le_norm (x - a) u
      rw [hu1, mul_one, ← dist_eq_norm, inner_sub_left] at h
      linarith [(mem_reuleauxTriangle.1 hx).1]
    · refine le_of_eq_of_le ?_ (le_realSupportFunction hau (hbdd u))
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu1, one_pow, mul_one]
  have hmin : realSupportFunction (reuleauxTriangle a b c r) (-u) = -⟪a, u⟫ := by
    refine le_antisymm ((realSupportFunction_le_iff ⟨a, ha⟩ (hbdd _)).2 fun x hx ↦ ?_)
      ((inner_neg_right a u).symm.trans_le (le_realSupportFunction ha (hbdd _)))
    obtain ⟨-, hxb, hxc⟩ := mem_reuleauxTriangle.1 hx
    have h : 0 ≤ ⟪x - a, u⟫ := by
      rw [← hu, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have := inner_sub_nonneg_of_dist_le hab hxb
      have := inner_sub_nonneg_of_dist_le ((dist_comm a c).trans hca) hxc
      positivity
    rw [inner_sub_left] at h
    rw [inner_neg_right]
    linarith
  rw [widthFunction_def, hmax, hmin]
  ring

/-- In a plane, two sides of an equilateral triangle with side `r > 0` span the plane. -/
private theorem exists_smul_add_smul_eq (hE : finrank ℝ E = 2) {v w : E} (hr : 0 < r)
    (hv : ‖v‖ = r) (hw : ‖w‖ = r) (hvw : ‖v - w‖ = r) (u : E) : ∃ s t : ℝ, s • v + t • w = u := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hin := inner_eq_of_norm_eq hv hw hvw
  have hli : LinearIndependent ℝ ![v, w] := by
    refine LinearIndependent.pair_iff.2 fun s t h ↦ ?_
    have h' := norm_add_sq_real (s • v) (t • w)
    rw [h, norm_zero, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hin, hv,
      hw, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h'
    have h0 : s ^ 2 + s * t + t ^ 2 = 0 := by
      have : r ^ 2 * (s ^ 2 + s * t + t ^ 2) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by positivity)
    constructor <;> nlinarith [sq_nonneg (s + t), sq_nonneg s, sq_nonneg t]
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by simp [hE])
  have hu : u ∈ Submodule.span ℝ {v, w} := by
    rw [← Matrix.range_cons_cons_empty v w ![], hspan]
    exact Submodule.mem_top
  exact Submodule.mem_span_pair.1 hu

/-- **The Reuleaux triangle has constant width.** In a plane, if `a, b, c` are at distance `r` from
each other, the Reuleaux triangle with vertices `a, b, c` has width `r` in every unit direction. -/
theorem widthFunction_reuleauxTriangle (hE : finrank ℝ E = 2) (hab : dist a b = r)
    (hbc : dist b c = r) (hca : dist c a = r) {u : E} (hu : ‖u‖ = 1) :
    widthFunction (reuleauxTriangle a b c r) u = r := by
  obtain rfl | hr := (hab ▸ dist_nonneg : 0 ≤ r).eq_or_lt
  · obtain rfl := dist_eq_zero.1 hab
    obtain rfl := dist_eq_zero.1 hbc
    simp [reuleauxTriangle]
  have hu' : ‖-u‖ = 1 := by rwa [norm_neg]
  obtain ⟨s, t, hst⟩ := exists_smul_add_smul_eq hE hr
    (show ‖b - a‖ = r by rw [← dist_eq_norm, dist_comm, hab])
    (show ‖c - a‖ = r by rw [← dist_eq_norm, hca])
    (show ‖b - a - (c - a)‖ = r by rw [sub_sub_sub_cancel_right, ← dist_eq_norm, hbc]) u
  -- One of `u`, `-u` lies in the angle of the triangle at `a`, at `b` or at `c`.
  have hA {v : E} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : s • (b - a) + t • (c - a) = v)
      (hv1 : ‖v‖ = 1) := widthFunction_of_nonneg hr hab hbc hca hs ht hv hv1
  have hB {v : E} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : s • (c - b) + t • (a - b) = v)
      (hv1 : ‖v‖ = 1) := reuleauxTriangle_rotate (a := a) (b := b) (c := c) (r := r) ▸
    widthFunction_of_nonneg hr hbc hca hab hs ht hv hv1
  have hC {v : E} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hv : s • (a - c) + t • (b - c) = v)
      (hv1 : ‖v‖ = 1) := reuleauxTriangle_rotate (a := c) (b := a) (c := b) (r := r) ▸
    widthFunction_of_nonneg hr hca hab hbc hs ht hv hv1
  rcases le_total 0 s with hs | hs <;> rcases le_total 0 t with ht | ht
  · exact hA hs ht hst hu
  · rcases le_total 0 (s + t) with h | h
    · rw [← widthFunction_neg]
      exact hB (neg_nonneg.2 ht) h (by rw [← hst]; module) hu'
    · exact hC (neg_nonneg.2 h) hs (by rw [← hst]; module) hu
  · rcases le_total 0 (s + t) with h | h
    · rw [← widthFunction_neg]
      exact hC h (neg_nonneg.2 hs) (by rw [← hst]; module) hu'
    · exact hB ht (neg_nonneg.2 h) (by rw [← hst]; module) hu
  · rw [← widthFunction_neg]
    exact hA (neg_nonneg.2 hs) (neg_nonneg.2 ht) (by rw [← hst]; module) hu'

/-- **The perimeter of the Reuleaux triangle.** In a plane, if `a, b, c` are at distance `r` from
each other, the boundary of the Reuleaux triangle with vertices `a, b, c` has length `π r`, like the
circle of diameter `r`. -/
theorem euclideanHausdorffMeasure_frontier_reuleauxTriangle [MeasurableSpace E] [BorelSpace E]
    (hE : finrank ℝ E = 2) (hab : dist a b = r) (hbc : dist b c = r) (hca : dist c a = r) :
    μHE[1] (frontier (reuleauxTriangle a b c r)) = ENNReal.ofReal (Real.pi * r) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  exact convex_reuleauxTriangle.euclideanHausdorffMeasure_frontier_of_widthFunction_eq hE
    isBounded_reuleauxTriangle fun u hu ↦
      widthFunction_reuleauxTriangle hE hab hbc hca (mem_sphere_zero_iff_norm.1 hu)

/-- A Reuleaux triangle with distinct vertices is not a ball, so constant width does not
characterize the disc. -/
theorem reuleauxTriangle_ne_closedBall (hr : 0 < r) (hab : dist a b = r) (hbc : dist b c = r)
    (hca : dist c a = r) (x : E) (ρ : ℝ) : reuleauxTriangle a b c r ≠ closedBall x ρ := by
  intro h
  have hac : dist a c = r := (dist_comm a c).trans hca
  have : Nontrivial E := ⟨a, b, dist_pos.1 (hab ▸ hr)⟩
  have ha : dist a x ≤ ρ := mem_closedBall.1 <| h ▸ mem_reuleauxTriangle.2
    ⟨by simp [hr.le], hab.le, hac.le⟩
  have hb : dist b x ≤ ρ := mem_closedBall.1 <| h ▸ mem_reuleauxTriangle.2
    ⟨by rw [dist_comm, hab], by simp [hr.le], hbc.le⟩
  have hc : dist c x ≤ ρ := mem_closedBall.1 <| h ▸ mem_reuleauxTriangle.2
    ⟨hca.le, by rw [dist_comm, hbc], by simp [hr.le]⟩
  have hρ : 0 ≤ ρ := dist_nonneg.trans ha
  -- The ball lies in the balls of radius `r` about `a` and `b`, so its radius is at most `r / 2`.
  have hxa : ρ + dist x a ≤ r := (closedBall_subset_closedBall_iff hρ).1 fun y hy ↦ by
    rw [← h] at hy; exact hy.1.1
  have hxb : ρ + dist x b ≤ r := (closedBall_subset_closedBall_iff hρ).1 fun y hy ↦ by
    rw [← h] at hy; exact hy.1.2
  have htri := dist_triangle_left a b x
  have hρr : ρ ≤ r / 2 := by linarith
  -- Hence `x` is the midpoint of `[a, b]` and of `[a, c]`.
  have hmid {y z : E} (hyz : dist y z = r) (hy : dist y x ≤ ρ) (hz : dist z x ≤ ρ) :
      x = midpoint ℝ y z :=
    eq_midpoint_of_dist_eq_half (by linarith [dist_triangle_right y z x, hρr])
      (by linarith [dist_triangle_right y z x, dist_comm x z, hρr])
  have hbc' : b = c := by
    have := (hmid hab ha hb).symm.trans (hmid hac ha hc)
    simpa [midpoint_eq_smul_add] using this
  exact hr.ne' (by rw [← hbc, hbc', dist_self])

end TauCeti.Examples.ReuleauxTriangle
