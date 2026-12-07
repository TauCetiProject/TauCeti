/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Period.Parallelogram.Basic
public import TauCeti.Analysis.Contour.Cycle.Polygon
public import TauCeti.Analysis.Contour.Residue.Basic
import TauCeti.Algebra.Module.ZLattice.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Segment.Bounds
import TauCeti.Analysis.Green.Polygonal.Geometry
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# The boundary of a period parallelogram as a contour

For a period pair `L = (ω₁, ω₂)` and a corner `a`, the closed polygon
`PeriodPair.parallelogramPolygon L a` runs through the corners `a`, `a + ω₁`, `a + ω₁ + ω₂`,
`a + ω₂` of the period parallelogram `L.periodParallelogram a`. Its boundary is the topological
frontier of the parallelogram, and its contour cycle is the contour along which the residue
theorem is applied to elliptic functions (Whittaker–Watson, *A Course of Modern Analysis*,
§20.12; Lang, *Elliptic Functions*, Chapter 1, §1; Freitag–Busam, *Complex Analysis*, V.1).

The cycle winds once around every interior point of the parallelogram, positively when
`Im(ω₂ / ω₁) > 0` and negatively otherwise, and not at all around points outside its closure. The
integrals along opposite edges cancel for a function with `ω₁` and `ω₂` as periods, so such a
function, if continuous on the boundary, has contour integral `0`. Combined with the residue
theorem for null-homologous cycles, this is the computation behind Liouville's second theorem.

The interior winding number is computed edge by edge, adapting the argument of
`TauCeti.Contour.windingNumber_rectBoundary_eq_one` for rectangles: each edge sees an interior
point on the same side, so contributes a winding number of real part in `(0, 1/2)` or in
`(-1/2, 0)`, and the only integers in `(0, 2)` and `(-2, 0)` are `1` and `-1`.

## Main definitions

* `PeriodPair.parallelogramPolygon L a`: the polygon with vertices `a`, `a + ω₁`, `a + ω₁ + ω₂`,
  `a + ω₂`.

## Main results

* `PeriodPair.interior_periodParallelogram`, `PeriodPair.closure_periodParallelogram`: the
  interior and the closure of the parallelogram, in the coordinates of the basis `(ω₁, ω₂)`.
* `PeriodPair.boundary_parallelogramPolygon`: the boundary of the polygon is the frontier of the
  parallelogram.
* `PeriodPair.windingNumber_parallelogramPolygon_of_mem_interior`: the winding number about an
  interior point is the sign of `Im(ω₂ / ω₁)`.
* `PeriodPair.windingNumber_parallelogramPolygon_of_notMem_closure`: it vanishes outside the
  closure.
* `PeriodPair.integral_parallelogramPolygon_eq_zero`: a function with periods `ω₁` and `ω₂`,
  continuous on the frontier, has contour integral `0`.
* `PeriodPair.integral_parallelogramPolygon_eq_finsum_residue`: the residue theorem on the
  parallelogram, for a function analytic off a discrete set and on the frontier.
* `PeriodPair.exists_frontier_periodParallelogram_subset`: a period parallelogram can be chosen
  whose frontier avoids a given closed discrete set.
-/

public section

noncomputable section

open Set Complex TauCeti.Contour Filter
open scoped Real

namespace PeriodPair

variable (L : PeriodPair)

/-- The boundary of the period parallelogram of `L` with corner `a`, as the polygon with vertices
`a`, `a + ω₁`, `a + ω₁ + ω₂` and `a + ω₂`, in that order. It is counterclockwise exactly when
`Im(ω₂ / ω₁) > 0`. -/
def parallelogramPolygon (a : ℂ) : Polygon ℂ 4 :=
  ⟨![a, a + L.ω₁, a + L.ω₁ + L.ω₂, a + L.ω₂]⟩

/-- The vertices of the parallelogram polygon. -/
@[simp]
theorem parallelogramPolygon_apply (a : ℂ) (i : Fin 4) :
    L.parallelogramPolygon a i = ![a, a + L.ω₁, a + L.ω₁ + L.ω₂, a + L.ω₂] i := (rfl)

/-! ### Coordinates -/

variable {L}

/-- Every complex number is `s ω₁ + t ω₂` for its coordinates `s`, `t`. -/
private theorem eq_basis_repr_mul_add (z : ℂ) :
    z = (L.basis.repr z 0 : ℂ) * L.ω₁ + (L.basis.repr z 1 : ℂ) * L.ω₂ := by
  have h := L.basis.sum_repr z
  rw [Fin.sum_univ_two, L.basis_zero, L.basis_one, Complex.real_smul, Complex.real_smul] at h
  exact h.symm

/-- The coordinates of `z - a`, as a homeomorphism of `ℂ` with `Fin 2 → ℝ`. -/
private def coordHomeomorph (L : PeriodPair) (a : ℂ) : ℂ ≃ₜ (Fin 2 → ℝ) :=
  (Homeomorph.subRight a).trans L.basis.equivFunL.toHomeomorph

private theorem coordHomeomorph_apply (a z : ℂ) (i : Fin 2) :
    coordHomeomorph L a z i = L.basis.repr (z - a) i := by
  simp [coordHomeomorph]

private theorem periodParallelogram_eq_preimage (a : ℂ) :
    L.periodParallelogram a = coordHomeomorph L a ⁻¹' univ.pi fun _ ↦ Ico 0 1 := by
  ext z
  simp [mem_periodParallelogram, coordHomeomorph_apply]

/-- The points whose coordinates relative to `a` lie in `[c, d]` form a compact set. -/
private theorem isCompact_preimage_coordHomeomorph (a : ℂ) (c d : ℝ) :
    IsCompact (coordHomeomorph L a ⁻¹' univ.pi fun _ ↦ Icc c d) :=
  (coordHomeomorph L a).isCompact_preimage.2 (isCompact_univ_pi fun _ ↦ isCompact_Icc)

/-! ### Topology of the period parallelogram -/

variable (L) in
/-- The interior of the period parallelogram consists of the points whose coordinates both lie
in `(0, 1)`. -/
theorem interior_periodParallelogram (a : ℂ) :
    interior (L.periodParallelogram a) = {z | ∀ i, L.basis.repr (z - a) i ∈ Ioo (0 : ℝ) 1} := by
  rw [periodParallelogram_eq_preimage, ← Homeomorph.preimage_interior,
    interior_pi_set finite_univ]
  ext z
  simp [coordHomeomorph_apply]

variable (L) in
/-- The closure of the period parallelogram consists of the points whose coordinates both lie
in `[0, 1]`. -/
theorem closure_periodParallelogram (a : ℂ) :
    closure (L.periodParallelogram a) = {z | ∀ i, L.basis.repr (z - a) i ∈ Icc (0 : ℝ) 1} := by
  rw [periodParallelogram_eq_preimage, ← Homeomorph.preimage_closure, closure_pi_set]
  ext z
  simp only [mem_preimage, mem_univ_pi, closure_Ico (zero_ne_one' ℝ), coordHomeomorph_apply,
    mem_ofPred_eq]

/-- A point lies on the frontier of the period parallelogram exactly when its coordinates lie in
`[0, 1]` and not both in `(0, 1)`. -/
private theorem mem_frontier_periodParallelogram_iff {a z : ℂ} :
    z ∈ frontier (L.periodParallelogram a) ↔
      (∀ i, L.basis.repr (z - a) i ∈ Icc (0 : ℝ) 1) ∧
        ¬ ∀ i, L.basis.repr (z - a) i ∈ Ioo (0 : ℝ) 1 := by
  rw [frontier, closure_periodParallelogram, interior_periodParallelogram, Set.mem_sdiff]
  simp only [mem_ofPred_eq]

/-- The point `a + s ω₁ + t ω₂` lies on the frontier of the period parallelogram with corner `a`
exactly when `s, t ∈ [0, 1]` and not both lie in `(0, 1)`. -/
private theorem add_mem_frontier_periodParallelogram_iff {a : ℂ} {s t : ℝ} :
    a + ((s : ℂ) * L.ω₁ + t * L.ω₂) ∈ frontier (L.periodParallelogram a) ↔
      (s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1) ∧ ¬ (s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) := by
  rw [mem_frontier_periodParallelogram_iff, add_sub_cancel_left]
  simp [basis_repr_ofReal_mul_add_ofReal_mul, Fin.forall_fin_two]

/-- A point of the closure of the period parallelogram off its frontier lies in its interior. -/
private theorem mem_interior_of_mem_closure_of_notMem_frontier {a z : ℂ}
    (hz : z ∈ closure (L.periodParallelogram a))
    (hfr : z ∉ frontier (L.periodParallelogram a)) : z ∈ interior (L.periodParallelogram a) := by
  by_contra h
  exact hfr ⟨hz, h⟩

/-! ### The boundary polygon -/

/-- The edges of the parallelogram polygon lie on the frontier of the period parallelogram. -/
private theorem boundary_parallelogramPolygon_subset (a : ℂ) :
    (L.parallelogramPolygon a).boundary ℝ ⊆ frontier (L.periodParallelogram a) := by
  simp only [Polygon.boundary, Polygon.edgeSet_eq_image_edgePath, iUnion_subset_iff,
    image_subset_iff]
  intro i t ht
  simp only [mem_preimage, Polygon.edgePath, AffineMap.lineMap_apply_module']
  have h01 : t ∈ Icc (0 : ℝ) 1 := ht
  -- On each edge one coordinate is constantly `0` or `1` and the other runs through `[0, 1]`.
  have hrev : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h01.2], by linarith [h01.1]⟩
  fin_cases i
  · convert (add_mem_frontier_periodParallelogram_iff (L := L) (a := a) (s := t) (t := 0)).2
      ⟨⟨h01, by simp⟩, fun h ↦ lt_irrefl _ h.2.1⟩ using 1
    simp [Complex.real_smul, finRotate_apply]
    ring
  · convert (add_mem_frontier_periodParallelogram_iff (L := L) (a := a) (s := 1) (t := t)).2
      ⟨⟨by simp, h01⟩, fun h ↦ lt_irrefl _ h.1.2⟩ using 1
    simp [Complex.real_smul, finRotate_apply]
    ring
  · convert (add_mem_frontier_periodParallelogram_iff (L := L) (a := a) (s := 1 - t) (t := 1)).2
      ⟨⟨hrev, by simp⟩, fun h ↦ lt_irrefl _ h.2.2⟩ using 1
    simp [Complex.real_smul, finRotate_apply]
    ring
  · convert (add_mem_frontier_periodParallelogram_iff (L := L) (a := a) (s := 0) (t := 1 - t)).2
      ⟨⟨by simp, hrev⟩, fun h ↦ lt_irrefl _ h.1.1⟩ using 1
    simp [Complex.real_smul, finRotate_apply]
    ring

/-- Every point of the frontier of the period parallelogram lies on an edge of the polygon. -/
private theorem frontier_periodParallelogram_subset (a : ℂ) :
    frontier (L.periodParallelogram a) ⊆ (L.parallelogramPolygon a).boundary ℝ := by
  intro z hz
  simp only [Polygon.boundary, Polygon.edgeSet_eq_image_edgePath, mem_iUnion, mem_image,
    Polygon.edgePath, AffineMap.lineMap_apply_module', parallelogramPolygon_apply,
    Fin.exists_fin_succ, Fin.exists_fin_zero, finRotate_apply]
  set s := L.basis.repr (z - a) 0
  set t := L.basis.repr (z - a) 1
  have hz' : z = a + ((s : ℂ) * L.ω₁ + t * L.ω₂) := by
    rw [← eq_basis_repr_mul_add, add_sub_cancel]
  rw [hz', add_mem_frontier_periodParallelogram_iff] at hz
  obtain ⟨⟨hs, ht⟩, hst⟩ := hz
  -- One of the coordinates is `0` or `1`, which selects the edge.
  have hs' : s = 0 ∨ s = 1 ∨ t = 0 ∨ t = 1 := by
    by_contra! h
    exact hst ⟨⟨lt_of_le_of_ne hs.1 (Ne.symm h.1), lt_of_le_of_ne hs.2 h.2.1⟩,
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h.2.2.1), lt_of_le_of_ne ht.2 h.2.2.2⟩⟩
  rw [hz']
  rcases hs' with h | h | h | h
  · refine .inr (.inr (.inr (.inl ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩)))
    simp [h, Complex.real_smul]
    ring
  · refine .inr (.inl ⟨t, ht, ?_⟩)
    simp [h, Complex.real_smul]
    ring
  · refine .inl ⟨s, hs, ?_⟩
    simp [h, Complex.real_smul]
    ring
  · refine .inr (.inr (.inl ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩))
    simp [h, Complex.real_smul]
    ring

variable (L) in
/-- **The boundary of the parallelogram polygon is the frontier of the period parallelogram.** -/
theorem boundary_parallelogramPolygon (a : ℂ) :
    (L.parallelogramPolygon a).boundary ℝ = frontier (L.periodParallelogram a) :=
  (boundary_parallelogramPolygon_subset a).antisymm (frontier_periodParallelogram_subset a)

/-- The boundary of a period parallelogram lies in its closure. -/
private theorem trace_parallelogramPolygon_subset_closure (a : ℂ) :
    Cycle.trace (L.parallelogramPolygon a).contourCycle ⊆ closure (L.periodParallelogram a) := by
  rw [Polygon.trace_contourCycle, boundary_parallelogramPolygon]
  exact frontier_subset_closure

/-! ### Winding numbers -/

/-- The imaginary part of `ω₂ / ω₁` is the oriented area `Im(conj ω₁ · ω₂)` of the parallelogram
spanned by `ω₁` and `ω₂`, divided by `|ω₁|²`. -/
private theorem im_ω₂_div_ω₁ :
    (L.ω₂ / L.ω₁).im = (L.ω₁.re * L.ω₂.im - L.ω₁.im * L.ω₂.re) / normSq L.ω₁ := by
  rw [div_im]
  ring

/-- The oriented area of the parallelogram spanned by `ω₁` and `ω₂` is nonzero. -/
private theorem oriented_area_ne_zero : L.ω₁.re * L.ω₂.im - L.ω₁.im * L.ω₂.re ≠ 0 := by
  have h := TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero.1 L.indep
  simpa [mul_im, ← sub_eq_add_neg] using h

/-- An interior point of the period parallelogram lies strictly on the same side of each edge of
the polygon: the oriented determinant of the edge and the point is a positive multiple of the
oriented area of the parallelogram. -/
private theorem exists_pos_triangleDet_eq_mul {a z : ℂ}
    (hz : z ∈ interior (L.periodParallelogram a)) (i : Fin 4) :
    ∃ c : ℝ, 0 < c ∧ TauCeti.Green.triangleDet (L.parallelogramPolygon a i)
      (L.parallelogramPolygon a (finRotate 4 i)) z =
        c * (L.ω₁.re * L.ω₂.im - L.ω₁.im * L.ω₂.re) := by
  rw [interior_periodParallelogram] at hz
  set x := L.basis.repr (z - a) 0
  set y := L.basis.repr (z - a) 1
  have hx : x ∈ Ioo (0 : ℝ) 1 := hz 0
  have hy : y ∈ Ioo (0 : ℝ) 1 := hz 1
  have hz' : z = a + ((x : ℂ) * L.ω₁ + y * L.ω₂) := by
    rw [← eq_basis_repr_mul_add, add_sub_cancel]
  rw [hz']
  fin_cases i
  · exact ⟨y, hy.1, by simp [TauCeti.Green.triangleDet_def, finRotate_apply]; ring⟩
  · exact ⟨1 - x, sub_pos.2 hx.2, by simp [TauCeti.Green.triangleDet_def, finRotate_apply]; ring⟩
  · exact ⟨1 - y, sub_pos.2 hy.2, by simp [TauCeti.Green.triangleDet_def, finRotate_apply]; ring⟩
  · exact ⟨x, hx.1, by simp [TauCeti.Green.triangleDet_def, finRotate_apply]; ring⟩

/-- The winding number of a directed segment about a point off it has real part in `(0, 1/2)`
when the point lies strictly to its left, and in `(-1/2, 0)` when it lies strictly to its right;
here the side is the sign of `D`, of which the oriented determinant is a positive multiple. -/
private theorem re_windingNumber_segment_mem {p q z : ℂ} (hz : z ∉ segment ℝ p q) {c D : ℝ}
    (hc : 0 < c) (h : TauCeti.Green.triangleDet p q z = c * D) :
    (0 < D → (windingNumber (fun t : ℝ ↦ p + t • (q - p)) 0 1 z).re ∈ Ioo 0 (1 / 2)) ∧
      (D < 0 → (windingNumber (fun t : ℝ ↦ p + t • (q - p)) 0 1 z).re ∈ Ioo (-(1 / 2)) 0) := by
  refine ⟨fun hD ↦ windingNumber_segment_re_mem_Ioo
    (TauCeti.Green.im_div_sub_pos_of_triangleDet_pos (by rw [h]; positivity)), fun hD ↦ ?_⟩
  have hswap : 0 < TauCeti.Green.triangleDet q p z := by
    have : TauCeti.Green.triangleDet q p z = -TauCeti.Green.triangleDet p q z := by
      simp only [TauCeti.Green.triangleDet_def, sub_re, sub_im]
      ring
    rw [this, h]
    nlinarith
  have hre := windingNumber_segment_re_mem_Ioo
    (TauCeti.Green.im_div_sub_pos_of_triangleDet_pos hswap)
  rw [windingNumber_segment_swap hz, neg_re] at hre
  exact ⟨by linarith [hre.2], by linarith [hre.1]⟩

/-- **The boundary of a period parallelogram winds once around each interior point**,
counterclockwise when `Im(ω₂ / ω₁) > 0` and clockwise when `Im(ω₂ / ω₁) < 0`. -/
theorem windingNumber_parallelogramPolygon_of_mem_interior {a z : ℂ}
    (hz : z ∈ interior (L.periodParallelogram a)) :
    Cycle.windingNumber z (L.parallelogramPolygon a).contourCycle =
      SignType.sign (L.ω₂ / L.ω₁).im := by
  set poly := L.parallelogramPolygon a
  set D := L.ω₁.re * L.ω₂.im - L.ω₁.im * L.ω₂.re
  have hb : z ∉ poly.boundary ℝ := by
    rw [boundary_parallelogramPolygon]
    exact fun h ↦ h.2 hz
  -- Each edge sees `z` strictly on the side given by the sign of `D`.
  have hedge (i : Fin 4) :
      (0 < D → (windingNumber (poly.edgePath ℝ i) 0 1 z).re ∈ Ioo 0 (1 / 2)) ∧
        (D < 0 → (windingNumber (poly.edgePath ℝ i) 0 1 z).re ∈ Ioo (-(1 / 2)) 0) := by
    have heq : ⇑(poly.edgePath ℝ i) = fun t : ℝ ↦ poly i + t • (poly (finRotate 4 i) - poly i) := by
      funext t
      rw [Polygon.edgePath, AffineMap.lineMap_apply_module', add_comm]
    have hseg : z ∉ segment ℝ (poly i) (poly (finRotate 4 i)) := fun h ↦
      hb (mem_iUnion.2 ⟨i, by rwa [Polygon.edgeSet, affineSegment_eq_segment]⟩)
    obtain ⟨c, hc, h⟩ := exists_pos_triangleDet_eq_mul hz i
    rw [heq]
    exact re_windingNumber_segment_mem hseg hc h
  -- The winding number is an integer and the sum of the four edge winding numbers.
  obtain ⟨n, hn⟩ := Cycle.exists_int_windingNumber_of_not_mem_trace poly.contourCycle
    (by rwa [Polygon.trace_contourCycle])
  have hsum := poly.windingNumber_contourCycle hb
  rw [Fin.sum_univ_four, hn] at hsum
  have hre := congrArg re hsum
  simp only [add_re, intCast_re] at hre
  have hnorm : 0 < normSq L.ω₁ := normSq_pos.2 L.ω₁_ne_zero
  rw [hn]
  rcases oriented_area_ne_zero.lt_or_gt with hD | hD
  · have h1 : n = -1 := by
      have hlo : (-2 : ℝ) < n := by
        linarith [((hedge 0).2 hD).1, ((hedge 1).2 hD).1, ((hedge 2).2 hD).1, ((hedge 3).2 hD).1]
      have hhi : (n : ℝ) < 0 := by
        linarith [((hedge 0).2 hD).2, ((hedge 1).2 hD).2, ((hedge 2).2 hD).2, ((hedge 3).2 hD).2]
      have : (-2 : ℤ) < n := by exact_mod_cast hlo
      have : n < 0 := by exact_mod_cast hhi
      omega
    rw [h1, sign_neg (by rw [im_ω₂_div_ω₁]; exact div_neg_of_neg_of_pos hD hnorm)]
    simp
  · have h1 : n = 1 := by
      have hlo : (0 : ℝ) < n := by
        linarith [((hedge 0).1 hD).1, ((hedge 1).1 hD).1, ((hedge 2).1 hD).1, ((hedge 3).1 hD).1]
      have hhi : (n : ℝ) < 2 := by
        linarith [((hedge 0).1 hD).2, ((hedge 1).1 hD).2, ((hedge 2).1 hD).2, ((hedge 3).1 hD).2]
      have : (0 : ℤ) < n := by exact_mod_cast hlo
      have : n < 2 := by exact_mod_cast hhi
      omega
    rw [h1, sign_pos (by rw [im_ω₂_div_ω₁]; exact div_pos hD hnorm)]
    simp

/-- **The boundary of a period parallelogram does not wind around points outside its
closure.** -/
theorem windingNumber_parallelogramPolygon_of_notMem_closure {a z : ℂ}
    (hz : z ∉ closure (L.periodParallelogram a)) :
    Cycle.windingNumber z (L.parallelogramPolygon a).contourCycle = 0 := by
  -- The period parallelogram is a translate of the fundamental domain, hence convex.
  have hconv : Convex ℝ (L.periodParallelogram a) := by
    rw [← add_zero a, ← vadd_periodParallelogram, periodParallelogram_zero]
    exact (ZSpan.convex_fundamentalDomain L.basis).vadd a
  exact Cycle.isNullHomologous_iff.mp (Cycle.isNullHomologous_of_starConvex
    (hconv.closure.starConvex (subset_closure (L.self_mem_periodParallelogram a)))
    (Cycle.isIn_iff.2 (trace_parallelogramPolygon_subset_closure a))) z hz

/-! ### Contour integrals -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The contour integral of a function with periods `ω₁` and `ω₂`** along the boundary of a
period parallelogram vanishes, provided the function is continuous on the boundary: the integrals
along opposite edges cancel. -/
theorem integral_parallelogramPolygon_eq_zero {g : ℂ → E} {a : ℂ}
    (hg : ContinuousOn g (frontier (L.periodParallelogram a)))
    (h₁ : Function.Periodic g L.ω₁) (h₂ : Function.Periodic g L.ω₂) :
    Cycle.integral g (L.parallelogramPolygon a).contourCycle = 0 := by
  set poly := L.parallelogramPolygon a
  have hpath (i : Fin 4) (t : ℝ) :
      poly.edgePath ℝ i t = poly i + (t : ℂ) * (poly (finRotate 4 i) - poly i) := by
    rw [Polygon.edgePath, AffineMap.lineMap_apply_module', Complex.real_smul, add_comm]
  -- An edge traversed backwards gives the integral along the parallel edge from `a`.
  have hrev (v b : ℂ) (hb : ∀ t : ℝ, g (b + t * -v) = g (a + ((1 - t : ℝ) : ℂ) * v)) :
      ∫ t in (0 : ℝ)..1, g (b + t * -v) = ∫ t in (0 : ℝ)..1, g (a + t * v) := by
    simp_rw [hb]
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ g (a + t * v))]
    norm_num
  rw [poly.integral_contourCycle (by rwa [boundary_parallelogramPolygon]), Fin.sum_univ_four]
  -- The vertices and the edge vectors.
  have u₀ : poly 0 = a := (rfl)
  have u₁ : poly 1 = a + L.ω₁ := (rfl)
  have u₂ : poly 2 = a + L.ω₁ + L.ω₂ := (rfl)
  have u₃ : poly 3 = a + L.ω₂ := (rfl)
  have d₀ : poly (finRotate 4 0) - poly 0 = L.ω₁ := by
    rw [show finRotate 4 0 = 1 from rfl, u₀, u₁]; ring
  have d₁ : poly (finRotate 4 1) - poly 1 = L.ω₂ := by
    rw [show finRotate 4 1 = 2 from rfl, u₁, u₂]; ring
  have d₂ : poly (finRotate 4 2) - poly 2 = -L.ω₁ := by
    rw [show finRotate 4 2 = 3 from rfl, u₂, u₃]; ring
  have d₃ : poly (finRotate 4 3) - poly 3 = -L.ω₂ := by
    rw [show finRotate 4 3 = 0 from rfl, u₃, u₀]; ring
  simp only [hpath]
  simp only [d₀, d₁, d₂, d₃]
  simp only [u₀, u₁, u₂, u₃]
  have e₁ : ∫ t in (0 : ℝ)..1, g (a + L.ω₁ + t * L.ω₂) = ∫ t in (0 : ℝ)..1, g (a + t * L.ω₂) :=
    intervalIntegral.integral_congr fun t _ ↦ by
      rw [show a + L.ω₁ + t * L.ω₂ = a + t * L.ω₂ + L.ω₁ by ring, h₁]
  have e₂ : ∫ t in (0 : ℝ)..1, g (a + L.ω₁ + L.ω₂ + t * -L.ω₁) =
      ∫ t in (0 : ℝ)..1, g (a + t * L.ω₁) := hrev _ _ fun t ↦ by
    rw [show a + L.ω₁ + L.ω₂ + t * -L.ω₁ = a + ((1 - t : ℝ) : ℂ) * L.ω₁ + L.ω₂ by push_cast; ring,
      h₂]
  have e₃ : ∫ t in (0 : ℝ)..1, g (a + L.ω₂ + t * -L.ω₂) = ∫ t in (0 : ℝ)..1, g (a + t * L.ω₂) :=
    hrev _ _ fun t ↦ by congr 1; push_cast; ring
  rw [e₁, e₂, e₃, neg_smul, neg_smul]
  abel

/-- In the residue theorem on a period parallelogram, the winding numbers weight the residues at
the singular points: a finite set `S` off the frontier that contains every point of the
parallelogram with nonzero residue contributes the residue sum over the parallelogram, times the
sign of `Im(ω₂ / ω₁)`. -/
private theorem sum_windingNumber_smul_residue_eq {g : ℂ → E} {a : ℂ} {S : Finset ℂ}
    (hSfr : ∀ s ∈ S, s ∉ frontier (L.periodParallelogram a))
    (hS : ∀ z ∈ L.periodParallelogram a, residue g z ≠ 0 → z ∈ S) :
    ∑ s ∈ S, Cycle.windingNumber s (L.parallelogramPolygon a).contourCycle • residue g s =
      (SignType.sign (L.ω₂ / L.ω₁).im : ℂ) • ∑ᶠ z ∈ L.periodParallelogram a, residue g z := by
  classical
  set P := L.periodParallelogram a
  -- The points of `S` outside the closure of `P` have winding number `0`.
  rw [← Finset.sum_filter_add_sum_filter_not S (· ∈ interior P)]
  rw [Finset.sum_eq_zero (s := S.filter (· ∉ interior P)) fun s hs ↦ by
    rw [Finset.mem_filter] at hs
    rw [windingNumber_parallelogramPolygon_of_notMem_closure fun h ↦
      hs.2 (mem_interior_of_mem_closure_of_notMem_frontier h (hSfr s hs.1)), zero_smul]]
  -- Those in the interior all have the same winding number.
  rw [add_zero, Finset.sum_congr rfl fun s hs ↦ by
    rw [windingNumber_parallelogramPolygon_of_mem_interior (Finset.mem_filter.1 hs).2],
    ← Finset.smul_sum]
  congr 1
  refine (finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) fun z hz ↦
    interior_subset (Finset.mem_filter.1 hz).2).symm
  have hzS := hS z hz.1 hz.2
  exact Finset.mem_filter.2 ⟨hzS,
    mem_interior_of_mem_closure_of_notMem_frontier (subset_closure hz.1) (hSfr z hzS)⟩

/-- **The residue theorem on a period parallelogram.** If `g` is analytic off a closed discrete
set and at every point of the frontier of the period parallelogram with corner `a`, its contour
integral along the boundary is `2πi` times the sum of its residues in the parallelogram, with the
sign of `Im(ω₂ / ω₁)` accounting for the orientation of the boundary. -/
theorem integral_parallelogramPolygon_eq_finsum_residue {g : ℂ → E} {a : ℂ}
    (hg : ∀ᶠ z in codiscrete ℂ, AnalyticAt ℂ g z)
    (hfr : ∀ z ∈ frontier (L.periodParallelogram a), AnalyticAt ℂ g z) :
    Cycle.integral g (L.parallelogramPolygon a).contourCycle =
      (2 * π * I * SignType.sign (L.ω₂ / L.ω₁).im) •
        ∑ᶠ z ∈ L.periodParallelogram a, residue g z := by
  set P := L.periodParallelogram a
  -- An open neighbourhood `U` of the closed parallelogram, inside a compact set `K`.
  set K := coordHomeomorph L a ⁻¹' univ.pi fun _ ↦ Icc (-1 : ℝ) 2
  set U := coordHomeomorph L a ⁻¹' univ.pi fun _ ↦ Ioo (-1 : ℝ) 2
  have hU : IsOpen U :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage (coordHomeomorph L a).continuous
  have hUK : U ⊆ K := fun z hz i _ ↦ Ioo_subset_Icc_self (hz i trivial)
  have hPU : closure P ⊆ U := by
    intro z hz i _
    rw [closure_periodParallelogram] at hz
    rw [coordHomeomorph_apply]
    exact ⟨by linarith [(hz i).1], by linarith [(hz i).2]⟩
  -- The finitely many points `S` of `K` where `g` is not analytic.
  have hfin : (K \ {z | AnalyticAt ℂ g z}).Finite :=
    (isCompact_preimage_coordHomeomorph a (-1) 2).finite_sdiff_of_mem_codiscreteWithin
      (codiscreteWithin_mono (subset_univ K) hg)
  set S := hfin.toFinset
  have hS {s : ℂ} : s ∈ S ↔ s ∈ K ∧ ¬ AnalyticAt ℂ g s := by simp [S]
  have hdiff : DifferentiableOn ℂ g (U \ S) := fun z hz ↦ by
    have : AnalyticAt ℂ g z := by
      by_contra h
      exact hz.2 (hS.2 ⟨hUK hz.1, h⟩)
    exact this.differentiableAt.differentiableWithinAt
  have hSfr (s : ℂ) (hs : s ∈ S) : s ∉ frontier P := fun h ↦ (hS.1 hs).2 (hfr s h)
  rw [Cycle.classicalResidueTheorem_nullHomologous hU hdiff
    (Cycle.isIn_iff.2 ((trace_parallelogramPolygon_subset_closure a).trans hPU))
    (fun s hs h ↦ hSfr s hs (by rwa [Polygon.trace_contourCycle,
      boundary_parallelogramPolygon] at h))
    (Cycle.isNullHomologous_iff.2 fun w hw ↦
      windingNumber_parallelogramPolygon_of_notMem_closure fun h ↦ hw (hPU h)),
    sum_windingNumber_smul_residue_eq hSfr fun z hz hres ↦
      hS.2 ⟨hUK (hPU (subset_closure hz)), fun h ↦ hres (residue_eq_zero_of_analyticAt h)⟩,
    mul_smul (2 * π * I : ℂ)]

variable (L) in
/-- **Choice of a period parallelogram avoiding a discrete set.** If the complement of `s` is
closed and discrete, some period parallelogram has its whole frontier in `s`. The corner can be
taken of the form `r (ω₁ + ω₂)` with `r ∈ [0, 1)`. -/
theorem exists_frontier_periodParallelogram_subset {s : Set ℂ} (hs : s ∈ codiscrete ℂ) :
    ∃ b, frontier (L.periodParallelogram b) ⊆ s := by
  classical
  -- The finitely many points outside `s` whose coordinates lie in `[0, 2]`.
  set K := coordHomeomorph L 0 ⁻¹' univ.pi fun _ ↦ Icc (0 : ℝ) 2
  have hfin : (K \ s).Finite :=
    (isCompact_preimage_coordHomeomorph 0 0 2).finite_sdiff_of_mem_codiscreteWithin
      (codiscreteWithin_mono (subset_univ K) hs)
  -- A value `r ∈ [0, 1)` that is neither a coordinate of these points nor one less.
  set B : Finset ℝ := (hfin.toFinset ×ˢ Finset.univ).image (fun p : ℂ × Fin 2 ↦
    L.basis.repr p.1 p.2) ∪ (hfin.toFinset ×ˢ Finset.univ).image fun p : ℂ × Fin 2 ↦
      L.basis.repr p.1 p.2 - 1
  obtain ⟨r, hr, hrB⟩ := (Set.Ico_infinite (zero_lt_one' ℝ)).exists_notMem_finset B
  refine ⟨(r : ℂ) * L.ω₁ + r * L.ω₂, fun z hz ↦ ?_⟩
  by_contra hzs
  rw [mem_frontier_periodParallelogram_iff] at hz
  have hcoord (i : Fin 2) :
      L.basis.repr (z - ((r : ℂ) * L.ω₁ + r * L.ω₂)) i = L.basis.repr z i - r := by
    rw [map_sub, Finsupp.sub_apply, basis_repr_ofReal_mul_add_ofReal_mul]
    fin_cases i <;> simp
  have hzK : z ∈ K := fun i _ ↦ by
    have h := hz.1 i
    rw [hcoord] at h
    rw [coordHomeomorph_apply, sub_zero]
    exact ⟨by linarith [h.1, hr.1], by linarith [h.2, hr.2]⟩
  have hzF : z ∈ hfin.toFinset := by simp [hzK, hzs]
  -- Some coordinate of `z` relative to the corner is `0` or `1`, so `r` lies in `B`.
  obtain ⟨i, hi⟩ : ∃ i, L.basis.repr z i - r = 0 ∨ L.basis.repr z i - r = 1 := by
    by_contra! h
    refine hz.2 fun i ↦ ?_
    have hi := hz.1 i
    rw [hcoord] at hi ⊢
    exact ⟨lt_of_le_of_ne hi.1 (h i).1.symm, lt_of_le_of_ne hi.2 (h i).2⟩
  refine hrB (Finset.mem_union.2 ?_)
  rcases hi with hi | hi
  · exact .inl (Finset.mem_image.2 ⟨(z, i), by simp [hzF], by linarith⟩)
  · exact .inr (Finset.mem_image.2 ⟨(z, i), by simp [hzF], by linarith⟩)

end PeriodPair
