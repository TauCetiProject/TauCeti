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
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.PeriodPair
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.StarConvex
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
integrals along opposite edges combine into integrals of the changes `g(z + ω₁) - g(z)` and
`g(z + ω₂) - g(z)` across them; these vanish for a function with `ω₁` and `ω₂` as periods, so
such a function, if continuous on the boundary, has contour integral `0`. Combined with the residue
theorem for null-homologous cycles, this is the computation behind Liouville's second theorem.

The interior winding number is computed as for the rectangles of
`TauCeti.Contour.windingNumber_rectBoundary_eq_one`: an interior point lies strictly on the same
side of each edge, on the left when `Im(ω₂ / ω₁) > 0` and on the right otherwise, so the
quadrilateral winds once around it
(`Polygon.windingNumber_contourCycle_eq_one_of_forall_triangleDet_pos` and
`Polygon.windingNumber_contourCycle_eq_neg_one_of_forall_triangleDet_neg`).

## Main definitions

* `PeriodPair.parallelogramPolygon L a`: the polygon with vertices `a`, `a + ω₁`, `a + ω₁ + ω₂`,
  `a + ω₂`.

## Main results

* `PeriodPair.interior_periodParallelogram`, `PeriodPair.closure_periodParallelogram`: the
  interior and the closure of the parallelogram, in the coordinates of the basis `(ω₁, ω₂)`.
* `PeriodPair.mem_frontier_periodParallelogram_iff`: the frontier of the parallelogram consists
  of the points with coordinates in `[0, 1]`, not both in `(0, 1)`.
* `PeriodPair.boundary_parallelogramPolygon`: the boundary of the polygon is the frontier of the
  parallelogram.
* `PeriodPair.windingNumber_parallelogramPolygon_eq_sign_of_mem_interior`: the winding number
  about an interior point is the sign of `Im(ω₂ / ω₁)`.
* `PeriodPair.windingNumber_parallelogramPolygon_eq_zero_of_notMem_closure`: it vanishes outside
  the closure.
* `PeriodPair.add_ofReal_mul_ω₁_mem_frontier_periodParallelogram`,
  `PeriodPair.add_ofReal_mul_ω₂_mem_frontier_periodParallelogram`: the edges from the corner lie
  on the frontier.
* `PeriodPair.integral_parallelogramPolygon_eq_sub`: for a function continuous on the frontier,
  the contour integral is expressed through the changes of the function across opposite edges.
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
open scoped Real ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

/-- The boundary of the period parallelogram of `L` with corner `a`, as the polygon with vertices
`a`, `a + ω₁`, `a + ω₁ + ω₂` and `a + ω₂`, in that order. It is counterclockwise exactly when
`Im(ω₂ / ω₁) > 0`. -/
def parallelogramPolygon (a : ℂ) : Polygon ℂ 4 :=
  ⟨![a, a + L.ω₁, a + L.ω₁ + L.ω₂, a + L.ω₂]⟩

/-- The vertices of the parallelogram polygon. -/
theorem parallelogramPolygon_apply (a : ℂ) (i : Fin 4) :
    L.parallelogramPolygon a i = ![a, a + L.ω₁, a + L.ω₁ + L.ω₂, a + L.ω₂] i := (rfl)

/-- The first corner of the parallelogram polygon is `a`. -/
@[simp]
theorem parallelogramPolygon_zero (a : ℂ) : L.parallelogramPolygon a 0 = a := (rfl)

/-- The second corner of the parallelogram polygon is `a + ω₁`. -/
@[simp]
theorem parallelogramPolygon_one (a : ℂ) : L.parallelogramPolygon a 1 = a + L.ω₁ := (rfl)

/-- The third corner of the parallelogram polygon is `a + ω₁ + ω₂`. -/
@[simp]
theorem parallelogramPolygon_two (a : ℂ) : L.parallelogramPolygon a 2 = a + L.ω₁ + L.ω₂ := (rfl)

/-- The fourth corner of the parallelogram polygon is `a + ω₂`. -/
@[simp]
theorem parallelogramPolygon_three (a : ℂ) : L.parallelogramPolygon a 3 = a + L.ω₂ := (rfl)

/-! ### Coordinates -/

variable {L}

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
theorem mem_frontier_periodParallelogram_iff {a z : ℂ} :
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

/-! ### The boundary polygon -/

/-- The edges of the parallelogram polygon lie on the frontier of the period parallelogram. -/
private theorem boundary_parallelogramPolygon_subset (a : ℂ) :
    (L.parallelogramPolygon a).boundary ℝ ⊆ frontier (L.periodParallelogram a) := by
  simp only [Polygon.boundary, Polygon.edgeSet_eq_image_edgePath, iUnion_subset_iff,
    image_subset_iff]
  intro i t ht
  rw [mem_preimage, Polygon.edgePath_apply]
  have h01 : t ∈ Icc (0 : ℝ) 1 := ht
  -- On each edge one coordinate is constantly `0` or `1` and the other runs through `[0, 1]`,
  -- and it remains to evaluate the vertices of the edge.
  have hrev : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [h01.2], by linarith [h01.1]⟩
  match i with
  | 0 =>
    convert (add_mem_frontier_periodParallelogram_iff (s := t) (t := 0)).2
      ⟨⟨h01, by simp⟩, fun h ↦ lt_irrefl _ h.2.1⟩ using 1
    simp [real_smul]
  | 1 =>
    convert (add_mem_frontier_periodParallelogram_iff (s := 1) (t := t)).2
      ⟨⟨by simp, h01⟩, fun h ↦ lt_irrefl _ h.1.2⟩ using 1
    simp [real_smul, add_assoc]
  | 2 =>
    convert (add_mem_frontier_periodParallelogram_iff (s := 1 - t) (t := 1)).2
      ⟨⟨hrev, by simp⟩, fun h ↦ lt_irrefl _ h.2.2⟩ using 1
    simp [real_smul]
    ring
  | 3 =>
    convert (add_mem_frontier_periodParallelogram_iff (s := 0) (t := 1 - t)).2
      ⟨⟨by simp, hrev⟩, fun h ↦ lt_irrefl _ h.1.1⟩ using 1
    simp [real_smul]
    ring

/-- Every point of the frontier of the period parallelogram lies on an edge of the polygon. -/
private theorem frontier_periodParallelogram_subset (a : ℂ) :
    frontier (L.periodParallelogram a) ⊆ (L.parallelogramPolygon a).boundary ℝ := by
  intro z hz
  simp only [Polygon.boundary, Polygon.edgeSet_eq_image_edgePath, mem_iUnion, mem_image,
    Polygon.edgePath_apply, Fin.exists_fin_succ, Fin.exists_fin_zero]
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
  -- It remains to evaluate the vertices of the selected edge.
  rcases hs' with h | h | h | h
  · refine .inr (.inr (.inr (.inl ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩)))
    simp [h, real_smul]
    ring
  · refine .inr (.inl ⟨t, ht, ?_⟩)
    simp [h, real_smul, add_assoc]
  · refine .inl ⟨s, hs, ?_⟩
    simp [h, real_smul]
  · refine .inr (.inr (.inl ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩))
    simp [h, real_smul]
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

/-- An interior point of the period parallelogram lies strictly on the same side of each edge of
the polygon: the oriented determinant of the edge and the point is a positive multiple of the
oriented area `Im(conj ω₁ · ω₂)` of the parallelogram. -/
private theorem exists_pos_triangleDet_eq_mul {a z : ℂ}
    (hz : z ∈ interior (L.periodParallelogram a)) (i : Fin 4) :
    ∃ c : ℝ, 0 < c ∧ TauCeti.Green.triangleDet (L.parallelogramPolygon a i)
      (L.parallelogramPolygon a (finRotate 4 i)) z = c * (conj L.ω₁ * L.ω₂).im := by
  rw [interior_periodParallelogram] at hz
  set x := L.basis.repr (z - a) 0
  set y := L.basis.repr (z - a) 1
  have hx : x ∈ Ioo (0 : ℝ) 1 := hz 0
  have hy : y ∈ Ioo (0 : ℝ) 1 := hz 1
  have hz' : z = a + ((x : ℂ) * L.ω₁ + y * L.ω₂) := by
    rw [← eq_basis_repr_mul_add, add_sub_cancel]
  rw [hz']
  -- It remains to evaluate the vertices of each edge and expand the determinant.
  match i with
  | 0 =>
    refine ⟨y, hy.1, ?_⟩
    simp [TauCeti.Green.triangleDet_def]
    ring
  | 1 =>
    refine ⟨1 - x, sub_pos.2 hx.2, ?_⟩
    simp [TauCeti.Green.triangleDet_def]
    ring
  | 2 =>
    refine ⟨1 - y, sub_pos.2 hy.2, ?_⟩
    simp [TauCeti.Green.triangleDet_def]
    ring
  | 3 =>
    refine ⟨x, hx.1, ?_⟩
    simp [TauCeti.Green.triangleDet_def]
    ring

/-- **The boundary of a period parallelogram winds once around each interior point**,
counterclockwise when `Im(ω₂ / ω₁) > 0` and clockwise when `Im(ω₂ / ω₁) < 0`. -/
theorem windingNumber_parallelogramPolygon_eq_sign_of_mem_interior {a z : ℂ}
    (hz : z ∈ interior (L.periodParallelogram a)) :
    Cycle.windingNumber z (L.parallelogramPolygon a).contourCycle =
      SignType.sign (L.ω₂ / L.ω₁).im := by
  have hnorm : 0 < normSq L.ω₁ := normSq_pos.2 L.ω₁_ne_zero
  have hdiv : (L.ω₂ / L.ω₁).im = (conj L.ω₁ * L.ω₂).im / normSq L.ω₁ := by
    simpa [mul_comm] using div_im_eq_im_mul_conj_div_normSq L.ω₂ L.ω₁
  -- Each edge sees `z` strictly on the side given by the sign of the oriented area.
  rcases (TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero.1 L.indep).lt_or_gt with hD | hD
  · rw [Polygon.windingNumber_contourCycle_eq_neg_one_of_forall_triangleDet_neg _ fun i ↦ ?_,
      sign_neg (hdiv ▸ div_neg_of_neg_of_pos hD hnorm)]
    · simp
    obtain ⟨c, hc, h⟩ := exists_pos_triangleDet_eq_mul hz i
    exact h ▸ mul_neg_of_pos_of_neg hc hD
  · rw [Polygon.windingNumber_contourCycle_eq_one_of_forall_triangleDet_pos _ fun i ↦ ?_,
      sign_pos (hdiv ▸ div_pos hD hnorm)]
    · simp
    obtain ⟨c, hc, h⟩ := exists_pos_triangleDet_eq_mul hz i
    exact h ▸ mul_pos hc hD

/-- **The boundary of a period parallelogram does not wind around points outside its
closure.** -/
theorem windingNumber_parallelogramPolygon_eq_zero_of_notMem_closure {a z : ℂ}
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

/-- The two pairs of opposite edges of the period parallelogram: for `t ∈ [0, 1]`, the points
`a + t ω₁`, `a + t ω₂`, `a + t ω₁ + ω₂` and `a + t ω₂ + ω₁` lie on its frontier, since they lie
on the edges of the parallelogram polygon. -/
private theorem add_ofReal_mul_mem_frontier_periodParallelogram {a : ℂ} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (a + t * L.ω₁ ∈ frontier (L.periodParallelogram a) ∧
      a + t * L.ω₂ ∈ frontier (L.periodParallelogram a)) ∧
    (a + t * L.ω₁ + L.ω₂ ∈ frontier (L.periodParallelogram a) ∧
      a + t * L.ω₂ + L.ω₁ ∈ frontier (L.periodParallelogram a)) := by
  have hedge (k : Fin 4) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (z : ℂ)
      (hz : (L.parallelogramPolygon a).edgePath ℝ k r = z) :
      z ∈ frontier (L.periodParallelogram a) :=
    boundary_parallelogramPolygon_subset a (Polygon.mem_boundary_iff.2 ⟨k, r, hr, hz⟩)
  have hrev : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨⟨hedge 0 ht _ ?_, hedge 3 hrev _ ?_⟩, hedge 2 hrev _ ?_, hedge 1 ht _ ?_⟩
  · simp [Polygon.edgePath_apply, real_smul]
  · simp [Polygon.edgePath_apply, real_smul]
    ring
  · simp [Polygon.edgePath_apply, real_smul]
    ring
  · simp [Polygon.edgePath_apply, real_smul]
    ring

/-- The edge `t ↦ a + t ω₁`, `t ∈ [0, 1]`, of the period parallelogram lies on its frontier. -/
theorem add_ofReal_mul_ω₁_mem_frontier_periodParallelogram (a : ℂ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t * L.ω₁ ∈ frontier (L.periodParallelogram a) :=
  (add_ofReal_mul_mem_frontier_periodParallelogram ht).1.1

/-- The edge `t ↦ a + t ω₂`, `t ∈ [0, 1]`, of the period parallelogram lies on its frontier. -/
theorem add_ofReal_mul_ω₂_mem_frontier_periodParallelogram (a : ℂ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t * L.ω₂ ∈ frontier (L.periodParallelogram a) :=
  (add_ofReal_mul_mem_frontier_periodParallelogram ht).1.2

omit [NormedSpace ℂ E] in
/-- A function continuous on the frontier of the period parallelogram is interval integrable along
an edge `t ↦ p + t v + c`, `t ∈ [0, 1]`, contained in the frontier. -/
private theorem intervalIntegrable_comp_edge {g : ℂ → E} {a p v c : ℂ}
    (hg : ContinuousOn g (frontier (L.periodParallelogram a)))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, p + t * v + c ∈ frontier (L.periodParallelogram a)) :
    IntervalIntegrable (fun t : ℝ ↦ g (p + t * v + c)) MeasureTheory.volume 0 1 :=
  ContinuousOn.intervalIntegrable_of_Icc zero_le_one <|
    hg.comp (by fun_prop) fun t ht ↦ hmem t ht

/-- **The contour integral along the boundary of a period parallelogram through the defects of
periodicity.** For a function continuous on the frontier of the period parallelogram with corner
`a`, the integrals along opposite edges combine into
`ω₂ ∫₀¹ (g(a + t ω₂ + ω₁) - g(a + t ω₂)) dt - ω₁ ∫₀¹ (g(a + t ω₁ + ω₂) - g(a + t ω₁)) dt`. -/
theorem integral_parallelogramPolygon_eq_sub {g : ℂ → E} {a : ℂ}
    (hg : ContinuousOn g (frontier (L.periodParallelogram a))) :
    Cycle.integral g (L.parallelogramPolygon a).contourCycle =
      L.ω₂ • (∫ t in (0 : ℝ)..1, (g (a + t * L.ω₂ + L.ω₁) - g (a + t * L.ω₂))) -
        L.ω₁ • ∫ t in (0 : ℝ)..1, (g (a + t * L.ω₁ + L.ω₂) - g (a + t * L.ω₁)) := by
  -- An edge traversed backwards gives the integral along the parallel edge from `a`.
  have hrev (v b c : ℂ) (hb : ∀ t : ℝ, b + t * -v = a + ((1 - t : ℝ) : ℂ) * v + c) :
      ∫ t in (0 : ℝ)..1, g (b + t * -v) = ∫ t in (0 : ℝ)..1, g (a + t * v + c) := by
    simp_rw [hb]
    rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ g (a + t * v + c))]
    norm_num
  rw [(L.parallelogramPolygon a).integral_contourCycle (by rwa [boundary_parallelogramPolygon]),
    Fin.sum_univ_four]
  -- The edge vectors are `ω₁`, `ω₂`, `-ω₁` and `-ω₂`.
  set poly := L.parallelogramPolygon a
  have d₀ : poly (finRotate 4 0) - poly 0 = L.ω₁ := by simp [poly]
  have d₁ : poly (finRotate 4 1) - poly 1 = L.ω₂ := by simp [poly]
  have d₂ : poly (finRotate 4 2) - poly 2 = -L.ω₁ := by simp [poly]
  have d₃ : poly (finRotate 4 3) - poly 3 = -L.ω₂ := by simp [poly]
  simp only [Polygon.edgePath_apply, real_smul, d₀, d₁, d₂, d₃]
  simp only [poly, parallelogramPolygon_zero, parallelogramPolygon_one, parallelogramPolygon_two,
    parallelogramPolygon_three]
  have e₁ : ∫ t in (0 : ℝ)..1, g (a + L.ω₁ + t * L.ω₂) =
      ∫ t in (0 : ℝ)..1, g (a + t * L.ω₂ + L.ω₁) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring_nf
  have e₂ : ∫ t in (0 : ℝ)..1, g (a + L.ω₁ + L.ω₂ + t * -L.ω₁) =
      ∫ t in (0 : ℝ)..1, g (a + t * L.ω₁ + L.ω₂) := hrev _ _ _ fun t ↦ by push_cast; ring
  have e₃ : ∫ t in (0 : ℝ)..1, g (a + L.ω₂ + t * -L.ω₂) =
      ∫ t in (0 : ℝ)..1, g (a + t * L.ω₂) := by
    simpa using hrev L.ω₂ (a + L.ω₂) 0 fun t ↦ by push_cast; ring
  -- The four edge integrands are interval integrable.
  have i₁ := intervalIntegrable_comp_edge hg (p := a) (v := L.ω₁) (c := 0) fun t ht ↦ by
    simpa using add_ofReal_mul_ω₁_mem_frontier_periodParallelogram a ht
  have i₂ := intervalIntegrable_comp_edge hg (p := a) (v := L.ω₂) (c := 0) fun t ht ↦ by
    simpa using add_ofReal_mul_ω₂_mem_frontier_periodParallelogram a ht
  have i₃ := intervalIntegrable_comp_edge hg (p := a) (v := L.ω₁) (c := L.ω₂) fun _ ht ↦
    (add_ofReal_mul_mem_frontier_periodParallelogram ht).2.1
  have i₄ := intervalIntegrable_comp_edge hg (p := a) (v := L.ω₂) (c := L.ω₁) fun _ ht ↦
    (add_ofReal_mul_mem_frontier_periodParallelogram ht).2.2
  simp only [add_zero] at i₁ i₂
  rw [e₁, e₂, e₃, intervalIntegral.integral_sub i₄ i₂,
    intervalIntegral.integral_sub i₃ i₁, smul_sub, smul_sub, neg_smul, neg_smul]
  abel

/-- **The contour integral of a function with periods `ω₁` and `ω₂`** along the boundary of a
period parallelogram vanishes, provided the function is continuous on the boundary: the integrals
along opposite edges cancel. -/
theorem integral_parallelogramPolygon_eq_zero {g : ℂ → E} {a : ℂ}
    (hg : ContinuousOn g (frontier (L.periodParallelogram a)))
    (h₁ : Function.Periodic g L.ω₁) (h₂ : Function.Periodic g L.ω₂) :
    Cycle.integral g (L.parallelogramPolygon a).contourCycle = 0 := by
  have h₁' : ∀ z, g (z + L.ω₁) = g z := h₁
  have h₂' : ∀ z, g (z + L.ω₂) = g z := h₂
  simp only [L.integral_parallelogramPolygon_eq_sub hg, h₁', h₂', sub_self,
    intervalIntegral.integral_zero, smul_zero]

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
    rw [windingNumber_parallelogramPolygon_eq_zero_of_notMem_closure fun h ↦
      hs.2 (closure_sdiff_frontier P ▸ ⟨h, hSfr s hs.1⟩), zero_smul]]
  -- Those in the interior all have the same winding number.
  rw [add_zero, Finset.sum_congr rfl fun s hs ↦ by
    rw [windingNumber_parallelogramPolygon_eq_sign_of_mem_interior (Finset.mem_filter.1 hs).2],
    ← Finset.smul_sum]
  congr 1
  refine (finsum_mem_eq_sum_of_subset _ (fun z hz ↦ ?_) fun z hz ↦
    interior_subset (Finset.mem_filter.1 hz).2).symm
  have hzS := hS z hz.1 hz.2
  exact Finset.mem_filter.2 ⟨hzS, closure_sdiff_frontier P ▸ ⟨subset_closure hz.1, hSfr z hzS⟩⟩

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
      windingNumber_parallelogramPolygon_eq_zero_of_notMem_closure fun h ↦ hw (hPU h)),
    sum_windingNumber_smul_residue_eq hSfr fun z hz hres ↦
      hS.2 ⟨hUK (hPU (subset_closure hz)), fun h ↦ hres (residue_eq_zero_of_analyticAt h)⟩,
    mul_smul (2 * π * I : ℂ)]

variable (L) in
/-- **Choice of a period parallelogram avoiding a discrete set.** If the complement of `s` is
closed and discrete, some period parallelogram has its whole frontier in `s`. -/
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
