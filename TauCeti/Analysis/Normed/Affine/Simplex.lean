/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FinCases
public import TauCeti.LinearAlgebra.AffineSpace.Simplex.AffineBasis

/-!
# Metric and topological facts about simplices

The three sides of a triangle bound all the distances between its vertices: if the vertices are
`x`, `y`, `z` and the sides `dist x y`, `dist x z`, `dist y z` are at most `δ`, then
`dist (t.points k) (t.points l) ≤ δ` for all indices `k` and `l`
(`Affine.Triangle.dist_points_le`). Bounds of this form, quantified over all pairs of vertices,
measure the size of a triangle without singling out a side.

A simplex of positive dimension whose vertices span a real normed affine space is a
full-dimensional body, and its topological interior is the open simplex: a point of the closed
simplex is an interior point iff all its barycentric coordinates are positive
(`Affine.Simplex.interior_closedInterior`). The barycentric coordinates are those of the affine
basis formed by the vertices, and the statement is the torsor form of Mathlib's
`AffineBasis.interior_convexHull`. It identifies the open cells of a simplicial mesh, defined
topologically, with Mathlib's barycentric `Affine.Simplex.interior`.

We also provide metric and inner-product utilities for open facets: positivity of the remaining
barycentric coordinates on a small ball (`Affine.Simplex.exists_ball_coord_pos`), approximation of
closed-facet points by open-facet sequences (`Affine.Simplex.exists_tendsto_openFacet`), and
inward normal representation of a barycentric coordinate
(`Affine.Simplex.exists_inward_normal_coord`).

## Main results

* `Affine.Triangle.dist_points_le`: a triangle with sides at most `δ` has all distances between
  its vertices at most `δ`.
* `Affine.Simplex.interior_closedInterior`: the topological interior of a full-dimensional closed
  simplex of positive dimension is its open simplex.
* `Affine.Simplex.exists_ball_coord_pos`: a ball around an open-facet point where all remaining
  barycentric coordinates stay positive.
* `Affine.Simplex.exists_tendsto_openFacet`: approximation of any closed-facet point by a sequence
  of open-facet points.
* `Affine.Simplex.exists_inward_normal_coord`: inner-product representation of a barycentric
  coordinate around a facet point.
-/

public section

namespace Affine.Triangle

variable {k V P : Type*} [Ring k] [AddCommGroup V] [Module k V] [AddTorsor V P]
  [PseudoMetricSpace P]

/-- A triangle whose three sides have length at most `δ` has all distances between its vertices
at most `δ`. -/
theorem dist_points_le {t : Triangle k P} {x y z : P} (ht : t.points = ![x, y, z]) {δ : ℝ}
    (hxy : dist x y ≤ δ) (hxz : dist x z ≤ δ) (hyz : dist y z ≤ δ) (i j : Fin 3) :
    dist (t.points i) (t.points j) ≤ δ := by
  rw [ht]
  fin_cases i <;> fin_cases j <;>
    first
    | simpa using (dist_nonneg.trans hxy)
    | simpa using hxy
    | simpa using hxz
    | simpa using hyz
    | simpa [dist_comm] using hxy
    | simpa [dist_comm] using hxz
    | simpa [dist_comm] using hyz

end Affine.Triangle

namespace Affine.Simplex

open Set Filter
open scoped Topology InnerProductSpace

variable {V P : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- The topological interior of the closed simplex spanned by an affine basis of a real normed
affine space is the open simplex. In dimension `0` the closed simplex is the whole one-point space
while the open simplex is empty, so the dimension is assumed positive. -/
theorem interior_closedInterior {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (hs : affineSpan ℝ (range s.points) = ⊤) : interior s.closedInterior = s.interior := by
  let b := s.affineBasis hs
  have hb : ⇑b = s.points := s.coe_affineBasis hs
  have : FiniteDimensional ℝ V := b.finiteDimensional
  -- Both sets are cut out by conditions on the barycentric coordinates of `b`.
  have hcoord (I : Set ℝ) : s.setInterior I = ⋂ i, b.coord i ⁻¹' I := by
    ext x
    rw [mem_iInter, ← b.affineCombination_coord_eq_self x, hb,
      affineCombination_mem_setInterior_iff (b.sum_coord_apply_eq_one x)]
    simp_rw [mem_preimage, ← hb, b.affineCombination_coord_eq_self]
  rw [Simplex.closedInterior, Simplex.interior, hcoord, hcoord, interior_iInter_of_finite]
  simp_rw [← (isOpenMap_barycentric_coord b _).preimage_interior_eq_interior_preimage
    (continuous_barycentric_coord b _), interior_Icc]

/-- A small ball around a point whose barycentric coordinates away from `r` are positive keeps
those coordinates positive. -/
theorem exists_ball_coord_pos {n : ℕ} (s : Simplex ℝ P n)
    (hs : affineSpan ℝ (range s.points) = ⊤) (r : Fin (n + 1)) {y : P}
    (hy : ∀ i ≠ r, 0 < (s.affineBasis hs).coord i y) :
    ∃ δ > 0, ∀ z ∈ Metric.ball y δ, ∀ i ≠ r, 0 < (s.affineBasis hs).coord i z := by
  have : FiniteDimensional ℝ V := (s.affineBasis hs).finiteDimensional
  have hcont (i : Fin (n + 1)) : Continuous ((s.affineBasis hs).coord i) :=
    continuous_barycentric_coord (s.affineBasis hs) i
  have hnhds : ∀ i ∈ ({r}ᶜ : Finset (Fin (n + 1))),
      {z | 0 < (s.affineBasis hs).coord i z} ∈ 𝓝 y := fun i hi =>
    (isOpen_lt continuous_const (hcont i)).mem_nhds (hy i (by simpa using hi))
  have hall : (⋂ i ∈ ({r}ᶜ : Finset (Fin (n + 1))),
      {z | 0 < (s.affineBasis hs).coord i z}) ∈ 𝓝 y :=
    (Filter.biInter_finset_mem {r}ᶜ).2 hnhds
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hall
  exact ⟨δ, hδ, fun z hz i hi => by simpa using mem_iInter₂.1 (hball hz) i (by simp [hi])⟩

/-- Moving from any closed-facet point slightly toward the facet centroid yields open-facet points
converging to the original point. -/
theorem exists_tendsto_openFacet {n : ℕ} [NeZero n] (s : Simplex ℝ P n)
    (hs : affineSpan ℝ (range s.points) = ⊤) {r : Fin (n + 1)} {x : P}
    (hx : x ∈ (s.faceOpposite r).closedInterior) :
    ∃ y : ℕ → P,
      (∀ m, y m ∈ (s.faceOpposite r).closedInterior) ∧
      (∀ m, (s.affineBasis hs).coord r (y m) = 0) ∧
      (∀ m i, i ≠ r → 0 < (s.affineBasis hs).coord i (y m)) ∧
      Tendsto y atTop (𝓝 x) := by
  let y : ℕ → P := fun m => AffineMap.lineMap x (s.faceOppositeCentroid r) ((1 : ℝ) / (m + 2))
  obtain ⟨hxr, hx_nonneg⟩ := (s.mem_closedInterior_faceOpposite_iff hs r).1 hx
  have hyr (m : ℕ) : (s.affineBasis hs).coord r (y m) = 0 := by
    rw [((s.affineBasis hs).coord r).apply_lineMap, hxr, s.coord_faceOppositeCentroid_eq hs r]
    simp
  have hypos (m : ℕ) (i : Fin (n + 1)) (hi : i ≠ r) : 0 < (s.affineBasis hs).coord i (y m) := by
    rw [((s.affineBasis hs).coord i).apply_lineMap, s.coord_faceOppositeCentroid_eq hs r]
    simp only [hi, ↓reduceIte, AffineMap.lineMap_apply_ring']
    have ht0 : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
    have ht1 : (0 : ℝ) < 1 - 1 / (m + 2 : ℝ) := by
      have : (1 : ℝ) / (m + 2 : ℝ) < 1 := (div_lt_one (by positivity)).2 (by linarith)
      linarith
    have hd : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos n))
    nlinarith [hx_nonneg i hi]
  have hy_mem (m : ℕ) : y m ∈ (s.faceOpposite r).closedInterior :=
    (s.mem_closedInterior_faceOpposite_iff hs r).2 ⟨hyr m, fun i hi => (hypos m i hi).le⟩
  have htend : Tendsto y atTop (𝓝 x) := by
    have hcont : Continuous fun t : ℝ => AffineMap.lineMap x (s.faceOppositeCentroid r) t := by
      fun_prop
    have h0 : AffineMap.lineMap x (s.faceOppositeCentroid r) (0 : ℝ) = x := by simp
    have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 2)) atTop (𝓝 0) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun m => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    exact h0 ▸ (hcont.tendsto 0).comp hinv
  exact ⟨y, hy_mem, hyr, hypos, htend⟩

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Represent the `r`-th barycentric coordinate around a facet point `y` as `z ↦ ⟪ν, z - y⟫`
for a nonzero inward normal vector `ν`. -/
theorem exists_inward_normal_coord {n : ℕ} (s : Simplex ℝ E n)
    (hs : affineSpan ℝ (range s.points) = ⊤) {r : Fin (n + 1)} {y : E}
    (hyr : (s.affineBasis hs).coord r y = 0) :
    ∃ ν : E, ν ≠ 0 ∧ ∀ z, (s.affineBasis hs).coord r z = ⟪ν, z - y⟫_ℝ := by
  have : FiniteDimensional ℝ E := (s.affineBasis hs).finiteDimensional
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b := s.affineBasis hs
  let L : StrongDual ℝ E := (b.coord r).linear.toContinuousLinearMap
  let ν : E := (InnerProductSpace.toDual ℝ E).symm L
  have hcoord_eq (z : E) : b.coord r z = ⟪ν, z - y⟫_ℝ := by
    have hL : ⟪ν, z - y⟫_ℝ = L (z - y) := InnerProductSpace.toDual_symm_apply
    have haff : (b.coord r).linear (z - y) = b.coord r z - b.coord r y :=
      (b.coord r).linear_apply_vsub z y
    rw [hyr, sub_zero] at haff
    rw [hL]
    exact haff.symm
  have hν : ν ≠ 0 := by
    intro h0
    have h1 := hcoord_eq (s.points r)
    rw [h0, inner_zero_left] at h1
    have h2 : b.coord r (s.points r) = 1 := by
      simpa only [← s.coe_affineBasis hs] using b.coord_apply_eq r
    linarith
  exact ⟨ν, hν, hcoord_eq⟩

end InnerProduct

end Affine.Simplex
