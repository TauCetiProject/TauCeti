/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision
public import TauCeti.Geometry.ScatteringDiagram.Path.PolyhedralComplex
import TauCeti.Geometry.ScatteringDiagram.WallSubcomplex

/-!
# Coordinate axes and their square loop

The two coordinate axes split into four half-axis walls. The square loop crosses them
counterclockwise and avoids the origin.

Model example for Tom Bridgeland, *Scattering diagrams, Hall algebras and stability conditions*,
[arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4), Definitions 2.1–2.2. Adapted from
`Mei/Geometry/Convex/PolyhedralComplex/CoordinateAxes.lean` and
`Mei/Geometry/ScatteringDiagram/CoordinateAxes.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`89e818a8131530bb5a695081c1a5b01653ff6fea` (Apache 2.0; original author: Claude).
-/

public section

noncomputable section

open Set TauCeti.WallComplement

namespace TauCeti.FinitePolyhedralComplex

/-- Coordinate functionals of `ℝ × ℝ`: `false` selects the first coordinate, whose zero set
is the vertical axis. The second coordinate (`true`) vanishes on the horizontal axis. -/
def axisRow (j : Bool) : (ℝ × ℝ) →L[ℝ] ℝ :=
  bif j then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ

@[simp] theorem axisRow_false_apply (v : ℝ × ℝ) : axisRow false v = v.1 := (rfl)
@[simp] theorem axisRow_true_apply (v : ℝ × ℝ) : axisRow true v = v.2 := (rfl)

private theorem axisRow_ne_zero (j : Bool) : (axisRow j).toLinearMap ≠ 0 := fun h0 => by
  have := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] ℝ => f (1, 1)) h0; cases j <;> simp at this
private theorem ker_axisRow_true_ne :
    LinearMap.ker (axisRow true).toLinearMap ≠ LinearMap.ker (axisRow false).toLinearMap := by
  intro h; have h10 : ((1, 0) : ℝ × ℝ) ∈ LinearMap.ker (axisRow true).toLinearMap := by simp
  rw [h] at h10; simp at h10
/-- A coordinate with the same strict sign at both endpoints stays nonzero on the segment. -/
theorem axisRow_lineMap_ne_zero {j : Bool} {v w : ℝ × ℝ} {t : ℝ}
    (hvw : 0 < axisRow j v * axisRow j w) (ht : t ∈ Icc (0 : ℝ) 1) :
    axisRow j (AffineMap.lineMap v w t) ≠ 0 := by
  have hl : axisRow j (AffineMap.lineMap v w t) = (1 - t) * axisRow j v + t * axisRow j w := by
    simp [AffineMap.lineMap_apply_module']; ring
  rw [hl]; refine left_ne_zero_of_mul (b := axisRow j v) (ne_of_gt ?_)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [mul_self_pos.mpr (left_ne_zero_of_mul hvw.ne')]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (mul_self_nonneg (axisRow j v)), mul_pos ht0 hvw]
/-- A sufficiently small perturbation preserves the strict sign of a coordinate. -/
theorem axisRow_mul_pos_of_dist_lt {j : Bool} {v θ : ℝ × ℝ}
    (hv : dist v θ < |axisRow j θ|) : 0 < axisRow j v * axisRow j θ := by
  have hd : |axisRow j v - axisRow j θ| < |axisRow j θ| := lt_of_le_of_lt (by
    rw [Prod.dist_eq]
    cases j <;> simp only [axisRow_false_apply, axisRow_true_apply, ← Real.dist_eq]
    exacts [le_max_left _ _, le_max_right _ _]) hv
  rcases lt_trichotomy (axisRow j θ) 0 with hn | h0 | hp
  · rw [abs_of_neg hn] at hd
    exact mul_pos_of_neg_of_neg (by linarith [(abs_sub_lt_iff.mp hd).1]) hn
  · exact absurd hd (by simp [h0])
  · rw [abs_of_pos hp] at hd; exact mul_pos (by linarith [(abs_sub_lt_iff.mp hd).2]) hp

variable (h : Toric.IsIntegralLattice ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)))

/-- Both coordinate functionals are rational for the standard lattice `ℤ × ℤ` in `ℝ × ℝ`. -/
theorem isRationalFunctional_axisRow (j : Bool) :
    Toric.IsRationalFunctional h (axisRow j).toLinearMap := by
  cases j
  · exact (h.eq_realCharacter (φ := (axisRow false).toLinearMap) (m := LinearMap.fst ℤ ℤ ℤ)
      fun x => by simp) ▸ Toric.IsRationalFunctional.realCharacter h (LinearMap.fst ℤ ℤ ℤ)
  · exact (h.eq_realCharacter (φ := (axisRow true).toLinearMap) (m := LinearMap.snd ℤ ℤ ℤ)
      fun x => by simp) ▸ Toric.IsRationalFunctional.realCharacter h (LinearMap.snd ℤ ℤ ℤ)

/-- The finite polyhedral complex obtained by cutting `ℝ × ℝ` along the two coordinate axes. -/
def coordinateAxesComplex : FinitePolyhedralComplex h :=
  FinitePolyhedralComplex.ofArrangement (fun j => (axisRow j).toContinuousAffineMap)
    (isRationalFunctional_axisRow h)

/-- The direction of an axis wall is the kernel of its vanishing coordinate. -/
theorem direction_affineSpan_coordinateAxesComplex_wall_eq_ker
    {P : (coordinateAxesComplex h).walls} {j : Bool}
    (hPj : (P : Set (ℝ × ℝ)) ⊆ {v | axisRow j v = 0}) :
    (affineSpan ℝ (P : Set (ℝ × ℝ))).direction = LinearMap.ker (axisRow j).toLinearMap := by
  have hle : (affineSpan ℝ (P : Set (ℝ × ℝ))).direction ≤
      LinearMap.ker (axisRow j).toLinearMap := by
    rw [direction_affineSpan]; refine Submodule.span_le.mpr fun _ ⟨v, hv, w, hw, hvw⟩ => ?_
    have hv' : axisRow j v = 0 := hPj hv; have hw' : axisRow j w = 0 := hPj hw
    rw [← hvw]; simp [LinearMap.mem_ker, hv', hw']
  have hdimP := (FinitePolyhedralComplex.mem_cellsOfCodimension.mp P.property).2
  have hdimK := Module.Dual.finrank_ker_add_one_of_ne_zero (axisRow_ne_zero j)
  exact Submodule.eq_of_le_of_finrank_eq hle (by omega)

open Classical in
/-- The coordinate axis containing a wall: `true` for the horizontal axis, `false` for vertical. -/
def coordinateAxesWallAxis (P : (coordinateAxesComplex h).walls) : Bool :=
  decide ((P : Set (ℝ × ℝ)) ⊆ {v | axisRow true v = 0})

/-- A wall lies in the kernel of its coordinate functional. -/
theorem coordinateAxesWallAxis_spec (P : (coordinateAxesComplex h).walls) :
    (P : Set (ℝ × ℝ)) ⊆ {v | axisRow (coordinateAxesWallAxis h P) v = 0} := by
  classical
  by_cases ht : (P : Set (ℝ × ℝ)) ⊆ {v | axisRow true v = 0}
  · simp only [coordinateAxesWallAxis, decide_eq_true ht]; exact ht
  · simp only [coordinateAxesWallAxis, decide_eq_false ht]
    obtain ⟨j, hj⟩ := FinitePolyhedralComplex.exists_subset_zeroLocus_of_mem_ofArrangement_walls
      (fun j => (axisRow j).toContinuousAffineMap) (isRationalFunctional_axisRow h) P.property
    cases j; exacts [hj, (ht hj).elim]
/-- The containing axis determines the coordinate functional of a wall. -/
theorem coordinateAxesWallAxis_eq_of_subset {P : (coordinateAxesComplex h).walls} {j : Bool}
    (hPj : (P : Set (ℝ × ℝ)) ⊆ {v | axisRow j v = 0}) : coordinateAxesWallAxis h P = j := by
  by_contra hne
  have h1 := direction_affineSpan_coordinateAxesComplex_wall_eq_ker h
    (coordinateAxesWallAxis_spec h P)
  have h2 := direction_affineSpan_coordinateAxesComplex_wall_eq_ker h hPj
  cases hk : coordinateAxesWallAxis h P <;> cases j <;>
    simp_all [ker_axisRow_true_ne, ker_axisRow_true_ne.symm]
/-- Every point on a coordinate axis belongs to a wall along that axis. -/
theorem exists_coordinateAxesComplex_wall {j : Bool} {v : ℝ × ℝ} (hv : axisRow j v = 0) :
    ∃ P : (coordinateAxesComplex h).walls, v ∈ (P : Set (ℝ × ℝ)) ∧
      (P : Set (ℝ × ℝ)) ⊆ {w | axisRow j w = 0} := by
  obtain ⟨P, hP, hvP, hsub⟩ :=
    FinitePolyhedralComplex.exists_mem_ofArrangement_walls_subset_zeroLocus
      (fun j => (axisRow j).toContinuousAffineMap) (isRationalFunctional_axisRow h)
      (axisRow_ne_zero j) (x := v) hv
  exact ⟨⟨P, hP⟩, hvP, hsub⟩

/-- The unique singular point of the coordinate-axes wall family is the origin. -/
@[simp] theorem singularSupport_coordinateAxesComplex :
    singularSupport (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ))) = {0} := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := FinitePolyhedralComplex.mem_support.mp
      ((coordinateAxesComplex h).singularSupport_walls_subset_support_codimensionGE hx)
    obtain ⟨hQC, hdim⟩ := FinitePolyhedralComplex.mem_cells_codimensionGE.mp hQ
    have hbot : (affineSpan ℝ Q).direction = ⊥ := Submodule.finrank_eq_zero.mp (by
      rw [Module.finrank_prod, Module.finrank_self] at hdim; omega)
    obtain ⟨σ, hσ, rfl⟩ := FinitePolyhedralComplex.mem_cells_ofArrangement.mp hQC
    have h0 : (0 : ℝ × ℝ) ∈ closure (Convex.signCell (fun j => (axisRow j).toContinuousAffineMap)
        σ) := by rw [Convex.closure_signCell hσ, Convex.mem_weakSignCell]; intro j; simp
    have hm := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hxQ)
      (subset_affineSpan ℝ _ h0)
    rw [hbot, Submodule.mem_bot, vsub_eq_sub, sub_zero] at hm; exact hm
  · rintro _ rfl
    obtain ⟨P, hP0, hPt⟩ := exists_coordinateAxesComplex_wall h (j := true) (v := 0) rfl
    obtain ⟨Q, hQ0, hQf⟩ := exists_coordinateAxesComplex_wall h (j := false) (v := 0) rfl
    refine mem_singularSupport.mpr (Or.inr ⟨P, Q, ?_, hP0, hQ0⟩)
    rw [direction_affineSpan_coordinateAxesComplex_wall_eq_ker h hPt,
      direction_affineSpan_coordinateAxesComplex_wall_eq_ker h hQf]
    exact ker_axisRow_true_ne

/-- Both coordinates of a point off the coordinate walls are nonzero. -/
theorem axisRow_val_ne_zero
    (x : WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ)))) (j : Bool) :
    axisRow j x.val ≠ 0 := fun hj => by
      obtain ⟨P, hxP, _⟩ := exists_coordinateAxesComplex_wall h hj
      exact x.notMem P hxP

/-- A point of `ℝ × ℝ` with both coordinates nonzero lies off every wall of the coordinate axes. -/
def offAxisPoint (v : ℝ × ℝ) (h₁ : v.1 ≠ 0) (h₂ : v.2 ≠ 0) :
    WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ))) where
  val := v
  notMem P hv := by
    have hz := coordinateAxesWallAxis_spec h P hv
    cases hk : coordinateAxesWallAxis h P <;> simp_all
/-- A segment whose endpoints have the same strict sign in one coordinate is admissible. -/
theorem admissibleSegment_coordinateAxesComplex_of_mul_pos
    {x y : WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ)))} {j : Bool}
    (hxy : 0 < axisRow j x.val * axisRow j y.val) : WallComplement.AdmissibleSegment x y := by
  refine (convex_segment x.val y.val).admissibleSegment_of_disjoint_singularSupport ?_
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [singularSupport_coordinateAxesComplex, disjoint_singleton_right, segment_eq_image_lineMap]
  rintro ⟨t, ht, h0⟩; exact axisRow_lineMap_ne_zero hxy ht (by rw [h0, map_zero])

/-- The top edge of the counterclockwise square. -/
def coordinateAxesSquareTop :
    offAxisPoint h (1, 1) one_ne_zero one_ne_zero ⟶
      offAxisPoint h (-1, 1) (by norm_num) one_ne_zero :=
  ⟨admissibleSegment_coordinateAxesComplex_of_mul_pos h (j := true)
    (by norm_num [offAxisPoint])⟩

/-- The left edge of the counterclockwise square. -/
def coordinateAxesSquareLeft :
    offAxisPoint h (-1, 1) (by norm_num) one_ne_zero ⟶
      offAxisPoint h (-1, -1) (by norm_num) (by norm_num) :=
  ⟨admissibleSegment_coordinateAxesComplex_of_mul_pos h (j := false)
    (by norm_num [offAxisPoint])⟩

/-- The bottom edge of the counterclockwise square. -/
def coordinateAxesSquareBottom :
    offAxisPoint h (-1, -1) (by norm_num) (by norm_num) ⟶
      offAxisPoint h (1, -1) one_ne_zero (by norm_num) :=
  ⟨admissibleSegment_coordinateAxesComplex_of_mul_pos h (j := true)
    (by norm_num [offAxisPoint])⟩

/-- The right edge of the counterclockwise square. -/
def coordinateAxesSquareRight :
    offAxisPoint h (1, -1) one_ne_zero (by norm_num) ⟶
      offAxisPoint h (1, 1) one_ne_zero one_ne_zero :=
  ⟨admissibleSegment_coordinateAxesComplex_of_mul_pos h (j := false)
    (by norm_num [offAxisPoint])⟩

/-- The counterclockwise square loop `(1, 1) → (-1, 1) → (-1, -1) → (1, -1) → (1, 1)`. -/
def coordinateAxesSquareLoop :
    AdmissiblePLPath (offAxisPoint h (1, 1) one_ne_zero one_ne_zero)
      (offAxisPoint h (1, 1) one_ne_zero one_ne_zero) :=
  (((coordinateAxesSquareTop h).toPath.cons (coordinateAxesSquareLeft h)).cons
    (coordinateAxesSquareBottom h)).cons (coordinateAxesSquareRight h)

/-- The four edges of the square in traversal order. -/
theorem coordinateAxesSquareLoop_eq :
    coordinateAxesSquareLoop h =
      (((coordinateAxesSquareTop h).toPath.cons (coordinateAxesSquareLeft h)).cons
        (coordinateAxesSquareBottom h)).cons (coordinateAxesSquareRight h) := (rfl)

@[simp] theorem coordinateAxesSquareLoop_vertices :
    (coordinateAxesSquareLoop h).vertices.map WallComplement.val =
      [(1, 1), (-1, 1), (-1, -1), (1, -1), (1, 1)] := by
  rw [coordinateAxesSquareLoop_eq, Quiver.Path.vertices_cons, Quiver.Path.vertices_cons,
    Quiver.Path.vertices_cons, Quiver.Path.vertices_toPath]
  rfl
@[simp] theorem offAxisPoint_val (v : ℝ × ℝ) (h₁ : v.1 ≠ 0) (h₂ : v.2 ≠ 0) :
    (offAxisPoint h v h₁ h₂).val = v := (rfl)

end TauCeti.FinitePolyhedralComplex
