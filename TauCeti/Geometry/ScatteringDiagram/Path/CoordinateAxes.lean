/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.AffineSpace.Ordered

public import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision
public import TauCeti.Geometry.Convex.PolyhedralComplex.HyperplanePair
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
def coordinateAxesRow (j : Bool) : (ℝ × ℝ) →L[ℝ] ℝ :=
  bif j then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ

@[simp] theorem coordinateAxesRow_false_apply (v : ℝ × ℝ) : coordinateAxesRow false v = v.1 := (rfl)
@[simp] theorem coordinateAxesRow_true_apply (v : ℝ × ℝ) : coordinateAxesRow true v = v.2 := (rfl)

private theorem coordinateAxesRow_ne_zero (j : Bool) : (coordinateAxesRow j).toLinearMap ≠ 0 := by
  intro h0
  have := congrArg (fun f : (ℝ × ℝ) →ₗ[ℝ] ℝ => f (1, 1)) h0; cases j <;> simp at this
private theorem ker_coordinateAxesRow_true_ne :
    LinearMap.ker (coordinateAxesRow true).toLinearMap ≠
      LinearMap.ker (coordinateAxesRow false).toLinearMap := by
  intro h
  have h10 : ((1, 0) : ℝ × ℝ) ∈ LinearMap.ker (coordinateAxesRow true).toLinearMap := by simp
  rw [h] at h10; simp at h10
/-- A sufficiently small perturbation preserves the strict sign of a coordinate. -/
theorem coordinateAxesRow_mul_pos_of_dist_lt {j : Bool} {v θ : ℝ × ℝ}
    (hv : dist v θ < |coordinateAxesRow j θ|) :
    0 < coordinateAxesRow j v * coordinateAxesRow j θ := by
  have hd : |coordinateAxesRow j v - coordinateAxesRow j θ| < |coordinateAxesRow j θ| :=
    lt_of_le_of_lt (by
      rw [Prod.dist_eq]
      cases j <;> simp only [coordinateAxesRow_false_apply, coordinateAxesRow_true_apply,
        ← Real.dist_eq]
      exacts [le_max_left _ _, le_max_right _ _]) hv
  rcases lt_trichotomy (coordinateAxesRow j θ) 0 with hn | h0 | hp
  · rw [abs_of_neg hn] at hd
    exact mul_pos_of_neg_of_neg (by linarith [(abs_sub_lt_iff.mp hd).1]) hn
  · exact absurd hd (by simp [h0])
  · rw [abs_of_pos hp] at hd; exact mul_pos (by linarith [(abs_sub_lt_iff.mp hd).2]) hp

variable (h : Toric.IsIntegralLattice ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)))

/-- Both coordinate functionals are rational for the standard lattice `ℤ × ℤ` in `ℝ × ℝ`. -/
theorem isRationalFunctional_coordinateAxesRow (j : Bool) :
    Toric.IsRationalFunctional h (coordinateAxesRow j).toLinearMap := by
  cases j
  · exact (h.eq_realCharacter (φ := (coordinateAxesRow false).toLinearMap)
      (m := LinearMap.fst ℤ ℤ ℤ)
      fun x => by simp) ▸ Toric.IsRationalFunctional.realCharacter h (LinearMap.fst ℤ ℤ ℤ)
  · exact (h.eq_realCharacter (φ := (coordinateAxesRow true).toLinearMap) (m := LinearMap.snd ℤ ℤ ℤ)
      fun x => by simp) ▸ Toric.IsRationalFunctional.realCharacter h (LinearMap.snd ℤ ℤ ℤ)

/-- The finite polyhedral complex obtained by cutting `ℝ × ℝ` along the two coordinate axes. -/
def coordinateAxesComplex : FinitePolyhedralComplex h :=
  hyperplanePairComplex (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (isRationalFunctional_coordinateAxesRow h false) (isRationalFunctional_coordinateAxesRow h true)

/-- The direction of an axis wall is the kernel of its vanishing coordinate. -/
theorem direction_affineSpan_coordinateAxesComplex_wall_eq_ker
    {P : (coordinateAxesComplex h).walls} {j : Bool}
    (hPj : (P : Set (ℝ × ℝ)) ⊆ {v | coordinateAxesRow j v = 0}) :
    (affineSpan ℝ (P : Set (ℝ × ℝ))).direction =
      LinearMap.ker (coordinateAxesRow j).toLinearMap := by
  simpa only [LinearMap.toAffineMap_linear] using
    (coordinateAxesRow j).toLinearMap.toAffineMap.direction_affineSpan_eq_ker_linear
      (by simpa only [LinearMap.toAffineMap_linear] using coordinateAxesRow_ne_zero j)
      (fun _ hx => hPj hx) ((coordinateAxesComplex h).finrank_direction_affineSpan_wall_add_one P)

open Classical in
/-- The coordinate axis containing a wall: `true` for the horizontal axis, `false` for vertical. -/
def coordinateAxesWallAxis (P : (coordinateAxesComplex h).walls) : Bool :=
  decide ((P : Set (ℝ × ℝ)) ⊆ {v | coordinateAxesRow true v = 0})

/-- A wall lies in the kernel of its coordinate functional. -/
theorem coordinateAxesWallAxis_spec (P : (coordinateAxesComplex h).walls) :
    (P : Set (ℝ × ℝ)) ⊆ {v | coordinateAxesRow (coordinateAxesWallAxis h P) v = 0} := by
  classical
  by_cases ht : (P : Set (ℝ × ℝ)) ⊆ {v | coordinateAxesRow true v = 0}
  · simp only [coordinateAxesWallAxis, decide_eq_true ht]; exact ht
  · simp only [coordinateAxesWallAxis, decide_eq_false ht]
    exact (subset_ker_or_subset_ker_of_mem_hyperplanePairComplex_walls
      (isRationalFunctional_coordinateAxesRow h false)
      (isRationalFunctional_coordinateAxesRow h true) P.property).resolve_right ht

/-- The containing axis determines the coordinate functional of a wall. -/
theorem coordinateAxesWallAxis_eq_of_subset {P : (coordinateAxesComplex h).walls} {j : Bool}
    (hPj : (P : Set (ℝ × ℝ)) ⊆ {v | coordinateAxesRow j v = 0}) :
    coordinateAxesWallAxis h P = j := by
  by_contra hne
  have h1 := direction_affineSpan_coordinateAxesComplex_wall_eq_ker h
    (coordinateAxesWallAxis_spec h P)
  have h2 := direction_affineSpan_coordinateAxesComplex_wall_eq_ker h hPj
  cases hk : coordinateAxesWallAxis h P <;> cases j <;>
    simp_all [ker_coordinateAxesRow_true_ne, ker_coordinateAxesRow_true_ne.symm]
/-- Every point on a coordinate axis belongs to a wall along that axis. -/
theorem exists_coordinateAxesComplex_wall {j : Bool} {v : ℝ × ℝ} (hv : coordinateAxesRow j v = 0) :
    ∃ P : (coordinateAxesComplex h).walls, v ∈ (P : Set (ℝ × ℝ)) ∧
      (P : Set (ℝ × ℝ)) ⊆ {w | coordinateAxesRow j w = 0} := by
  have hne : coordinateAxesRow j ≠ 0 :=
    fun he => coordinateAxesRow_ne_zero j (congrArg ContinuousLinearMap.toLinearMap he)
  cases j
  · obtain ⟨P, hP, hvP, hsub⟩ := exists_mem_hyperplanePairComplex_walls_subset_ker_left
      (isRationalFunctional_coordinateAxesRow h false)
      (isRationalFunctional_coordinateAxesRow h true) hne hv
    exact ⟨⟨P, hP⟩, hvP, hsub⟩
  · obtain ⟨P, hP, hvP, hsub⟩ := exists_mem_hyperplanePairComplex_walls_subset_ker_right
      (isRationalFunctional_coordinateAxesRow h false)
      (isRationalFunctional_coordinateAxesRow h true) hne hv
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
    obtain ⟨σ, hσ⟩ := isConical_iff.mp (isConical_hyperplanePairComplex
      (isRationalFunctional_coordinateAxesRow h false)
      (isRationalFunctional_coordinateAxesRow h true)) Q hQC
    have h0 : (0 : ℝ × ℝ) ∈ Q := by rw [← hσ]; exact σ.zero_mem
    have hm := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hxQ)
      (subset_affineSpan ℝ _ h0)
    rw [hbot, Submodule.mem_bot, vsub_eq_sub, sub_zero] at hm; exact hm
  · rintro _ rfl
    obtain ⟨P, hP0, hPt⟩ := exists_coordinateAxesComplex_wall h (j := true) (v := 0) rfl
    obtain ⟨Q, hQ0, hQf⟩ := exists_coordinateAxesComplex_wall h (j := false) (v := 0) rfl
    refine mem_singularSupport.mpr (Or.inr ⟨P, Q, ?_, hP0, hQ0⟩)
    rw [direction_affineSpan_coordinateAxesComplex_wall_eq_ker h hPt,
      direction_affineSpan_coordinateAxesComplex_wall_eq_ker h hQf]
    exact ker_coordinateAxesRow_true_ne

/-- Both coordinates of a point off the coordinate walls are nonzero. -/
theorem coordinateAxesRow_val_ne_zero
    (x : WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ)))) (j : Bool) :
    coordinateAxesRow j x.val ≠ 0 := fun hj => by
      obtain ⟨P, hxP, _⟩ := exists_coordinateAxesComplex_wall h hj
      exact x.notMem P hxP

/-- A point of `ℝ × ℝ` with both coordinates nonzero lies off every wall of the coordinate axes. -/
def coordinateAxesOffAxisPoint (v : ℝ × ℝ) (h₁ : v.1 ≠ 0) (h₂ : v.2 ≠ 0) :
    WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ))) where
  val := v
  notMem P hv := by
    have hz := coordinateAxesWallAxis_spec h P hv
    cases hk : coordinateAxesWallAxis h P <;> simp_all

@[simp] theorem coordinateAxesOffAxisPoint_val (v : ℝ × ℝ) (h₁ : v.1 ≠ 0) (h₂ : v.2 ≠ 0) :
    (coordinateAxesOffAxisPoint h v h₁ h₂).val = v := (rfl)

/-- A segment whose endpoints have the same strict sign in one coordinate is admissible. -/
theorem admissibleSegment_coordinateAxesComplex_of_mul_pos
    {x y : WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ)))} {j : Bool}
    (hxy : 0 < coordinateAxesRow j x.val * coordinateAxesRow j y.val) :
    WallComplement.AdmissibleSegment x y := by
  refine (convex_segment x.val y.val).admissibleSegment_of_disjoint_singularSupport ?_
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [singularSupport_coordinateAxesComplex, disjoint_singleton_right, segment_eq_image_lineMap]
  rintro ⟨t, ht, h0⟩
  exact (coordinateAxesRow j).toLinearMap.toAffineMap.apply_lineMap_ne_zero_of_mul_pos hxy ht
    (by rw [h0]; exact map_zero (coordinateAxesRow j))

/-- The top edge of the counterclockwise square. -/
def coordinateAxesSquareTop :
    coordinateAxesOffAxisPoint h (1, 1) one_ne_zero one_ne_zero ⟶
      coordinateAxesOffAxisPoint h (-1, 1) (by norm_num) one_ne_zero :=
  ⟨admissibleSegment_coordinateAxesComplex_of_mul_pos h (j := true)
    (by norm_num [coordinateAxesOffAxisPoint_val])⟩

/-- The left edge of the counterclockwise square. -/
def coordinateAxesSquareLeft :
    coordinateAxesOffAxisPoint h (-1, 1) (by norm_num) one_ne_zero ⟶
      coordinateAxesOffAxisPoint h (-1, -1) (by norm_num) (by norm_num) :=
  ⟨admissibleSegment_coordinateAxesComplex_of_mul_pos h (j := false)
    (by norm_num [coordinateAxesOffAxisPoint_val])⟩

/-- The bottom edge of the counterclockwise square. -/
def coordinateAxesSquareBottom :
    coordinateAxesOffAxisPoint h (-1, -1) (by norm_num) (by norm_num) ⟶
      coordinateAxesOffAxisPoint h (1, -1) one_ne_zero (by norm_num) :=
  ⟨admissibleSegment_coordinateAxesComplex_of_mul_pos h (j := true)
    (by norm_num [coordinateAxesOffAxisPoint_val])⟩

/-- The right edge of the counterclockwise square. -/
def coordinateAxesSquareRight :
    coordinateAxesOffAxisPoint h (1, -1) one_ne_zero (by norm_num) ⟶
      coordinateAxesOffAxisPoint h (1, 1) one_ne_zero one_ne_zero :=
  ⟨admissibleSegment_coordinateAxesComplex_of_mul_pos h (j := false)
    (by norm_num [coordinateAxesOffAxisPoint_val])⟩

/-- The counterclockwise square loop `(1, 1) → (-1, 1) → (-1, -1) → (1, -1) → (1, 1)`. -/
def coordinateAxesSquareLoop :
    AdmissiblePLPath (coordinateAxesOffAxisPoint h (1, 1) one_ne_zero one_ne_zero)
      (coordinateAxesOffAxisPoint h (1, 1) one_ne_zero one_ne_zero) :=
  (((coordinateAxesSquareTop h).toPath.cons (coordinateAxesSquareLeft h)).cons
    (coordinateAxesSquareBottom h)).cons (coordinateAxesSquareRight h)

/-- The four edges of the square in traversal order. -/
theorem coordinateAxesSquareLoop_def :
    coordinateAxesSquareLoop h =
      (((coordinateAxesSquareTop h).toPath.cons (coordinateAxesSquareLeft h)).cons
        (coordinateAxesSquareBottom h)).cons (coordinateAxesSquareRight h) := (rfl)

@[simp] theorem coordinateAxesSquareLoop_vertices :
    (coordinateAxesSquareLoop h).vertices.map WallComplement.val =
      [(1, 1), (-1, 1), (-1, -1), (1, -1), (1, 1)] := by
  rw [coordinateAxesSquareLoop_def, Quiver.Path.vertices_cons, Quiver.Path.vertices_cons,
    Quiver.Path.vertices_cons, Quiver.Path.vertices_toPath]
  simp [coordinateAxesOffAxisPoint_val]

end TauCeti.FinitePolyhedralComplex
