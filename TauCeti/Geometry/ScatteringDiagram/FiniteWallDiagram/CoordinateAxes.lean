/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision
public import TauCeti.Geometry.ScatteringDiagram.FiniteWallDiagram.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.LocalProduct
import TauCeti.Geometry.ScatteringDiagram.WallSubcomplex

/-!
# The commutator wall diagram on the coordinate axes

The coordinate axes of `ℝ × ℝ` form a finite polyhedral complex whose walls are the four closed
half-axes and whose unique singular point is the origin. Labelling horizontal half-axes by `a`
(cooriented by `dy`) and vertical half-axes by `b` (cooriented by `dx`), the counterclockwise
square loop `(1, 1) → (-1, 1) → (-1, -1) → (1, -1) → (1, 1)` has path product `a⁻¹ * b⁻¹ * a * b`,
so the diagram is consistent if and only if `a` and `b` commute.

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

namespace TauCeti.FiniteWallDiagram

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
private theorem axisRow_lineMap_ne_zero {j : Bool} {v w : ℝ × ℝ} {t : ℝ}
    (hvw : 0 < axisRow j v * axisRow j w) (ht : t ∈ Icc (0 : ℝ) 1) :
    axisRow j (AffineMap.lineMap v w t) ≠ 0 := by
  have hl : axisRow j (AffineMap.lineMap v w t) = (1 - t) * axisRow j v + t * axisRow j w := by
    simp [AffineMap.lineMap_apply_module']; ring
  rw [hl]; refine left_ne_zero_of_mul (b := axisRow j v) (ne_of_gt ?_)
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [mul_self_pos.mpr (left_ne_zero_of_mul hvw.ne')]
  · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (mul_self_nonneg (axisRow j v)), mul_pos ht0 hvw]
private theorem axisRow_mul_pos_of_dist_lt {j : Bool} {v θ : ℝ × ℝ}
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

private theorem direction_eq_ker {P : (coordinateAxesComplex h).walls} {j : Bool}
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
  have h1 := direction_eq_ker h (coordinateAxesWallAxis_spec h P); have h2 := direction_eq_ker h hPj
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
    rw [direction_eq_ker h hPt, direction_eq_ker h hQf]; exact ker_axisRow_true_ne

private theorem axisRow_val_ne_zero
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
theorem admissibleSegment_coordinateAxes_of_mul_pos
    {x y : WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ)))} {j : Bool}
    (hxy : 0 < axisRow j x.val * axisRow j y.val) : WallComplement.AdmissibleSegment x y := by
  refine (convex_segment x.val y.val).admissibleSegment_of_disjoint_singularSupport ?_
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
  rw [singularSupport_coordinateAxesComplex, disjoint_singleton_right, segment_eq_image_lineMap]
  rintro ⟨t, ht, h0⟩; exact axisRow_lineMap_ne_zero hxy ht (by rw [h0, map_zero])
/-- The counterclockwise square loop `(1, 1) → (-1, 1) → (-1, -1) → (1, -1) → (1, 1)`. -/
def coordinateAxesSquareLoop :
    AdmissiblePLPath (offAxisPoint h (1, 1) one_ne_zero one_ne_zero)
      (offAxisPoint h (1, 1) one_ne_zero one_ne_zero) :=
  (((Quiver.Hom.toPath (⟨admissibleSegment_coordinateAxes_of_mul_pos h (j := true)
      (by norm_num [offAxisPoint])⟩ :
      offAxisPoint h (1, 1) one_ne_zero one_ne_zero ⟶
        offAxisPoint h (-1, 1) (by norm_num) one_ne_zero)).cons
    (⟨admissibleSegment_coordinateAxes_of_mul_pos h (j := false) (by norm_num [offAxisPoint])⟩ :
      _ ⟶ offAxisPoint h (-1, -1) (by norm_num) (by norm_num))).cons
    (⟨admissibleSegment_coordinateAxes_of_mul_pos h (j := true) (by norm_num [offAxisPoint])⟩ :
      _ ⟶ offAxisPoint h (1, -1) one_ne_zero (by norm_num))).cons
    (⟨admissibleSegment_coordinateAxes_of_mul_pos h (j := false) (by norm_num [offAxisPoint])⟩ :
      _ ⟶ offAxisPoint h (1, 1) one_ne_zero one_ne_zero)
@[simp] theorem coordinateAxesSquareLoop_vertices :
    (coordinateAxesSquareLoop h).vertices.map WallComplement.val =
      [(1, 1), (-1, 1), (-1, -1), (1, -1), (1, 1)] := by
  simp [coordinateAxesSquareLoop, offAxisPoint, Quiver.Path.vertices_cons,
    Quiver.Path.vertices_toPath]
/-- The four-half-axes diagram on `ℝ × ℝ`: horizontal half-axes carry `a` (cooriented by the second
coordinate) and vertical half-axes carry `b` (cooriented by the first coordinate). -/
def coordinateAxes {H : Type*} (a b : H) : FiniteWallDiagram (coordinateAxesComplex h) H where
  normal P := (axisRow (coordinateAxesWallAxis h P)).toLinearMap
  ker_normal P := (direction_eq_ker h (coordinateAxesWallAxis_spec h P)).symm
  label P := cond (coordinateAxesWallAxis h P) a b

@[simp] theorem offAxisPoint_val (v : ℝ × ℝ) (h₁ : v.1 ≠ 0) (h₂ : v.2 ≠ 0) :
    (offAxisPoint h v h₁ h₂).val = v := (rfl)

@[simp] theorem coordinateAxes_normal {H : Type*} (a b : H) (P : (coordinateAxesComplex h).walls) :
    (coordinateAxes h a b).normal P =
      (axisRow (coordinateAxesWallAxis h P)).toLinearMap := (rfl)

@[simp] theorem coordinateAxes_label {H : Type*} (a b : H) (P : (coordinateAxesComplex h).walls) :
    (coordinateAxes h a b).label P = cond (coordinateAxesWallAxis h P) a b := (rfl)

private def axisFactor {H : Type*} [Inv H] [One H] (a b : H) (j : Bool) (v : ℝ × ℝ) : H :=
  if 0 < axisRow j v then (cond j a b)⁻¹ else 1
private theorem axisFactor_eq_of_mul_pos {H : Type*} [Inv H] [One H] (a b : H) {j : Bool}
    {v w : ℝ × ℝ} (hvw : 0 < axisRow j v * axisRow j w) :
    axisFactor a b j v = axisFactor a b j w := by
  simp only [axisFactor]
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hvw.ne') with hv | hv
  · simp [hv.not_gt, (neg_of_mul_pos_right hvw hv.le).not_gt]
  · simp [hv, pos_of_mul_pos_right hvw hv.le]
private theorem signedLabel_eq_axisFactor_mul_inv {H : Type*} [Group H] (a b : H) {j : Bool}
    {u v : ℝ × ℝ} (huv : axisRow j u * axisRow j v < 0) :
    (if 0 < axisRow j (v - u) then (cond j a b)⁻¹ else cond j a b) =
      axisFactor a b j v * (axisFactor a b j u)⁻¹ := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul huv.ne) with hu | hu
  · have hv := pos_of_mul_neg_right huv hu.le
    simp [axisFactor, hu.not_gt, hv, sub_pos.mpr (hu.trans hv)]
  · have hv := neg_of_mul_neg_right huv hu.le
    simp [axisFactor, hu, hv.not_gt, (sub_nonpos.mpr (hv.trans hu).le).not_gt]

private theorem pathProduct_midpoint {H : Type*} [Group H] (a b : H) (j : Bool)
    {x y : WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ)))}
    (e : x ⟶ y) (hxy : 0 < axisRow (!j) x.val * axisRow (!j) y.val)
    (hsum : axisRow j x.val + axisRow j y.val = 0) : (coordinateAxes h a b).pathProduct e.toPath =
      if 0 < axisRow j (y.val - x.val) then (cond j a b)⁻¹ else cond j a b := by
  have hx := axisRow_val_ne_zero h x j; have hy : axisRow j y.val = -axisRow j x.val := by linarith
  have hz : axisRow j (AffineMap.lineMap x.val y.val (1 / 2 : ℝ)) = 0 := by
    simp only [AffineMap.lineMap_apply_module', map_add, map_sub, map_smul, smul_eq_mul]; linarith
  obtain ⟨P, hPmem, hPsub⟩ := exists_coordinateAxesComplex_wall h hz
  have hsingle : crossings x y = {(P, (1 / 2 : ℝ))} := by
    ext ⟨Q, s⟩; simp only [mem_singleton_iff, Prod.mk.injEq]
    refine ⟨fun hs => ?_,
      fun ⟨hQ, ht⟩ => hQ ▸ ht ▸ (mem_crossings _ _ _ _).mpr ⟨by norm_num, hPmem⟩⟩
    have hjQ : coordinateAxesWallAxis h Q = j := by
      by_contra hne; have hz' := coordinateAxesWallAxis_spec h Q ((mem_crossings _ _ _ _).mp hs).2
      rw [Bool.eq_not.mpr hne] at hz'
      exact axisRow_lineMap_ne_zero hxy ((mem_crossings _ _ _ _).mp hs).1 hz'
    have hzs := hjQ ▸ coordinateAxesWallAxis_spec h Q ((mem_crossings _ _ _ _).mp hs).2
    have hs' : s = 1 / 2 := by
      simp only [mem_ofPred_eq, AffineMap.lineMap_apply_module', map_add, map_sub, map_smul,
        smul_eq_mul, hy] at hzs
      linarith [(mul_eq_zero.mp (by linarith : (1 - 2 * s) * axisRow j x.val = 0)).resolve_right hx]
    subst hs'
    refine ⟨(coordinateAxesComplex h).eq_of_mem_wall_of_notMem_singularSupport
      ((mem_crossings _ _ _ _).mp hs).2 hPmem ?_, rfl⟩
    rw [singularSupport_coordinateAxesComplex, mem_singleton_iff]
    intro h0; exact axisRow_lineMap_ne_zero hxy (t := 1 / 2) (by norm_num) (by rw [h0, map_zero])
  rw [(coordinateAxes h a b).pathProduct_toPath_eq_of_crossings_eq_singleton e hsingle]
  simp only [coordinateAxes, coordinateAxesWallAxis_eq_of_subset h hPsub,
    ContinuousLinearMap.coe_coe]

/-- The counterclockwise square loop around the origin has path product `a⁻¹ * b⁻¹ * a * b`. -/
@[simp] theorem pathProduct_coordinateAxes_squareLoop {H : Type*} [Group H] (a b : H) :
    (coordinateAxes h a b).pathProduct (coordinateAxesSquareLoop h) = a⁻¹ * b⁻¹ * a * b := by
  simp only [coordinateAxesSquareLoop, pathProduct_cons]
  rw [pathProduct_midpoint h a b true _ (by norm_num [offAxisPoint]) (by norm_num [offAxisPoint]),
    pathProduct_midpoint h a b false _ (by norm_num [offAxisPoint]) (by norm_num [offAxisPoint]),
    pathProduct_midpoint h a b true _ (by norm_num [offAxisPoint]) (by norm_num [offAxisPoint]),
    pathProduct_midpoint h a b false _ (by norm_num [offAxisPoint]) (by norm_num [offAxisPoint])]
  norm_num [offAxisPoint, mul_assoc]

private theorem coordinateAxes_pathProduct_of_commute {H : Type*} [Group H] {a b : H}
    (hab : Commute a b)
    {x y : WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ)))}
    (p : AdmissiblePLPath x y) : (coordinateAxes h a b).pathProduct p =
      (axisFactor a b true y.val * axisFactor a b false y.val) *
        (axisFactor a b true x.val * axisFactor a b false x.val)⁻¹ := by
  rw [pathProduct_def]
  refine p.lift_crossingWord_eq_mul_inv_of_local (coordinateAxes h a b).normal
    (coordinateAxes h a b).label (F := fun v => axisFactor a b true v * axisFactor a b false v)
    (fun θ hθ => ?_) (fun P θ hθP hθ => ?_)
  · have hθ' (k : Bool) : axisRow k θ ≠ 0 := fun hk => by
      obtain ⟨P, hP, _⟩ := exists_coordinateAxesComplex_wall h hk
      exact hθ P hP
    filter_upwards [Metric.ball_mem_nhds θ (abs_pos.mpr (hθ' true)),
      Metric.ball_mem_nhds θ (abs_pos.mpr (hθ' false))] with v ht hf
    simp only [axisFactor_eq_of_mul_pos a b (axisRow_mul_pos_of_dist_lt ht),
      axisFactor_eq_of_mul_pos a b (axisRow_mul_pos_of_dist_lt hf)]
  · have hθj : axisRow (coordinateAxesWallAxis h P) θ = 0 := coordinateAxesWallAxis_spec h P hθP
    generalize hj : coordinateAxesWallAxis h P = j at hθj
    have hθn : axisRow (!j) θ ≠ 0 := fun hn => by
      rw [singularSupport_coordinateAxesComplex, mem_singleton_iff] at hθ
      apply hθ; cases j <;> simp_all [Prod.ext_iff]
    refine ⟨|axisRow (!j) θ|, abs_pos.mpr hθn, fun u v hu hv ⟨t, ht⟩ => ?_⟩
    have hkeep : 0 < axisRow (!j) u.val * axisRow (!j) v.val := by
      nlinarith [sq_pos_of_ne_zero hθn,
        mul_pos (axisRow_mul_pos_of_dist_lt hu) (axisRow_mul_pos_of_dist_lt hv)]
    have hopp : axisRow j u.val * axisRow j v.val < 0 :=
      (lt_or_gt_of_ne (mul_ne_zero (axisRow_val_ne_zero h u j)
        (axisRow_val_ne_zero h v j))).resolve_right fun hpos =>
        axisRow_lineMap_ne_zero hpos ((mem_crossings _ _ _ _).mp ht).1
          (hj ▸ coordinateAxesWallAxis_spec h P ((mem_crossings _ _ _ _).mp ht).2)
    have hsame := axisFactor_eq_of_mul_pos a b hkeep
    have hcomm (v w : ℝ × ℝ) : Commute (axisFactor a b true v) (axisFactor a b false w) := by
      simp only [axisFactor]; split_ifs <;> simp [hab.inv_inv]
    rw [FinitePolyhedralComplex.crossingLetter_def]
    simp only [apply_ite, map_inv, FreeGroup.lift_apply_of, coordinateAxes, hj,
      ContinuousLinearMap.coe_coe]
    rw [signedLabel_eq_axisFactor_mul_inv a b hopp]
    cases j <;> simp only [Bool.not_false, Bool.not_true] at hsame
    · rw [← hsame, (hcomm u.val v.val).eq, mul_inv_rev, ← (hcomm u.val u.val).inv_inv.eq]; group
    · rw [← hsame]; group

/-- The four-half-axes diagram is consistent if and only if its horizontal and vertical labels
commute. -/
@[simp] theorem isConsistent_coordinateAxes_iff {H : Type*} [Group H] (a b : H) :
    (coordinateAxes h a b).IsConsistent ↔ Commute a b := by
  refine ⟨fun hc => ?_, fun hab => ((coordinateAxes h a b).isConsistent_iff).mpr fun _ _ p q => by
    rw [coordinateAxes_pathProduct_of_commute h hab p,
      coordinateAxes_pathProduct_of_commute h hab q]⟩
  have hloop := (coordinateAxes h a b).isConsistent_iff_loops.mp hc _ (coordinateAxesSquareLoop h)
  rw [pathProduct_coordinateAxes_squareLoop] at hloop
  apply Commute.inv_inv_iff.mp
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [commutatorElement_def, inv_inv] using hloop
end TauCeti.FiniteWallDiagram
