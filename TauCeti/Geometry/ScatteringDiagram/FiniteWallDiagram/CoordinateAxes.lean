/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.AffineSpace.Ordered

public import TauCeti.Geometry.ScatteringDiagram.Path.CoordinateAxes
public import TauCeti.Geometry.ScatteringDiagram.FiniteWallDiagram.Basic
import TauCeti.Geometry.ScatteringDiagram.Path.Crossing.LocalProduct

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

open TauCeti.FinitePolyhedralComplex

variable (h : Toric.IsIntegralLattice ((Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)))

/-- The four-half-axes diagram on `ℝ × ℝ`: horizontal half-axes carry `a` (cooriented by the second
coordinate) and vertical half-axes carry `b` (cooriented by the first coordinate). -/
def coordinateAxes {H : Type*} (a b : H) : FiniteWallDiagram (coordinateAxesComplex h) H :=
  ofNormals (fun P => (coordinateAxesRow (coordinateAxesWallAxis h P)).toLinearMap)
    (fun P => (direction_affineSpan_coordinateAxesComplex_wall_eq_ker h
        (coordinateAxesWallAxis_spec h P)).symm)
    (fun P => cond (coordinateAxesWallAxis h P) a b)

@[simp] theorem coordinateAxes_coorientation {H : Type*} (a b : H)
    (P : (coordinateAxesComplex h).walls) :
    (coordinateAxes h a b).coorientation P =
      rayOfNeZero ℝ (coordinateAxesRow (coordinateAxesWallAxis h P)).toLinearMap
        (ne_zero_of_ker_eq_wall_direction (P := P)
          (direction_affineSpan_coordinateAxesComplex_wall_eq_ker h
            (coordinateAxesWallAxis_spec h P)).symm) := by
  rw [coordinateAxes, ofNormals_coorientation]

@[simp] theorem coordinateAxes_label {H : Type*} (a b : H) (P : (coordinateAxesComplex h).walls) :
    (coordinateAxes h a b).label P = cond (coordinateAxesWallAxis h P) a b := by
  rw [coordinateAxes, ofNormals_label]

private def axisFactor {H : Type*} [Inv H] [One H] (a b : H) (j : Bool) (v : ℝ × ℝ) : H :=
  if 0 < coordinateAxesRow j v then (cond j a b)⁻¹ else 1
private theorem axisFactor_eq_of_mul_pos {H : Type*} [Inv H] [One H] (a b : H) {j : Bool}
    {v w : ℝ × ℝ} (hvw : 0 < coordinateAxesRow j v * coordinateAxesRow j w) :
    axisFactor a b j v = axisFactor a b j w := by
  simp only [axisFactor]
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul hvw.ne') with hv | hv
  · simp [hv.not_gt, (neg_of_mul_pos_right hvw hv.le).not_gt]
  · simp [hv, pos_of_mul_pos_right hvw hv.le]
private theorem signedLabel_eq_axisFactor_mul_inv {H : Type*} [Group H] (a b : H) {j : Bool}
    {u v : ℝ × ℝ} (huv : coordinateAxesRow j u * coordinateAxesRow j v < 0) :
    (if 0 < coordinateAxesRow j (v - u) then (cond j a b)⁻¹ else cond j a b) =
      axisFactor a b j v * (axisFactor a b j u)⁻¹ := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul huv.ne) with hu | hu
  · have hv := pos_of_mul_neg_right huv hu.le
    simp [axisFactor, hu.not_gt, hv, sub_pos.mpr (hu.trans hv)]
  · have hv := neg_of_mul_neg_right huv hu.le
    simp [axisFactor, hu, hv.not_gt, (sub_nonpos.mpr (hv.trans hu).le).not_gt]

private theorem pathProduct_midpoint {H : Type*} [Group H] (a b : H) (j : Bool)
    {x y : WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ)))}
    (e : x ⟶ y) (hxy : 0 < coordinateAxesRow (!j) x.val * coordinateAxesRow (!j) y.val)
    (hsum : coordinateAxesRow j x.val + coordinateAxesRow j y.val = 0) :
    (coordinateAxes h a b).pathProduct e.toPath =
      if 0 < coordinateAxesRow j (y.val - x.val) then (cond j a b)⁻¹ else cond j a b := by
  have hx := coordinateAxesRow_val_ne_zero h x j
  have hz : coordinateAxesRow j (AffineMap.lineMap x.val y.val (1 / 2 : ℝ)) = 0 := by
    simp only [AffineMap.lineMap_apply_module', map_add, map_sub, map_smul, smul_eq_mul]; linarith
  obtain ⟨P, hPmem, hPsub⟩ := exists_coordinateAxesComplex_wall h hz
  have ht : (P, (1 / 2 : ℝ)) ∈ crossings x y :=
    (mem_crossings _ _ _ _).mpr ⟨by norm_num, hPmem⟩
  have hwall : ∀ {Q s}, (Q, s) ∈ crossings x y → Q = P := by
    intro Q s hs
    have hjQ : coordinateAxesWallAxis h Q = j := by
      by_contra hne; have hz' := coordinateAxesWallAxis_spec h Q ((mem_crossings _ _ _ _).mp hs).2
      rw [Bool.eq_not.mpr hne] at hz'
      exact (coordinateAxesRow (!j)).toLinearMap.toAffineMap.apply_lineMap_ne_zero_of_mul_pos hxy
        ((mem_crossings _ _ _ _).mp hs).1 hz'
    have hzs := hjQ ▸ coordinateAxesWallAxis_spec h Q ((mem_crossings _ _ _ _).mp hs).2
    have hne : coordinateAxesRow j x.val ≠ coordinateAxesRow j y.val := by
      intro he; exact hx (by linarith)
    apply (coordinateAxesComplex h).eq_of_mem_crossings e hs
    have heq : s = 1 / 2 := by
      apply AffineMap.lineMap_injective ℝ hne
      rw [Set.mem_ofPred_eq] at hzs
      simpa only [AffineMap.lineMap_apply_module', map_add, map_sub, map_smul, smul_eq_mul]
        using hzs.trans hz.symm
    rwa [heq]
  rw [(coordinateAxes h a b).pathProduct_toPath_eq_of_single_wall
    (fun Q => (coordinateAxesRow (coordinateAxesWallAxis h Q)).toLinearMap)
    (fun Q => ⟨_, coordinateAxes_coorientation h a b Q⟩) e ht hwall]
  simp only [coordinateAxes_label, coordinateAxesWallAxis_eq_of_subset h hPsub,
    ContinuousLinearMap.coe_coe]

/-- The counterclockwise square loop around the origin has path product `a⁻¹ * b⁻¹ * a * b`. -/
@[simp] theorem pathProduct_coordinateAxes_coordinateAxesSquareLoop
    {H : Type*} [Group H] (a b : H) :
    (coordinateAxes h a b).pathProduct (coordinateAxesSquareLoop h) = a⁻¹ * b⁻¹ * a * b := by
  rw [coordinateAxesSquareLoop_def, pathProduct_cons, pathProduct_cons, pathProduct_cons]
  rw [pathProduct_midpoint h a b true _
      (by norm_num [coordinateAxesOffAxisPoint_val]) (by norm_num [coordinateAxesOffAxisPoint_val]),
    pathProduct_midpoint h a b false _
      (by norm_num [coordinateAxesOffAxisPoint_val]) (by norm_num [coordinateAxesOffAxisPoint_val]),
    pathProduct_midpoint h a b true _
      (by norm_num [coordinateAxesOffAxisPoint_val]) (by norm_num [coordinateAxesOffAxisPoint_val]),
    pathProduct_midpoint h a b false _
      (by norm_num [coordinateAxesOffAxisPoint_val]) (by norm_num [coordinateAxesOffAxisPoint_val])]
  norm_num [coordinateAxesOffAxisPoint_val, mul_assoc]

private theorem coordinateAxes_pathProduct_of_commute {H : Type*} [Group H] {a b : H}
    (hab : Commute a b)
    {x y : WallComplement (fun P : (coordinateAxesComplex h).walls => (P : Set (ℝ × ℝ)))}
    (p : AdmissiblePLPath x y) : (coordinateAxes h a b).pathProduct p =
      (axisFactor a b true y.val * axisFactor a b false y.val) *
        (axisFactor a b true x.val * axisFactor a b false x.val)⁻¹ := by
  unfold coordinateAxes
  rw [pathProduct_ofNormals]
  refine p.lift_crossingWord_eq_mul_inv_of_local _ _
    (F := fun v => axisFactor a b true v * axisFactor a b false v)
    (fun θ hθ => ?_) (fun P θ hθP hθ => ?_)
  · have hθ' (k : Bool) : coordinateAxesRow k θ ≠ 0 := fun hk => by
      obtain ⟨P, hP, _⟩ := exists_coordinateAxesComplex_wall h hk
      exact hθ P hP
    filter_upwards [Metric.ball_mem_nhds θ (abs_pos.mpr (hθ' true)),
      Metric.ball_mem_nhds θ (abs_pos.mpr (hθ' false))] with v ht hf
    simp only [axisFactor_eq_of_mul_pos a b (coordinateAxesRow_mul_pos_of_dist_lt ht),
      axisFactor_eq_of_mul_pos a b (coordinateAxesRow_mul_pos_of_dist_lt hf)]
  · have hθj : coordinateAxesRow (coordinateAxesWallAxis h P) θ = 0 :=
      coordinateAxesWallAxis_spec h P hθP
    generalize hj : coordinateAxesWallAxis h P = j at hθj
    have hθn : coordinateAxesRow (!j) θ ≠ 0 := fun hn => by
      rw [singularSupport_coordinateAxesComplex, mem_singleton_iff] at hθ
      apply hθ; cases j <;> simp_all [Prod.ext_iff]
    refine ⟨|coordinateAxesRow (!j) θ|, abs_pos.mpr hθn, fun u v hu hv ⟨t, ht⟩ => ?_⟩
    have hkeep : 0 < coordinateAxesRow (!j) u.val * coordinateAxesRow (!j) v.val := by
      nlinarith [sq_pos_of_ne_zero hθn,
        mul_pos (coordinateAxesRow_mul_pos_of_dist_lt hu) (coordinateAxesRow_mul_pos_of_dist_lt hv)]
    have hopp : coordinateAxesRow j u.val * coordinateAxesRow j v.val < 0 :=
      (lt_or_gt_of_ne (mul_ne_zero (coordinateAxesRow_val_ne_zero h u j)
        (coordinateAxesRow_val_ne_zero h v j))).resolve_right fun hpos =>
        (coordinateAxesRow j).toLinearMap.toAffineMap.apply_lineMap_ne_zero_of_mul_pos hpos
          ((mem_crossings _ _ _ _).mp ht).1
          (hj ▸ coordinateAxesWallAxis_spec h P ((mem_crossings _ _ _ _).mp ht).2)
    have hsame := axisFactor_eq_of_mul_pos a b hkeep
    have hcomm (v w : ℝ × ℝ) : Commute (axisFactor a b true v) (axisFactor a b false w) := by
      simp only [axisFactor]; split_ifs <;> simp [hab.inv_inv]
    rw [FinitePolyhedralComplex.crossingLetter_def]
    simp only [apply_ite, map_inv, FreeGroup.lift_apply_of, hj,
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
  have hloop :=
    (coordinateAxes h a b).isConsistent_iff_pathProduct_eq_one.mp hc _ (coordinateAxesSquareLoop h)
  rw [pathProduct_coordinateAxes_coordinateAxesSquareLoop] at hloop
  apply Commute.inv_inv_iff.mp
  apply commutatorElement_eq_one_iff_commute.mp
  simpa only [commutatorElement_def, inv_inv] using hloop
end TauCeti.FiniteWallDiagram
