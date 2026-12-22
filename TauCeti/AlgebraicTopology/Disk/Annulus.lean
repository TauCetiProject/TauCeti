/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Disk.RadialPush

import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Annulus coordinates on the Euclidean disk

For `0 < d ≤ 1`, a point `w` of the annulus `d ≤ ‖w‖ ≤ 1` of the disk `TopCat.disk k` is
`(d + (1 - d) s) • θ` for a radial parameter `s ∈ [0, 1]` (`TauCeti.TopCat.annulusParam`) and a
direction `θ` on the boundary sphere (`TauCeti.TopCat.annulusDir`). A map on the ball of radius `d`
and a map on the annulus, given in these coordinates, glue to a map on the whole disk when they
agree on the seam `‖w‖ = d` (`TauCeti.TopCat.discGlue`). This is how a homotopy of a small disc
is combined with a deformation of the surrounding annulus, as in cell reattachment arguments.

## Main declarations

* `TauCeti.TopCat.annulusParam`, `TauCeti.TopCat.annulusDir`: the annulus coordinates.
* `TauCeti.TopCat.add_one_sub_mul_annulusParam_smul_annulusDir`: a point of the annulus is
  recovered from its coordinates.
* `TauCeti.TopCat.annulusPoint`: the point with given annulus coordinates, with the round trips
  `TauCeti.TopCat.annulusParam_annulusPoint` and `TauCeti.TopCat.annulusDir_annulusPoint`.
* `TauCeti.TopCat.ballScale`: the scaling of the ball of radius `ρ` onto the disk.
* `TauCeti.TopCat.discGlue`: the gluing of a map on the ball of radius `d` and a map on the
  annulus, with a parameter space `P`.
-/

public section

noncomputable section

open Set Metric unitInterval

universe u

namespace TauCeti.TopCat

variable {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y] {k : ℕ} {d : ℝ}

/-- The radial parameter `s ∈ [0, 1]` of a point `w = (d + (1 - d) s) • θ` of the annulus
`d ≤ ‖w‖ ≤ 1` of the disk. -/
def annulusParam (d : ℝ) (w : TopCat.disk.{u} k) : I :=
  projIcc 0 1 zero_le_one ((‖w.down.val‖ - d) / (1 - d))

/-- The annulus parameter is the rescaled radial coordinate, clipped to
the unit interval. -/
theorem annulusParam_def (d : ℝ) (w : TopCat.disk.{u} k) :
    annulusParam d w = projIcc 0 1 zero_le_one ((‖w.down.val‖ - d) / (1 - d)) :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_annulusParam : Continuous (annulusParam.{u} (k := k) d) :=
  continuous_projIcc.comp (((continuous_norm.comp
    (continuous_subtypeVal.comp continuous_uliftDown)).sub continuous_const).div_const _)

/-- The direction `w / ‖w‖` of a point `w` of the annulus `d ≤ ‖w‖` of the disk, for `0 < d`: the
end of the radial push `TauCeti.TopCat.diskRadialPush` with radius `d`. -/
def annulusDir (hd : 0 < d) (w : {w : TopCat.disk.{u} k // d ≤ ‖w.down.val‖}) :
    TopCat.diskBoundary.{u} k :=
  ULift.up ⟨(diskRadialPush k hd.le (1, w.val)).down.val,
    mem_sphere_zero_iff_norm.2 (norm_diskRadialPush_one hd w.property)⟩

@[continuity, fun_prop]
theorem continuous_annulusDir (hd : 0 < d) : Continuous (annulusDir.{u} (k := k) hd) :=
  continuous_uliftUp.comp ((continuous_subtypeVal.comp (continuous_uliftDown.comp
    ((diskRadialPush k hd.le).continuous.comp
      (continuous_const.prodMk continuous_subtypeVal)))).subtype_mk _)

/-- The direction of `w` is `w / ‖w‖`. -/
theorem coe_annulusDir (hd : 0 < d) (w : {w : TopCat.disk.{u} k // d ≤ ‖w.down.val‖}) :
    ((annulusDir hd w).down : EuclideanSpace ℝ (Fin k)) = ‖w.val.down.val‖⁻¹ • w.val.down.val :=
  coe_diskRadialPush_one_of_le_norm hd w.property

/-- On the `1`-disk, the coordinate of the direction of `w` is the sign `|w|⁻¹ * w` of the
coordinate of `w`. -/
theorem annulusDir_down_apply_zero (hd : 0 < d)
    (w : {w : TopCat.disk.{u} 1 // d ≤ ‖w.down.val‖}) :
    ((annulusDir hd w).down : EuclideanSpace ℝ (Fin 1)) 0 =
      |w.val.down.val 0|⁻¹ * w.val.down.val 0 := by
  rw [coe_annulusDir, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.norm_fin_one]

/-- Viewed in the disk, the direction of `w` is the end of the radial push with radius `d`. -/
theorem diskBoundaryInclusion_annulusDir (hd : 0 < d)
    (w : {w : TopCat.disk.{u} k // d ≤ ‖w.down.val‖}) :
    TopCat.diskBoundaryInclusion k (annulusDir hd w) = diskRadialPush k hd.le (1, w.val) :=
  ULift.ext (Subtype.ext (TopCat.coe_diskBoundaryInclusion_apply_down k _))

/-- A point of the boundary sphere lies in the annulus `d ≤ ‖w‖` for every `d ≤ 1`. -/
theorem le_norm_diskBoundaryInclusion (hd₁ : d ≤ 1) (s : TopCat.diskBoundary.{u} k) :
    d ≤ ‖(TopCat.diskBoundaryInclusion k s).down.val‖ :=
  (norm_diskBoundaryInclusion s).symm ▸ hd₁

/-- The direction of a point of the boundary sphere is the point itself. -/
@[simp]
theorem annulusDir_diskBoundaryInclusion (hd : 0 < d) (s : TopCat.diskBoundary.{u} k)
    (hs : d ≤ ‖(TopCat.diskBoundaryInclusion k s).down.val‖) :
    annulusDir hd ⟨TopCat.diskBoundaryInclusion k s, hs⟩ = s := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_annulusDir, norm_diskBoundaryInclusion, inv_one, one_smul]
  exact (TopCat.coe_diskBoundaryInclusion_apply_down k s).symm

/-- The radius `d + (1 - d) s` of the annulus coordinates of `w` is the norm of `w`. -/
theorem add_one_sub_mul_annulusParam (hd₁ : d ≤ 1) {w : TopCat.disk.{u} k}
    (hw : d ≤ ‖w.down.val‖) : d + (1 - d) * (annulusParam d w : ℝ) = ‖w.down.val‖ := by
  have hw₁ : ‖w.down.val‖ ≤ 1 := mem_closedBall_zero_iff.1 w.down.property
  rcases hd₁.lt_or_eq with hd₁ | rfl
  · have h₀ : 0 ≤ (‖w.down.val‖ - d) / (1 - d) := div_nonneg (by linarith) (by linarith)
    have h₁ : (‖w.down.val‖ - d) / (1 - d) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [annulusParam, coe_projIcc, min_eq_right h₁, max_eq_right h₀]
    field_simp
    ring
  · rw [le_antisymm hw₁ hw]
    ring

/-- A point of the annulus is recovered from its annulus coordinates. -/
theorem add_one_sub_mul_annulusParam_smul_annulusDir (hd : 0 < d) (hd₁ : d ≤ 1)
    (w : {w : TopCat.disk.{u} k // d ≤ ‖w.down.val‖}) :
    (d + (1 - d) * (annulusParam d w.val : ℝ)) • ((annulusDir hd w).down : EuclideanSpace ℝ
        (Fin k)) =
      w.val.down.val := by
  rw [add_one_sub_mul_annulusParam hd₁ w.property, coe_annulusDir, smul_smul,
    mul_inv_cancel₀ (hd.trans_le w.property).ne', one_smul]

/-- On the seam `‖w‖ = d` the radial parameter vanishes. -/
theorem annulusParam_of_norm_eq {w : TopCat.disk.{u} k} (hw : ‖w.down.val‖ = d) :
    annulusParam d w = 0 :=
  projIcc_of_le_left _ (by rw [hw, sub_self, zero_div])

/-- Inside the ball of radius `d` the radial parameter vanishes, for `d ≤ 1`. -/
theorem annulusParam_of_norm_le (hd₁ : d ≤ 1) {w : TopCat.disk.{u} k} (hw : ‖w.down.val‖ ≤ d) :
    annulusParam d w = 0 :=
  projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- On the boundary sphere the radial parameter is `1`, for `d < 1`. -/
theorem annulusParam_of_norm_eq_one (hd₁ : d < 1) {w : TopCat.disk.{u} k}
    (hw : ‖w.down.val‖ = 1) : annulusParam d w = 1 :=
  projIcc_of_right_le _ (by rw [hw, div_self (by linarith)])

/-- The point `(d + (1 - d) s) • θ` of the annulus `d ≤ ‖w‖ ≤ 1` of the disk with annulus
coordinates `s` and `θ`, for `0 ≤ d ≤ 1`. -/
def annulusPoint (hd : 0 ≤ d) (hd₁ : d ≤ 1) (s : I) (θ : TopCat.diskBoundary.{u} k) :
    TopCat.disk.{u} k :=
  ULift.up ⟨(d + (1 - d) * s) • θ.down.val, by
    have h₀ : 0 ≤ d + (1 - d) * s := by nlinarith [s.property.1]
    rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 θ.down.property, mul_one,
      Real.norm_of_nonneg h₀]
    nlinarith [s.property.2]⟩

@[simp]
theorem coe_annulusPoint (hd : 0 ≤ d) (hd₁ : d ≤ 1) (s : I) (θ : TopCat.diskBoundary.{u} k) :
    (annulusPoint hd hd₁ s θ).down.val = (d + (1 - d) * s) • (θ.down : EuclideanSpace ℝ (Fin k)) :=
  (rfl)

@[continuity, fun_prop]
theorem continuous_annulusPoint (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    Continuous fun x : I × TopCat.diskBoundary.{u} k ↦ annulusPoint hd hd₁ x.1 x.2 :=
  continuous_uliftUp.comp (Continuous.subtype_mk (by fun_prop) _)

/-- The norm of the point with annulus coordinates `s` and `θ` is `d + (1 - d) s`. -/
theorem norm_annulusPoint (hd : 0 ≤ d) (hd₁ : d ≤ 1) (s : I) (θ : TopCat.diskBoundary.{u} k) :
    ‖(annulusPoint hd hd₁ s θ).down.val‖ = d + (1 - d) * s := by
  have h₀ : 0 ≤ d + (1 - d) * s := by nlinarith [s.property.1]
  rw [coe_annulusPoint, norm_smul, mem_sphere_zero_iff_norm.1 θ.down.property, mul_one,
    Real.norm_of_nonneg h₀]

/-- The point with annulus coordinates `s` and `θ` lies in the annulus `d ≤ ‖w‖`. -/
theorem le_norm_annulusPoint (hd : 0 ≤ d) (hd₁ : d ≤ 1) (s : I) (θ : TopCat.diskBoundary.{u} k) :
    d ≤ ‖(annulusPoint hd hd₁ s θ).down.val‖ := by
  rw [norm_annulusPoint]
  nlinarith [s.property.1]

/-- The radial parameter of the point with annulus coordinates `s` and `θ` is `s`, for `d < 1`. -/
@[simp]
theorem annulusParam_annulusPoint (hd : 0 ≤ d) (hd₁ : d < 1) (s : I)
    (θ : TopCat.diskBoundary.{u} k) : annulusParam d (annulusPoint hd hd₁.le s θ) = s := by
  have h : (‖(annulusPoint hd hd₁.le s θ).down.val‖ - d) / (1 - d) = s := by
    rw [norm_annulusPoint, div_eq_iff (by linarith)]
    ring
  rw [annulusParam, h, projIcc_val]

/-- The direction of the point with annulus coordinates `s` and `θ` is `θ`, for `0 < d`. -/
@[simp]
theorem annulusDir_annulusPoint (hd : 0 < d) (hd₁ : d ≤ 1) (s : I)
    (θ : TopCat.diskBoundary.{u} k) :
    annulusDir hd ⟨annulusPoint hd.le hd₁ s θ, le_norm_annulusPoint hd.le hd₁ s θ⟩ = θ := by
  have h₀ : 0 < d + (1 - d) * s := by nlinarith [s.property.1]
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_annulusDir, norm_annulusPoint, coe_annulusPoint, smul_smul, inv_mul_cancel₀ h₀.ne',
    one_smul]

/-- The point `d • θ` of a point `θ` of the boundary sphere lies in the ball of radius `d`. -/
theorem smul_diskBoundary_mem_closedBall (hd : 0 ≤ d) (θ : TopCat.diskBoundary.{u} k) :
    d • (θ.down : EuclideanSpace ℝ (Fin k)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) d := by
  rw [mem_closedBall_zero_iff, norm_smul, mem_sphere_zero_iff_norm.1 θ.down.property,
    Real.norm_of_nonneg hd, mul_one]

/-- Scaling by `ρ⁻¹` sends the closed ball of radius `ρ` onto the disk. -/
def ballScale (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ, TopCat.disk.{u} k) :=
  ⟨fun v ↦ ULift.up ⟨ρ⁻¹ • v.val, by
    have h := mem_closedBall_zero_iff.1 v.property
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le]
    calc ρ⁻¹ * ‖v.val‖ ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hρ.le)
      _ = 1 := inv_mul_cancel₀ hρ.ne'⟩, by fun_prop⟩

@[simp]
theorem coe_ballScale_down {ρ : ℝ} (hρ : 0 < ρ) (v : closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ) :
    ((ballScale k hρ v).down : EuclideanSpace ℝ (Fin k)) = ρ⁻¹ • v.val :=
  (rfl)

/-- Scaling by `ρ⁻¹` divides norms by `ρ`. -/
theorem norm_ballScale_down {ρ : ℝ} (hρ : 0 < ρ)
    (v : closedBall (0 : EuclideanSpace ℝ (Fin k)) ρ) :
    ‖((ballScale k hρ v).down : EuclideanSpace ℝ (Fin k))‖ = ‖v.val‖ / ρ := by
  rw [coe_ballScale_down, norm_smul_of_nonneg (inv_nonneg.2 hρ.le), inv_mul_eq_div]

/-- Scaling a ball onto the disk preserves direction, even when the annuli have different
inner radii. -/
theorem annulusDir_ballScale {ρ a b : ℝ} (hρ : 0 < ρ) (ha : 0 < a) (hb : 0 < b)
    {w : TopCat.disk.{u} k} (hw : ‖w.down.val‖ ≤ ρ) (ha' : a ≤ ‖w.down.val‖)
    (hb' : b ≤ ‖(ballScale.{u} k hρ ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩).down.val‖) :
    annulusDir hb ⟨ballScale k hρ ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩, hb'⟩ =
      annulusDir ha ⟨w, ha'⟩ := by
  refine ULift.ext (Subtype.ext ?_)
  rw [coe_annulusDir, coe_annulusDir, coe_ballScale_down]
  exact NormedSpace.normalize_smul_of_pos (inv_pos.mpr hρ) w.down.val

/-- Scaling by `ρ⁻¹` sends the point `ρ • θ` of the sphere of radius `ρ` to the boundary point
`θ` of the disk. -/
@[simp]
theorem ballScale_smul_diskBoundary {ρ : ℝ} (hρ : 0 < ρ) (θ : TopCat.diskBoundary.{u} k) :
    ballScale k hρ ⟨ρ • θ.down.val, smul_diskBoundary_mem_closedBall hρ.le θ⟩ =
      TopCat.diskBoundaryInclusion k θ :=
  ULift.ext (Subtype.ext ((coe_ballScale_down hρ _).trans ((inv_smul_smul₀ hρ.ne' _).trans
    (TopCat.coe_diskBoundaryInclusion_apply_down k θ).symm)))

/-- The function underlying `TauCeti.TopCat.discGlue`. -/
private def discGlueFun (hd : 0 < d) (A : C(P × closedBall (0 : EuclideanSpace ℝ (Fin k)) d, Y))
    (B : C(P × (I × TopCat.diskBoundary.{u} k), Y)) (q : P × TopCat.disk.{u} k) :
    Y :=
  if h : ‖q.2.down.val‖ ≤ d then A (q.1, ⟨q.2.down.val, mem_closedBall_zero_iff.2 h⟩)
  else B (q.1, annulusParam d q.2, annulusDir hd ⟨q.2, (not_le.1 h).le⟩)

private theorem discGlueFun_of_norm_le (hd : 0 < d)
    (A : C(P × closedBall (0 : EuclideanSpace ℝ (Fin k)) d, Y))
    (B : C(P × (I × TopCat.diskBoundary.{u} k), Y)) (p : P)
    {w : TopCat.disk.{u} k} (hw : ‖w.down.val‖ ≤ d) :
    discGlueFun hd A B (p, w) = A (p, ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩) :=
  dite_eq_left hw

private theorem discGlueFun_of_le_norm (hd : 0 < d)
    (A : C(P × closedBall (0 : EuclideanSpace ℝ (Fin k)) d, Y))
    (B : C(P × (I × TopCat.diskBoundary.{u} k), Y))
    (hAB : ∀ p θ, B (p, 0, θ) = A (p, ⟨d • θ.down.val, smul_diskBoundary_mem_closedBall hd.le θ⟩))
    (p : P) {w : TopCat.disk.{u} k} (hw : d ≤ ‖w.down.val‖) :
    discGlueFun hd A B (p, w) = B (p, annulusParam d w, annulusDir hd ⟨w, hw⟩) := by
  by_cases h : ‖w.down.val‖ ≤ d
  · -- On the seam both pieces are given by `A`.
    have hwd : ‖w.down.val‖ = d := le_antisymm h hw
    rw [discGlueFun_of_norm_le hd A B p h, annulusParam_of_norm_eq hwd, hAB]
    congr 2
    refine Subtype.ext ?_
    simp only [coe_annulusDir, ← hwd, smul_smul, mul_inv_cancel₀ (hd.trans_le hw).ne', one_smul]
  · exact dite_eq_right h

/-- Glue a map on the ball of radius `d` of the disk to a map on the annulus `d ≤ ‖w‖ ≤ 1`, given
in the coordinates `(s, θ)` of the point `(d + (1 - d) s) • θ`, when the two agree on the seam.
Both maps may depend continuously on a parameter in `P`. -/
def discGlue (hd : 0 < d) (A : C(P × closedBall (0 : EuclideanSpace ℝ (Fin k)) d, Y))
    (B : C(P × (I × TopCat.diskBoundary.{u} k), Y))
    (hAB : ∀ p θ, B (p, 0, θ) = A (p, ⟨d • θ.down.val, smul_diskBoundary_mem_closedBall hd.le θ⟩)) :
    C(P × TopCat.disk.{u} k, Y) where
  toFun := discGlueFun hd A B
  continuous_toFun := by
    have hn : Continuous fun q : P × TopCat.disk.{u} k ↦ ‖q.2.down.val‖ :=
      continuous_norm.comp (continuous_subtypeVal.comp (continuous_uliftDown.comp continuous_snd))
    have hs : ContinuousOn (discGlueFun hd A B) {q | ‖q.2.down.val‖ ≤ d} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : domRestrict {q | ‖q.2.down.val‖ ≤ d} (discGlueFun hd A B) =
          fun q ↦ A (q.val.1, ⟨q.val.2.down.val, mem_closedBall_zero_iff.2 q.property⟩) :=
        funext fun q ↦ discGlueFun_of_norm_le hd A B _ q.property
      rw [he]
      exact A.continuous.comp (by fun_prop)
    have ht : ContinuousOn (discGlueFun hd A B) {q | d ≤ ‖q.2.down.val‖} := by
      rw [continuousOn_iff_continuous_domRestrict]
      have he : domRestrict {q | d ≤ ‖q.2.down.val‖} (discGlueFun hd A B) =
          fun q ↦ B (q.val.1, annulusParam d q.val.2, annulusDir hd ⟨q.val.2, q.property⟩) :=
        funext fun q ↦ discGlueFun_of_le_norm hd A B hAB _ q.property
      rw [he]
      exact B.continuous.comp (by fun_prop)
    rw [← continuousOn_univ]
    convert hs.union_of_isClosed ht (isClosed_le hn continuous_const)
      (isClosed_le continuous_const hn)
    ext q
    simp [le_total]

/-- On the ball of radius `d` a glued map is its inner piece. -/
theorem discGlue_apply_of_norm_le (hd : 0 < d)
    (A : C(P × closedBall (0 : EuclideanSpace ℝ (Fin k)) d, Y))
    (B : C(P × (I × TopCat.diskBoundary.{u} k), Y))
    (hAB : ∀ p θ, B (p, 0, θ) = A (p, ⟨d • θ.down.val, smul_diskBoundary_mem_closedBall hd.le θ⟩))
    (p : P) {w : TopCat.disk.{u} k} (hw : ‖w.down.val‖ ≤ d) :
    discGlue hd A B hAB (p, w) = A (p, ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩) :=
  discGlueFun_of_norm_le hd A B p hw

/-- On the annulus `d ≤ ‖w‖` a glued map is its outer piece, read in annulus coordinates. -/
theorem discGlue_apply_of_le_norm (hd : 0 < d)
    (A : C(P × closedBall (0 : EuclideanSpace ℝ (Fin k)) d, Y))
    (B : C(P × (I × TopCat.diskBoundary.{u} k), Y))
    (hAB : ∀ p θ, B (p, 0, θ) = A (p, ⟨d • θ.down.val, smul_diskBoundary_mem_closedBall hd.le θ⟩))
    (p : P) {w : TopCat.disk.{u} k} (hw : d ≤ ‖w.down.val‖) :
    discGlue hd A B hAB (p, w) = B (p, annulusParam d w, annulusDir hd ⟨w, hw⟩) :=
  discGlueFun_of_le_norm hd A B hAB p hw

/-- A glued map takes values in a set containing all values of both pieces. -/
theorem discGlue_mem (hd : 0 < d)
    (A : C(P × closedBall (0 : EuclideanSpace ℝ (Fin k)) d, Y))
    (B : C(P × (I × TopCat.diskBoundary.{u} k), Y))
    (hAB : ∀ p θ, B (p, 0, θ) = A (p, ⟨d • θ.down.val, smul_diskBoundary_mem_closedBall hd.le θ⟩))
    {S : Set Y} (hA : ∀ q, A q ∈ S) (hB : ∀ q, B q ∈ S) (q : P × TopCat.disk.{u} k) :
    discGlue hd A B hAB q ∈ S := by
  rcases le_total ‖q.2.down.val‖ d with hw | hw
  · rw [discGlue_apply_of_norm_le hd A B hAB q.1 hw]
    exact hA _
  · rw [discGlue_apply_of_le_norm hd A B hAB q.1 hw]
    exact hB _

/-- On the boundary sphere, a glued map takes values in a set containing the values of the inner
piece on the unit sphere and of the outer piece on the outer circle `s = 1`. -/
theorem discGlue_mem_of_norm_eq_one (hd : 0 < d)
    (A : C(P × closedBall (0 : EuclideanSpace ℝ (Fin k)) d, Y))
    (B : C(P × (I × TopCat.diskBoundary.{u} k), Y))
    (hAB : ∀ p θ, B (p, 0, θ) = A (p, ⟨d • θ.down.val, smul_diskBoundary_mem_closedBall hd.le θ⟩))
    {S : Set Y} (hA : ∀ p (v : closedBall (0 : EuclideanSpace ℝ (Fin k)) d),
      ‖(v : EuclideanSpace ℝ (Fin k))‖ = 1 → A (p, v) ∈ S)
    (hB : ∀ p θ, B (p, 1, θ) ∈ S) (p : P) {w : TopCat.disk.{u} k} (hw : ‖w.down.val‖ = 1) :
    discGlue hd A B hAB (p, w) ∈ S := by
  by_cases h : ‖w.down.val‖ ≤ d
  · rw [discGlue_apply_of_norm_le hd A B hAB p h]
    exact hA _ _ hw
  · have hd₁ : d < 1 := hw ▸ not_le.1 h
    rw [discGlue_apply_of_le_norm hd A B hAB p (not_le.1 h).le,
      annulusParam_of_norm_eq_one hd₁ hw]
    exact hB _ _

end TauCeti.TopCat
