/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.ExteriorPower.FrameWedge

import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import TauCeti.Analysis.ExteriorPower.Plucker
import TauCeti.Analysis.Normed.Operator.RingOpNorm
import TauCeti.Topology.Algebra.Plucker

/-!
# Normalization of a frame by a maximal minor

The imported theorem `LinearMap.equivFun_frameWedge` identifies the Plücker coordinates
of a frame with the coordinates of its exterior product.

`Module.Basis.selectedRows` projects continuously to the chosen ambient coordinates.
`Module.Basis.norm_selectedRows_le` bounds the operator norm uniformly over all choices
of rows. By `ContinuousLinearMap.continuous_plucker`, the Plücker coordinates depend
continuously on the frame.

In a Hausdorff topological vector space over a complete nontrivially normed field,
`Function.Injective.exists_normalized_frame` selects a minor of maximum norm for an
injective frame. Its inverse gives a change of coordinates. The selected rows give
a left inverse of the new frame. The new Plücker coordinates have norm one.

If the ambient space has a norm, `Function.LeftInverse.norm_le_mul_norm_plucker`
bounds the operator norm of a frame with an identity minor in terms of its Plücker
coordinates. For a normalized frame,
`Function.LeftInverse.norm_le_of_norm_plucker_eq_one` gives a bound by the number of
columns times the norm of the inverse coordinate map.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Notations 2.15 and 2.17,
  pp. 22–23, and Proposition 2.24, pp. 25–26.
-/

public section

open Set Set.powersetCard Module Matrix TauCeti

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {k : ℕ} {ι : Type*} [LinearOrder ι]

section

variable [AddCommGroup R] [Module 𝕜 R] [TopologicalSpace R] [IsTopologicalAddGroup R]
  [ContinuousSMul 𝕜 R] [T2Space R]

section

variable [Finite ι] (b : Module.Basis ι 𝕜 R)

namespace Module.Basis

/-- Project to the selected ambient coordinates in increasing order. -/
noncomputable def selectedRows (s : powersetCard ι k) :
    R →L[𝕜] (Fin k → 𝕜) :=
  (Pi.compRightL 𝕜 (fun _ ↦ 𝕜) (ofFinEmbEquiv.symm s)).comp
    b.equivFunL.toContinuousLinearMap

/-- The selected entry is the corresponding ambient coordinate. -/
@[simp] theorem selectedRows_apply (s : powersetCard ι k) (x : R) (i : Fin k) :
    b.selectedRows s x i = b.coord (ofFinEmbEquiv.symm s i) x := by
  simp [selectedRows]

/-- The underlying linear map reads the selected coordinate forms. -/
@[simp] theorem selectedRows_toLinearMap (s : powersetCard ι k) :
    (b.selectedRows s).toLinearMap =
      LinearMap.pi fun i ↦ b.coord (ofFinEmbEquiv.symm s i) := by
  ext x i
  simp

end Module.Basis

/-- Each Plücker coordinate is the determinant of the selected rows of the frame. -/
theorem ContinuousLinearMap.plucker_eq_det_selectedRows_comp
    (B : (Fin k → 𝕜) →L[𝕜] R) (s : powersetCard ι k) :
    plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1))) s =
      LinearMap.det ((b.selectedRows s).comp B).toLinearMap := by
  rw [ContinuousLinearMap.toLinearMap_comp, Module.Basis.selectedRows_toLinearMap]
  exact LinearMap.plucker_eq_det_pi_coord_comp b B.toLinearMap s

/-- The Plücker coordinates depend continuously on the frame. -/
theorem ContinuousLinearMap.continuous_plucker :
    Continuous (fun B : (Fin k → 𝕜) →L[𝕜] R ↦
      plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1)))) := by
  refine TauCeti.continuous_plucker.comp (continuous_pi fun i ↦ ?_)
  exact b.equivFunL.continuous.comp
    (continuous_eval_const (F := (Fin k → 𝕜) →L[𝕜] R) (Pi.single i 1))

end

variable [Fintype ι] {B : (Fin k → 𝕜) →L[𝕜] R}

open ContinuousLinearMap (plucker_eq_det_selectedRows_comp)

/-- Choose a maximal minor of an injective frame and invert it. The resulting frame
has the same range, has an identity minor and has Plücker coordinates of norm one. -/
theorem Function.Injective.exists_normalized_frame (hi : Function.Injective B)
    (b : Module.Basis ι 𝕜 R) :
    ∃ (s : powersetCard ι k) (D : (Fin k → 𝕜) →L[𝕜] R),
      Function.LeftInverse (b.selectedRows s) D ∧
      LinearMap.range D.toLinearMap = LinearMap.range B.toLinearMap ∧
      B = D.comp ((b.selectedRows s).comp B) ∧
      ‖plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1))) s‖ =
        ‖plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1)))‖ ∧
      ‖plucker (fun i ↦ b.equivFun (D.toLinearMap (Pi.single i 1)))‖ = 1 := by
  let x : Matrix (Fin k) ι 𝕜 :=
    Matrix.of fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1))
  have hne : plucker x.row ≠ 0 := by
    simpa only [x, Matrix.row_of] using
      (LinearMap.plucker_ne_zero_iff b (B := B.toLinearMap)).mpr hi
  have := (Function.ne_iff.mp hne).nonempty
  obtain ⟨s, he⟩ := (IsGreatest.pi_norm (plucker x.row)).1
  have hp := norm_pos_iff.mpr hne
  have hn := norm_pos_iff.mp (hp.trans_eq he.symm : 0 < ‖plucker x.row s‖)
  simp only [x, Matrix.row_of] at hn he hp
  rw [plucker_eq_det_selectedRows_comp] at hn
  set T := (b.selectedRows s).comp B with hT
  let e := T.toContinuousLinearEquivOfDetNeZero hn
  set D := B.comp e.symm.toContinuousLinearMap with hD
  have hl : Function.LeftInverse (b.selectedRows s) D := by
    intro z
    simpa only [e, T, D, ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] using e.apply_symm_apply z
  have hB : B = D.comp T := by
    simpa only [e, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero] using
      ((e.eq_comp_toContinuousLinearMap_symm D B).mp hD).symm
  refine ⟨s, D, hl, ?_, hB, he, ?_⟩
  · rw [hD, ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap, LinearEquiv.range_comp]
  have hh := congrArg (fun F : (Fin k → 𝕜) →L[𝕜] R ↦
    ‖plucker (fun i ↦ b.equivFun (F.toLinearMap (Pi.single i 1)))‖) hB
  rw [hT, ContinuousLinearMap.toLinearMap_comp, LinearMap.plucker_comp_eq_det_smul, norm_smul,
    ← plucker_eq_det_selectedRows_comp, he] at hh
  exact mul_left_cancel₀ hp.ne' (hh.symm.trans (mul_one _).symm)

end

variable [NormedAddCommGroup R] [NormedSpace 𝕜 R] [Fintype ι]
  (b : Module.Basis ι 𝕜 R) {B : (Fin k → 𝕜) →L[𝕜] R}

/-- All coordinate projections have a common operator norm bound. -/
theorem Module.Basis.norm_selectedRows_le (s : powersetCard ι k) :
    ‖b.selectedRows s‖ ≤ ‖b.equivFunL.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have he : b.selectedRows s x = b.equivFunL x ∘ ofFinEmbEquiv.symm s :=
    funext fun i ↦ by simp
  rw [he]
  exact (pi_norm_comp_le (b.equivFunL x) (ofFinEmbEquiv.symm s)).trans
    (b.equivFunL.toContinuousLinearMap.le_opNorm x)

variable {b}

/-- An identity minor bounds the operator norm in terms of the Plücker coordinates. -/
theorem Function.LeftInverse.norm_le_mul_norm_plucker {s : powersetCard ι k}
    (hl : Function.LeftInverse (b.selectedRows s) B) :
    ‖B‖ ≤ k * ‖plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1)))‖ *
      ‖b.equivFunL.symm.toContinuousLinearMap‖ := by
  let x : Matrix (Fin k) ι 𝕜 :=
    Matrix.of fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1))
  have hx : x.submatrix id (ofFinEmbEquiv.symm s) = 1 := by
    ext i j
    have h := congrFun (hl (Pi.single i 1)) j
    rw [Module.Basis.selectedRows_apply, Module.Basis.coord_apply] at h
    simpa only [x, Matrix.submatrix_apply, id_eq, Matrix.of_apply, ContinuousLinearMap.coe_coe,
      Module.Basis.equivFun_apply, Matrix.one_eq_pi_single] using h
  let e := b.equivFunL
  let F := e.toContinuousLinearMap.comp B
  have hf : ‖F‖ ≤ k * ‖plucker x.row‖ := by
    suffices h : ‖F‖ ≤ Fintype.card (Fin k) * ‖plucker x.row‖ by
      simpa only [Fintype.card_fin] using h
    refine F.ringOpNorm_eq_opNorm.symm.trans_le ?_
    refine F.ringOpNorm_le_card_mul_of_norm_apply_single_le fun i ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_
    have hentry : F (Pi.single i 1) j = x i j := by
      simp only [F, e, x, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Module.Basis.equivFunL_apply, Module.Basis.equivFun_apply,
        Matrix.of_apply]
    rw [hentry]
    have hb := (NormedField.toAbsoluteValue 𝕜).apply_le_iSup_plucker_of_submatrix_eq_one hx i j
    simp only [NormedField.toAbsoluteValue_apply] at hb
    exact hb.trans (Real.iSup_le (fun t ↦ norm_le_pi_norm (plucker x.row) t) (norm_nonneg _))
  have he : e.symm.toContinuousLinearMap.comp F = B :=
    ((ContinuousLinearEquiv.eq_toContinuousLinearMap_symm_comp (e₁₂ := e) B F).mpr rfl).symm
  calc
    ‖B‖ = ‖e.symm.toContinuousLinearMap.comp F‖ := by rw [he]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖F‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (k * ‖plucker x.row‖) :=
      mul_le_mul_of_nonneg_left hf (norm_nonneg _)
    _ = _ := by
      simpa only [x, Matrix.row_of] using
        mul_comm ‖e.symm.toContinuousLinearMap‖ (k * ‖plucker x.row‖)

/-- A frame normalized by a maximal minor has uniformly bounded norm. -/
theorem Function.LeftInverse.norm_le_of_norm_plucker_eq_one {s : powersetCard ι k}
    (hl : Function.LeftInverse (b.selectedRows s) B)
    (hm : ‖plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1)))‖ = 1) :
    ‖B‖ ≤ k * ‖b.equivFunL.symm.toContinuousLinearMap‖ := by
  simpa only [hm, mul_one] using hl.norm_le_mul_norm_plucker
