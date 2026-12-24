/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.ExteriorPower.FrameWedge

import Mathlib.Algebra.Order.AbsoluteValue.Int
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Analysis.ExteriorPower.Nonarchimedean
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Topology.Algebra.Plucker

/-!
# Normalization of a frame by a maximal minor

The Plücker coordinates of the columns in any finite ordered basis give the coordinates of
`LinearMap.frameWedge` in the corresponding exterior basis.
For an injective frame, `Function.Injective.exists_normalized_frame` selects a minor
of maximum norm. Its inverse gives a change of coordinates. The selected rows give
a left inverse of the new frame. The new Plücker coordinates have norm one.

`Function.LeftInverse.norm_le_of_normalized_frame` bounds the operator norm of
the normalized frame by the number of columns times the norm of the inverse
coordinate map. A projection along a nonzero vector makes all Plücker coordinates
vanish exactly when the range of the original injective frame contains the vector.

## References

* N. A. Shah, *Unipotent flows on homogeneous spaces*, Ph.D. thesis,
  Tata Institute of Fundamental Research, 1994, Notations 2.15 and 2.17,
  pp. 22–23, and Proposition 2.24, pp. 25–26.
-/

public section

open Set Set.powersetCard Module Matrix TauCeti

section

variable {𝕜 ι : Type*} [NormedField 𝕜] [LinearOrder ι] [Fintype ι] {k : ℕ}
  {x : Matrix (Fin k) ι 𝕜}

private theorem norm_entry_le_of_submatrix_eq_one {e : Fin k → ι}
    (h : x.submatrix id e = 1) (i : Fin k) (j : ι) :
    ‖x i j‖ ≤ ‖plucker x.row‖ := by
  have he : x.submatrix id (Function.update e i j) =
      (x.submatrix id e).updateCol i (fun a ↦ x a j) := by
    ext a b
    simpa only [Matrix.updateCol_apply, Matrix.submatrix_apply, id_eq, Function.comp_apply,
      Function.update_apply] using congrFun (Function.comp_update (x a) e i j) b
  have hb := (NormedField.toAbsoluteValue 𝕜).det_submatrix_le_iSup_plucker x
    (Function.update e i j)
  rw [he, h, ← Matrix.cramer_apply, Matrix.cramer_one] at hb
  exact hb.trans (Real.iSup_le (fun s ↦ norm_le_pi_norm (plucker x.row) s) (norm_nonneg _))

end

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup R] [NormedSpace 𝕜 R]
  {k : ℕ} {B : (Fin k → 𝕜) →L[𝕜] R} [CompleteSpace 𝕜]
  {ι : Type*} [Fintype ι] [LinearOrder ι] (b : Module.Basis ι 𝕜 R)

namespace TauCeti

/-- Project to the selected ambient coordinates in increasing order. -/
noncomputable def selectedRows (s : powersetCard ι k) :
    R →L[𝕜] (Fin k → 𝕜) :=
  (Pi.compRightL 𝕜 (fun _ ↦ 𝕜) (ofFinEmbEquiv.symm s)).comp
    b.equivFunL.toContinuousLinearMap

/-- The selected entry is the corresponding ambient coordinate. -/
@[simp] theorem selectedRows_apply (s : powersetCard ι k) (x : R) (i : Fin k) :
    selectedRows b s x i = b.coord (ofFinEmbEquiv.symm s i) x := by
  simp [selectedRows]

/-- The underlying linear map reads the selected coordinate forms. -/
@[simp] theorem selectedRows_toLinearMap (s : powersetCard ι k) :
    (selectedRows b s).toLinearMap =
      LinearMap.pi fun i ↦ b.coord (ofFinEmbEquiv.symm s i) := by
  ext x i
  simp

/-- All coordinate projections have a common operator norm bound. -/
theorem norm_selectedRows_le (s : powersetCard ι k) :
    ‖selectedRows b s‖ ≤ ‖b.equivFunL.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have he : selectedRows b s x = b.equivFunL x ∘ ofFinEmbEquiv.symm s :=
    funext fun i ↦ by simp
  rw [he]
  exact (pi_norm_comp_le (b.equivFunL x) (ofFinEmbEquiv.symm s)).trans
    (b.equivFunL.toContinuousLinearMap.le_opNorm x)

end TauCeti

/-- Each Plücker coordinate is the determinant of the selected rows of the frame. -/
theorem ContinuousLinearMap.plucker_eq_det_selectedRows_comp
    (B : (Fin k → 𝕜) →L[𝕜] R) (s : powersetCard ι k) :
    plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1))) s =
      LinearMap.det ((selectedRows b s).comp B).toLinearMap := by
  rw [ContinuousLinearMap.toLinearMap_comp, selectedRows_toLinearMap]
  exact LinearMap.plucker_eq_det_pi_coord_comp b B.toLinearMap s

open ContinuousLinearMap (plucker_eq_det_selectedRows_comp)

omit [Fintype ι] in
/-- The Plücker coordinates depend continuously on the frame. -/
theorem ContinuousLinearMap.continuous_plucker [Finite ι] :
    Continuous (fun B : (Fin k → 𝕜) →L[𝕜] R ↦
      plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1)))) := by
  let := Fintype.ofFinite ι
  refine TauCeti.continuous_plucker.comp (continuous_pi fun i ↦ ?_)
  exact b.equivFunL.continuous.comp
    (continuous_id.clm_apply (continuous_const (y := Pi.single i 1)))

variable {b}

open scoped Matrix.Norms.Operator in
/-- An identity minor bounds the operator norm in terms of the Plücker coordinates. -/
theorem Function.LeftInverse.norm_le_mul_norm_plucker {s : powersetCard ι k}
    (hl : Function.LeftInverse (selectedRows b s) B) :
    ‖B‖ ≤ k * ‖plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1)))‖ *
      ‖b.equivFunL.symm.toContinuousLinearMap‖ := by
  let x : Matrix (Fin k) ι 𝕜 :=
    Matrix.of fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1))
  have hx : x.submatrix id (ofFinEmbEquiv.symm s) = 1 := by
    ext i j
    have h := congrFun (hl (Pi.single i 1)) j
    rw [selectedRows_apply, Module.Basis.coord_apply] at h
    simpa only [x, Matrix.submatrix_apply, id_eq, Matrix.of_apply, ContinuousLinearMap.coe_coe,
      Module.Basis.equivFun_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  let e := b.equivFunL
  let F := e.toContinuousLinearMap.comp B
  have ha : ‖LinearMap.toMatrix' F.toLinearMap‖ ≤
      Fintype.card (Fin k) * ‖plucker x.row‖ := by
    apply Matrix.linfty_opNorm_le_card_mul_of_norm_apply_le (norm_nonneg _)
    intro j i
    rw [LinearMap.toMatrix'_apply]
    have hentry : F.toLinearMap (Pi.single i 1) j = x i j := by
      simp only [F, e, x, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Module.Basis.equivFunL_apply, Module.Basis.equivFun_apply,
        Matrix.of_apply]
    rw [hentry]
    exact norm_entry_le_of_submatrix_eq_one hx i j
  rw [Fintype.card_fin] at ha
  have hf : ‖F‖ ≤ k * ‖plucker x.row‖ := by
    refine F.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) fun v ↦ ?_
    have h := Matrix.linfty_opNorm_mulVec (LinearMap.toMatrix' F.toLinearMap) v
    rw [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe] at h
    exact h.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg v))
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
theorem Function.LeftInverse.norm_le_of_normalized_frame {s : powersetCard ι k}
    (hl : Function.LeftInverse (selectedRows b s) B)
    (hm : ‖plucker (fun i ↦ b.equivFun (B.toLinearMap (Pi.single i 1)))‖ = 1) :
    ‖B‖ ≤ k * ‖b.equivFunL.symm.toContinuousLinearMap‖ := by
  simpa only [hm, mul_one] using hl.norm_le_mul_norm_plucker

/-- Choose a maximal minor of an injective frame and invert it. The resulting frame
has the same range, has an identity minor and has Plücker coordinates of norm one. -/
theorem Function.Injective.exists_normalized_frame (hi : Function.Injective B)
    (b : Module.Basis ι 𝕜 R) :
    ∃ (s : powersetCard ι k) (D : (Fin k → 𝕜) →L[𝕜] R),
      Function.LeftInverse (selectedRows b s) D ∧
      LinearMap.range D.toLinearMap = LinearMap.range B.toLinearMap ∧
      B = D.comp ((selectedRows b s).comp B) ∧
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
  set T := (selectedRows b s).comp B with hT
  let e := T.toContinuousLinearEquivOfDetNeZero hn
  set D := B.comp e.symm.toContinuousLinearMap with hD
  have hl : Function.LeftInverse (selectedRows b s) D := by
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
  rw [hT, ContinuousLinearMap.toLinearMap_comp, LinearMap.plucker_comp_eq_smul, norm_smul,
    ← plucker_eq_det_selectedRows_comp, he] at hh
  exact mul_left_cancel₀ hp.ne' (hh.symm.trans (mul_one _).symm)

omit [Fintype ι] in
/-- Project along a nonzero vector. The Plücker coordinates of the projected frame
vanish precisely when the range of the original injective frame contains the vector. -/
theorem Ne.exists_plucker_comp_eq_zero_iff_mem_range [Finite ι] {v : R} (hv : v ≠ 0)
    (b : Module.Basis ι 𝕜 R) :
    ∃ L : R →L[𝕜] R, ∀ {k : ℕ} (B : (Fin k → 𝕜) →L[𝕜] R), Function.Injective B →
      (plucker (fun i ↦ b.equivFun ((L.comp B).toLinearMap (Pi.single i 1))) = 0 ↔
        v ∈ LinearMap.range B.toLinearMap) := by
  let := Fintype.ofFinite ι
  have : FiniteDimensional 𝕜 R := b.finiteDimensional_of_finite
  obtain ⟨W, hW⟩ := (Submodule.span 𝕜 {v}).exists_isCompl
  let P := W.projection (Submodule.span 𝕜 {v}) hW.symm
  refine ⟨P.toContinuousLinearMap, ?_⟩
  intro k B hi
  have hker : LinearMap.ker P = Submodule.span 𝕜 {v} := Submodule.ker_projection hW.symm
  rw [← not_iff_not, ← ne_eq, LinearMap.plucker_ne_zero_iff,
    ← Submodule.disjoint_span_singleton' hv, ← hker, LinearMap.disjoint_ker_iff_injOn]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_range]
  exact ⟨Function.Injective.injOn_range, fun h ↦ (h.injective_iff _ Set.Subset.rfl).mpr hi⟩
