/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Group.Pi
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Pi

/-!
# Determinant coordinates for tangent frames

For an injective frame, `Function.Injective.exists_normalized_frame` selects a minor
of maximum norm. Its inverse gives a change of coordinates. The selected rows give
a left inverse for the new frame. All entries of this frame have norm at most one.

The coordinates of `ContinuousLinearMap.frameWedge` are the ordered minors.
`Function.Injective.range_eq_of_frameWedge_eq` recovers the range of an injective frame
from its wedge. This last result also applies in infinite dimension.

## References

For the application to homogeneous orbits, see N. A. Shah (1994), Notations 2.15 and
2.17, pp. 22–23, and Proposition 2.24, pp. 25–26. The wedge coordinates work over any
field. The norm estimates use a complete nontrivially normed field.
-/

public section

open Set Module Matrix

/-- A selection of ambient coordinates, with repetitions allowed. -/
abbrev TauCeti.RowSelection (𝕜 R : Type*) [Field 𝕜] [AddCommGroup R] [Module 𝕜 R] (k : ℕ) :=
  Fin k → Fin (finrank 𝕜 R)

namespace TauCeti

section

variable {𝕜 R : Type*} [Field 𝕜] [AddCommGroup R] [Module 𝕜 R] [FiniteDimensional 𝕜 R] {k : ℕ}

/-- All ordered minors as linear coordinates on the exterior power.
The increasing selections already give a basis of the dual space. -/
noncomputable def wedgeCoordinates (𝕜 R : Type*) [Field 𝕜] [AddCommGroup R]
    [Module 𝕜 R] [FiniteDimensional 𝕜 R] (k : ℕ) :
    (⋀[𝕜]^k R) →ₗ[𝕜] (RowSelection 𝕜 R k → 𝕜) :=
  LinearMap.pi fun r ↦ exteriorPower.pairingDual 𝕜 R k
    (exteriorPower.ιMulti 𝕜 k (fun j ↦ (finBasis 𝕜 R).coord (r j)))

/-- Evaluate a wedge against the selected coordinate forms. -/
theorem wedgeCoordinates_apply (w : ⋀[𝕜]^k R) (r : RowSelection 𝕜 R k) :
    wedgeCoordinates 𝕜 R k w r = exteriorPower.pairingDual 𝕜 R k
      (exteriorPower.ιMulti 𝕜 k (fun j ↦ (finBasis 𝕜 R).coord (r j))) w := (rfl)

/-- The exterior coordinates distinguish the signs as well as the sizes of wedges. -/
theorem wedgeCoordinates_injective : Function.Injective (wedgeCoordinates 𝕜 R k) := by
  intro v w hv
  apply ((finBasis 𝕜 R).exteriorPower k).repr.injective
  ext s
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_repr_apply]
  exact congrFun hv (fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm s j)

end

end TauCeti

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup R] [NormedSpace 𝕜 R]
  {k : ℕ} {B : (Fin k → 𝕜) →L[𝕜] R}

namespace TauCeti

/-- The coordinates of the fixed ambient basis. -/
noncomputable def ambientCoordinates (𝕜 R : Type*) [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup R] [NormedSpace 𝕜 R] [FiniteDimensional 𝕜 R] :
    R ≃L[𝕜] (Fin (finrank 𝕜 R) → 𝕜) :=
  (finBasis 𝕜 R).equivFunL

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 R]

/-- Ambient coordinates evaluate the coordinate forms of the chosen basis. -/
theorem ambientCoordinates_apply (x : R) (i : Fin (finrank 𝕜 R)) :
    ambientCoordinates 𝕜 R x i = (finBasis 𝕜 R).coord i x := (rfl)

/-- Project an ambient vector to the coordinates in the selection. -/
noncomputable def selectedRows (r : RowSelection 𝕜 R k) : R →L[𝕜] (Fin k → 𝕜) :=
  (Pi.compRightL 𝕜 (fun _ ↦ 𝕜) r).comp (ambientCoordinates 𝕜 R).toContinuousLinearMap

/-- The selected entry is the corresponding ambient coordinate. -/
@[simp] theorem selectedRows_apply (r : RowSelection 𝕜 R k) (x : R) (i : Fin k) :
    selectedRows r x i = ambientCoordinates 𝕜 R x (r i) := (rfl)

end TauCeti

open TauCeti

namespace ContinuousLinearMap

/-- The exterior product of the columns of the frame. -/
noncomputable def frameWedge (B : (Fin k → 𝕜) →L[𝕜] R) : ⋀[𝕜]^k R :=
  exteriorPower.ιMulti 𝕜 k (fun j ↦ B (Pi.single j 1))

/-- Express the frame wedge in terms of the columns. -/
theorem frameWedge_def (B : (Fin k → 𝕜) →L[𝕜] R) :
    frameWedge B = exteriorPower.ιMulti 𝕜 k (fun j ↦ B (Pi.single j 1)) := (rfl)

/-- The exterior power carries a frame to the frame of the images. -/
theorem frameWedge_comp {S : Type*} [NormedAddCommGroup S] [NormedSpace 𝕜 S]
    (L : R →L[𝕜] S) (B : (Fin k → 𝕜) →L[𝕜] R) :
    frameWedge (L.comp B) = exteriorPower.map k L.toLinearMap (frameWedge B) := by
  simp only [frameWedge_def, exteriorPower.map_apply_ιMulti, comp_apply, coe_coe,
    Function.comp_def]

/-- A coordinate change scales the exterior product by its determinant. -/
theorem frameWedge_comp_eq_smul (B : (Fin k → 𝕜) →L[𝕜] R)
    (D : (Fin k → 𝕜) →L[𝕜] (Fin k → 𝕜)) :
    frameWedge (B.comp D) = D.toLinearMap.det • frameWedge B := by
  have h := (Pi.basisFun 𝕜 (Fin k)).map_ιMulti_eq_det_smul_of_comp_eq
    LinearMap.id (B.comp D).toLinearMap B.toLinearMap D.toLinearMap
    (by rw [LinearMap.id_comp, toLinearMap_comp])
  simpa only [exteriorPower.map_apply_ιMulti, LinearMap.id_apply, Function.comp_def,
    Pi.basisFun_apply, coe_coe, frameWedge_def] using h

/-- A frame wedge is nonzero exactly when the frame is injective. -/
theorem frameWedge_ne_zero_iff : frameWedge B ≠ 0 ↔ Function.Injective B := by
  rw [frameWedge_def, exteriorPower.ιMulti_ne_zero_iff]
  exact B.toLinearMap.injective_iff_linearIndependent_single.symm

end ContinuousLinearMap

open ContinuousLinearMap (frameWedge frameWedge_def frameWedge_ne_zero_iff)

/-- For an injective frame, a vector is in the range if and only if its exterior product
with the frame wedge vanishes. -/
theorem Function.Injective.mem_range_iff_ι_mul_frameWedge_eq_zero
    (hb : Function.Injective B) (v : R) :
    v ∈ LinearMap.range B.toLinearMap ↔
      ExteriorAlgebra.ι 𝕜 v * (frameWedge B : ExteriorAlgebra 𝕜 R) = 0 := by
  have hi := B.toLinearMap.injective_iff_linearIndependent_single.mp hb
  rw [B.toLinearMap.eq_fintypeLinearCombination_single, Fintype.range_linearCombination,
    TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hi, frameWedge_def,
    ContinuousLinearMap.coe_coe]

/-- An exterior product of independent columns determines their span. -/
theorem Function.Injective.range_eq_of_frameWedge_eq {D : (Fin k → 𝕜) →L[𝕜] R}
    (hb : Function.Injective B) (he : frameWedge B = frameWedge D) :
    LinearMap.range B.toLinearMap = LinearMap.range D.toLinearMap := by
  have hd : Function.Injective D := frameWedge_ne_zero_iff.mp (he ▸ frameWedge_ne_zero_iff.mpr hb)
  ext v
  rw [hb.mem_range_iff_ι_mul_frameWedge_eq_zero v, hd.mem_range_iff_ι_mul_frameWedge_eq_zero v,
    he]

variable [FiniteDimensional 𝕜 R] [CompleteSpace 𝕜]

namespace ContinuousLinearMap

/-- The determinant coordinates of a frame. -/
noncomputable def frameMinors (B : (Fin k → 𝕜) →L[𝕜] R) (r : RowSelection 𝕜 R k) : 𝕜 :=
  LinearMap.det ((selectedRows r).comp B).toLinearMap

/-- Each minor is the determinant of the selected rows. -/
theorem frameMinors_def (B : (Fin k → 𝕜) →L[𝕜] R) (r : RowSelection 𝕜 R k) :
    frameMinors B r = LinearMap.det ((selectedRows r).comp B).toLinearMap := (rfl)

/-- Compute each minor in the fixed ambient coordinates. -/
theorem frameMinors_apply (B : (Fin k → 𝕜) →L[𝕜] R) (r : RowSelection 𝕜 R k) :
    frameMinors B r =
      (Matrix.of fun i j ↦ ambientCoordinates 𝕜 R (B (Pi.single j 1)) (r i)).det := by
  rw [frameMinors_def, ← LinearMap.det_toMatrix']
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.toMatrix'_apply, coe_coe, comp_apply, selectedRows_apply, Matrix.of_apply]

/-- The coordinates of a wedge of columns are the corresponding frame minors. -/
@[simp] theorem wedgeCoordinates_frameWedge (B : (Fin k → 𝕜) →L[𝕜] R) :
    wedgeCoordinates 𝕜 R k (frameWedge B) = frameMinors B := by
  funext r
  rw [wedgeCoordinates_apply, frameWedge_def, exteriorPower.pairingDual_ιMulti_ιMulti,
    frameMinors_apply, ← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, ambientCoordinates_apply]

/-- A coordinate change multiplies every minor by its determinant. -/
theorem frameMinors_comp (B : (Fin k → 𝕜) →L[𝕜] R)
    (D : (Fin k → 𝕜) →L[𝕜] (Fin k → 𝕜)) :
    frameMinors (B.comp D) = D.toLinearMap.det • frameMinors B := by
  funext r
  rw [frameMinors_def, Pi.smul_apply, smul_eq_mul, frameMinors_def, ← comp_assoc,
    toLinearMap_comp, LinearMap.det_comp, mul_comm]

end ContinuousLinearMap

open ContinuousLinearMap (frameMinors frameMinors_def wedgeCoordinates_frameWedge frameMinors_comp)

/-- In a seminormed realization of an exterior power, the norm of any element is bounded
by a constant times the norm of its ordered wedge coordinates. -/
theorem LinearMap.exists_norm_le_mul_norm_wedgeCoordinates {V E : Type*}
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (L : (⋀[𝕜]^k V) →ₗ[𝕜] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖L w‖ ≤ C * ‖wedgeCoordinates 𝕜 V k w‖ := by
  obtain ⟨C, hC⟩ := L.exists_norm_le_mul_norm_of_inf_ker_le (S := ⊤) (D := wedgeCoordinates 𝕜 V k)
    (by rw [LinearMap.ker_eq_bot.mpr wedgeCoordinates_injective, inf_bot_eq]; exact bot_le)
  refine ⟨max C 0, le_max_right _ _, fun w ↦ ?_⟩
  exact (hC w Submodule.mem_top).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- In any normed realization of the wedge space, the norm of the wedge is
bounded by a constant times the largest norm of a minor. -/
theorem LinearMap.exists_frameWedge_norm_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E]
    (L : (⋀[𝕜]^k R) →ₗ[𝕜] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : (Fin k → 𝕜) →L[𝕜] R,
      ‖L (frameWedge B)‖ ≤ C * ‖frameMinors B‖ := by
  obtain ⟨C, hc, hC⟩ := L.exists_norm_le_mul_norm_wedgeCoordinates
  exact ⟨C, hc, fun B ↦ by simpa only [wedgeCoordinates_frameWedge] using hC (frameWedge B)⟩

/-- The vector of all maximal minors depends continuously on the frame. -/
theorem TauCeti.continuous_frameMinors :
    Continuous (frameMinors : ((Fin k → 𝕜) →L[𝕜] R) → RowSelection 𝕜 R k → 𝕜) := by
  apply continuous_pi
  intro r
  exact ContinuousLinearMap.continuous_det.comp
    ((continuous_const (y := selectedRows r)).clm_comp continuous_id)

/-- The frame is injective if and only if some determinant is nonzero. -/
theorem TauCeti.frameMinors_ne_zero_iff : frameMinors B ≠ 0 ↔ Function.Injective B := by
  rw [← wedgeCoordinates_frameWedge, ne_eq, map_eq_zero_iff _ wedgeCoordinates_injective,
    ← ne_eq, frameWedge_ne_zero_iff]

/-- Each entry of a frame with identity minor can be read from
the minor with one selected row replaced. -/
theorem Function.LeftInverse.frameMinors_update {r : RowSelection 𝕜 R k}
    (hl : Function.LeftInverse (selectedRows r) B)
    (i : Fin k) (j : Fin (finrank 𝕜 R)) :
    frameMinors B (Function.update r i j) = ambientCoordinates 𝕜 R (B (Pi.single i 1)) j := by
  let y (a : Fin k) := ambientCoordinates 𝕜 R (B (Pi.single a 1)) j
  have he : LinearMap.toMatrix'
      ((selectedRows (Function.update r i j)).comp B).toLinearMap =
      (1 : Matrix (Fin k) (Fin k) 𝕜).updateRow i y := by
    ext a b
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      selectedRows_apply]
    by_cases ha : a = i
    · subst a
      simp [y]
    rw [Function.update_of_ne ha]
    rw [← selectedRows_apply, hl]
    simp [ha, Pi.single_apply, Matrix.one_apply]
  rw [frameMinors_def, ← LinearMap.det_toMatrix', he]
  exact Matrix.det_updateRow_one i y

/-- All coordinate projections have a common operator norm bound. -/
theorem TauCeti.norm_selectedRows_le (r : RowSelection 𝕜 R k) :
    ‖selectedRows r‖ ≤ ‖(ambientCoordinates 𝕜 R).toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have he : selectedRows r x = ambientCoordinates 𝕜 R x ∘ r :=
    funext fun i ↦ selectedRows_apply r x i
  rw [he]
  exact (pi_norm_comp_le (ambientCoordinates 𝕜 R x) r).trans
    ((ambientCoordinates 𝕜 R).toContinuousLinearMap.le_opNorm x)

open scoped Matrix.Norms.Operator in
/-- A frame normalized by a maximal minor has uniformly bounded norm. -/
theorem Function.LeftInverse.norm_le_of_normalized_frame {r : RowSelection 𝕜 R k}
    (hl : Function.LeftInverse (selectedRows r) B) (hm : ‖frameMinors B‖ = 1) :
    ‖B‖ ≤ k * ‖(ambientCoordinates 𝕜 R).symm.toContinuousLinearMap‖ := by
  let e := ambientCoordinates 𝕜 R
  let F := e.toContinuousLinearMap.comp B
  have ha : ‖LinearMap.toMatrix' F.toLinearMap‖ ≤ Fintype.card (Fin k) * (1 : ℝ) := by
    apply Matrix.linfty_opNorm_le_card_mul_of_norm_apply_le zero_le_one
    intro j i
    unfold F e
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ← hl.frameMinors_update i j]
    exact (norm_le_pi_norm _ _).trans_eq hm
  rw [Fintype.card_fin, mul_one] at ha
  have hf : ‖F‖ ≤ k := by
    refine F.opNorm_le_bound (Nat.cast_nonneg _) fun x ↦ ?_
    have h := Matrix.linfty_opNorm_mulVec (LinearMap.toMatrix' F.toLinearMap) x
    rw [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe] at h
    exact h.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg x))
  have he : e.symm.toContinuousLinearMap.comp F = B := by
    ext x
    simp [F]
  calc
    ‖B‖ = ‖e.symm.toContinuousLinearMap.comp F‖ := by rw [he]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖F‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * k := mul_le_mul_of_nonneg_left hf (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- For an injective frame, choose a minor of maximum norm. Its inverse normalizes the
frame so that this minor becomes the identity matrix and the minors have norm one. -/
theorem Function.Injective.exists_normalized_frame (hi : Function.Injective B) :
    ∃ (r : RowSelection 𝕜 R k) (D : (Fin k → 𝕜) →L[𝕜] R),
      Function.LeftInverse (selectedRows r) D ∧
      LinearMap.range D.toLinearMap = LinearMap.range B.toLinearMap ∧
      B = D.comp ((selectedRows r).comp B) ∧
      ‖frameMinors B r‖ = ‖frameMinors B‖ ∧ ‖frameMinors D‖ = 1 := by
  have hp := norm_pos_iff.mpr (frameMinors_ne_zero_iff.mpr hi)
  obtain ⟨i, -⟩ := Function.ne_iff.mp (frameMinors_ne_zero_iff.mpr hi)
  have : Nonempty (RowSelection 𝕜 R k) := ⟨i⟩
  obtain ⟨r, he⟩ := Pi.exists_norm_apply_eq_norm (frameMinors B)
  have hn := norm_pos_iff.mp (hp.trans_eq he.symm)
  rw [frameMinors_def] at hn
  let T := (selectedRows r).comp B
  let e := T.toContinuousLinearEquivOfDetNeZero hn
  let D := B.comp e.symm.toContinuousLinearMap
  have heT (z : Fin k → 𝕜) : e z = T z :=
    T.toContinuousLinearEquivOfDetNeZero_apply hn z
  have hl : Function.LeftInverse (selectedRows r) D := by
    intro z
    have hz := e.apply_symm_apply z
    rw [heT] at hz
    unfold D
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    simpa only [T, ContinuousLinearMap.comp_apply] using hz
  have hB : B = D.comp T := by
    ext z
    unfold D
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ← heT, e.symm_apply_apply]
  refine ⟨r, D, hl, ?_, hB, he, ?_⟩
  · unfold D
    rw [ContinuousLinearMap.toLinearMap_comp,
      ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap]
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective)
  have hh := congrArg (fun F ↦ ‖frameMinors F‖) hB
  unfold T at hh
  rw [frameMinors_comp, norm_smul, ← frameMinors_def, he] at hh
  exact (mul_left_cancel₀ hp.ne' (hh.symm.trans (mul_one _).symm))

/-- Project along a nonzero vector. The projected minors of an injective frame vanish
precisely when its range contains that vector. -/
theorem Ne.exists_frameMinors_comp_eq_zero_iff_mem_range {v : R} (hv : v ≠ 0) :
    ∃ L : R →L[𝕜] R, ∀ {k : ℕ} (B : (Fin k → 𝕜) →L[𝕜] R), Function.Injective B →
      (frameMinors (L.comp B) = 0 ↔ v ∈ LinearMap.range B.toLinearMap) := by
  obtain ⟨W, hW⟩ := (Submodule.span 𝕜 {v}).exists_isCompl
  let P := W.projection (Submodule.span 𝕜 {v}) hW.symm
  refine ⟨P.toContinuousLinearMap, ?_⟩
  intro k B hi
  rw [← not_iff_not, ← ne_eq, frameMinors_ne_zero_iff, ContinuousLinearMap.coe_comp,
    LinearMap.coe_toContinuousLinearMap', ← Submodule.disjoint_span_singleton' hv,
    ← Submodule.ker_projection hW.symm, LinearMap.disjoint_ker_iff_injOn, LinearMap.coe_range,
    ContinuousLinearMap.coe_coe]
  exact ⟨Function.Injective.injOn_range, fun h ↦ (h.injective_iff _ Set.Subset.rfl).mpr hi⟩
