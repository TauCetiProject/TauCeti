/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Group.Pi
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
2.17, pp. 22–23, and Proposition 2.24, pp. 25–26. The proofs here use coordinates
over a complete nontrivially normed field.
-/

public section

open Set Module Matrix

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup R] [NormedSpace 𝕜 R]
  {k : ℕ} {B : (Fin k → 𝕜) →L[𝕜] R}

namespace TauCeti

/-- A selection of ambient coordinates, with repetitions allowed. -/
abbrev RowSelection (𝕜 R : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup R]
    [NormedSpace 𝕜 R] (k : ℕ) :=
  Fin k → Fin (finrank 𝕜 R)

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

end ContinuousLinearMap

open ContinuousLinearMap (frameWedge frameWedge_def)

/-- An exterior product of independent columns determines their span. -/
theorem Function.Injective.range_eq_of_frameWedge_eq {D : (Fin k → 𝕜) →L[𝕜] R}
    (hb : Function.Injective B) (he : frameWedge B = frameWedge D) :
    LinearMap.range B.toLinearMap = LinearMap.range D.toLinearMap := by
  have hi := B.toLinearMap.injective_iff_linearIndependent_single.mp hb
  rw [frameWedge_def, frameWedge_def] at he
  have hd := (exteriorPower.ιMulti_ne_zero_iff _).mp
    (he ▸ (exteriorPower.ιMulti_ne_zero_iff _).mpr hi : exteriorPower.ιMulti 𝕜 k
      (fun j ↦ D (Pi.single j 1)) ≠ 0)
  rw [B.toLinearMap.eq_fintypeLinearCombination_single,
    D.toLinearMap.eq_fintypeLinearCombination_single, Fintype.range_linearCombination,
    Fintype.range_linearCombination]
  ext v
  simp only [ContinuousLinearMap.coe_coe] at hi ⊢
  rw [TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hi,
    TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hd, he]

variable [FiniteDimensional 𝕜 R]

/-- All ordered minors as linear coordinates on the exterior power.
The increasing selections already give a basis of the dual space. -/
noncomputable def TauCeti.wedgeCoordinates (𝕜 R : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup R] [NormedSpace 𝕜 R] [FiniteDimensional 𝕜 R] (k : ℕ) :
    (⋀[𝕜]^k R) →ₗ[𝕜] (RowSelection 𝕜 R k → 𝕜) :=
  LinearMap.pi fun r ↦ exteriorPower.pairingDual 𝕜 R k
    (exteriorPower.ιMulti 𝕜 k (fun j ↦ (finBasis 𝕜 R).coord (r j)))

/-- Evaluate a wedge against the selected coordinate forms. -/
theorem TauCeti.wedgeCoordinates_apply (w : ⋀[𝕜]^k R) (r : RowSelection 𝕜 R k) :
    wedgeCoordinates 𝕜 R k w r = exteriorPower.pairingDual 𝕜 R k
      (exteriorPower.ιMulti 𝕜 k (fun j ↦ (finBasis 𝕜 R).coord (r j))) w := (rfl)

/-- The exterior coordinates distinguish the signs as well as the sizes of wedges. -/
theorem TauCeti.wedgeCoordinates_injective : Function.Injective (wedgeCoordinates 𝕜 R k) := by
  intro v w hv
  apply ((finBasis 𝕜 R).exteriorPower k).repr.injective
  ext s
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_repr_apply]
  exact congrFun hv (fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm s j)

variable [CompleteSpace 𝕜]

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

/-- A coordinate change scales the exterior product by its determinant. -/
theorem frameWedge_comp_eq_smul (B : (Fin k → 𝕜) →L[𝕜] R)
    (D : (Fin k → 𝕜) →L[𝕜] (Fin k → 𝕜)) :
    frameWedge (B.comp D) = D.toLinearMap.det • frameWedge B := by
  apply wedgeCoordinates_injective
  rw [map_smul, wedgeCoordinates_frameWedge, wedgeCoordinates_frameWedge, frameMinors_comp]

end ContinuousLinearMap

open ContinuousLinearMap (frameMinors frameMinors_def wedgeCoordinates_frameWedge frameMinors_comp)

/-- In any normed realization of the wedge space, the norm of the wedge is
bounded by a constant times the largest norm of a minor. -/
theorem LinearMap.exists_frameWedge_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (L : (⋀[𝕜]^k R) →ₗ[𝕜] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : (Fin k → 𝕜) →L[𝕜] R,
      ‖L (frameWedge B)‖ ≤ C * ‖frameMinors B‖ := by
  obtain ⟨q, hq⟩ := (wedgeCoordinates 𝕜 R k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr wedgeCoordinates_injective)
  let F := (L.comp q).toContinuousLinearMap
  refine ⟨‖F‖, norm_nonneg _, fun B ↦ ?_⟩
  have he : q (frameMinors B) = frameWedge B := by
    rw [← wedgeCoordinates_frameWedge, ← LinearMap.comp_apply, hq, LinearMap.id_apply]
  calc
    _ = ‖F (frameMinors B)‖ := by
      rw [← he]
      simp only [F, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    _ ≤ _ := F.le_opNorm _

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
    frameWedge_def, ← ne_eq, exteriorPower.ιMulti_ne_zero_iff]
  exact B.toLinearMap.injective_iff_linearIndependent_single.symm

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
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [selectedRows_apply]
  exact (norm_le_pi_norm (ambientCoordinates 𝕜 R x) (r i)).trans
    ((ambientCoordinates 𝕜 R).toContinuousLinearMap.le_opNorm _)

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
  let e := T.toLinearMap.equivOfDetNeZero hn
  let D := B.comp e.symm.toLinearMap.toContinuousLinearMap
  have hl : Function.LeftInverse (selectedRows r) D := fun z ↦ e.apply_symm_apply z
  have hB : B = D.comp T := by
    ext z
    exact congrArg B (e.symm_apply_apply z).symm
  refine ⟨r, D, hl, ?_, hB, he, ?_⟩
  · unfold D
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.coe_toContinuousLinearMap]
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
  have he : ambientCoordinates 𝕜 R v ≠ ambientCoordinates 𝕜 R 0 :=
    (ambientCoordinates 𝕜 R).injective.ne hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  let p := (ContinuousLinearMap.proj i).comp (ambientCoordinates 𝕜 R).toContinuousLinearMap
  have hn : p v ≠ 0 := by rw [map_zero] at hi; exact hi
  let q := (p v)⁻¹ • p
  let L : R →L[𝕜] R := ContinuousLinearMap.id 𝕜 R - q.smulRight v
  have hl (x : R) : L x = x - q x • v := rfl
  have hz : L v = 0 := by
    have hq : q v = 1 := inv_mul_cancel₀ hn
    rw [hl, hq, one_smul, sub_self]
  refine ⟨L, ?_⟩
  intro k B hi
  rw [← not_iff_not, ← ne_eq, frameMinors_ne_zero_iff]
  constructor
  · rintro h ⟨z, hze⟩
    rw [ContinuousLinearMap.coe_coe] at hze
    have he : z = 0 := h (by rw [ContinuousLinearMap.comp_apply, hze, hz, map_zero])
    exact hv (hze.symm.trans (he ▸ map_zero B))
  intro hm z w he
  have hh : L (B (z - w)) = 0 := by rw [map_sub, map_sub, sub_eq_zero]; exact he
  rw [hl, sub_eq_zero] at hh
  have hq : q (B (z - w)) = 0 := by
    by_contra hne
    apply hm
    refine ⟨(q (B (z - w)))⁻¹ • (z - w), ?_⟩
    rw [ContinuousLinearMap.coe_coe, map_smul, inv_smul_eq_iff₀ hne]
    exact hh
  rw [hq, zero_smul, map_sub] at hh
  exact hi (sub_eq_zero.mp hh)
