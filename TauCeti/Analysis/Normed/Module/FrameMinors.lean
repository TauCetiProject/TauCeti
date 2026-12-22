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
field. The bound on wedge coordinates uses a normed field. The continuous inverse
of the coordinate map uses a complete nontrivially normed field.
-/

public section

open Set Module Matrix

/-- A selection of ambient coordinates, with repetitions allowed. -/
abbrev TauCeti.RowSelection (𝕜 R : Type*) [Semiring 𝕜] [AddCommMonoid R] [Module 𝕜 R] (k : ℕ) :=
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
  simpa only [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual,
    exteriorPower.ιMulti_family, Function.comp_def, wedgeCoordinates_apply] using
    congrFun hv (fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm s j)

end

end TauCeti


open TauCeti

section
variable {𝕜 R : Type*} [CommRing 𝕜] [AddCommGroup R] [Module 𝕜 R] {k : ℕ}

namespace LinearMap

/-- The exterior product of the columns of the frame. -/
noncomputable def frameWedge (B : (Fin k → 𝕜) →ₗ[𝕜] R) : ⋀[𝕜]^k R :=
  exteriorPower.ιMulti 𝕜 k (fun j ↦ B (Pi.single j 1))

/-- Express the frame wedge in terms of the columns. -/
theorem frameWedge_def (B : (Fin k → 𝕜) →ₗ[𝕜] R) :
    frameWedge B = exteriorPower.ιMulti 𝕜 k (fun j ↦ B (Pi.single j 1)) := (rfl)

/-- The exterior power carries a frame to the frame of the images. -/
theorem frameWedge_comp {S : Type*} [AddCommGroup S] [Module 𝕜 S]
    (L : R →ₗ[𝕜] S) (B : (Fin k → 𝕜) →ₗ[𝕜] R) :
    frameWedge (L.comp B) = exteriorPower.map k L (frameWedge B) := by
  simp only [frameWedge_def, exteriorPower.map_apply_ιMulti, comp_apply,
    Function.comp_def]

/-- A coordinate change scales the exterior product by its determinant. -/
theorem frameWedge_comp_eq_smul (B : (Fin k → 𝕜) →ₗ[𝕜] R)
    (D : (Fin k → 𝕜) →ₗ[𝕜] (Fin k → 𝕜)) :
    frameWedge (B.comp D) = D.det • frameWedge B := by
  have h := (Pi.basisFun 𝕜 (Fin k)).map_ιMulti_eq_det_smul_of_comp_eq
    LinearMap.id (B.comp D) B D
    (LinearMap.id_comp _)
  simpa only [exteriorPower.map_apply_ιMulti, LinearMap.id_apply, Function.comp_def,
    Pi.basisFun_apply, frameWedge_def] using h

end LinearMap

end

section

variable {𝕜 R : Type*} [Field 𝕜] [AddCommGroup R] [Module 𝕜 R] {k : ℕ}
  {B : (Fin k → 𝕜) →ₗ[𝕜] R}

namespace LinearMap

/-- A frame wedge is nonzero exactly when the frame is injective. -/
theorem frameWedge_ne_zero_iff : frameWedge B ≠ 0 ↔ Function.Injective B := by
  rw [frameWedge_def, exteriorPower.ιMulti_ne_zero_iff]
  exact B.injective_iff_linearIndependent_single.symm

end LinearMap

open LinearMap (frameWedge frameWedge_def frameWedge_ne_zero_iff)

/-- For an injective frame, a vector is in the range if and only if its exterior product
with the frame wedge vanishes. -/
theorem Function.Injective.mem_range_iff_ι_mul_frameWedge_eq_zero
    (hb : Function.Injective B) (v : R) :
    v ∈ LinearMap.range B ↔
      ExteriorAlgebra.ι 𝕜 v * (frameWedge B : ExteriorAlgebra 𝕜 R) = 0 := by
  have hi := B.injective_iff_linearIndependent_single.mp hb
  conv_lhs => rw [B.eq_fintypeLinearCombination_single, Fintype.range_linearCombination]
  rw [TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hi, frameWedge_def]

/-- Two proportional frame wedges give the same range if the first frame is injective. -/
theorem Function.Injective.range_eq_of_frameWedge_eq_smul {D : (Fin k → 𝕜) →ₗ[𝕜] R} {c : 𝕜}
    (hb : Function.Injective B) (he : frameWedge B = c • frameWedge D) :
    LinearMap.range B = LinearMap.range D := by
  have hne := frameWedge_ne_zero_iff.mpr hb
  rw [he] at hne
  have hc : c ≠ 0 := left_ne_zero_of_smul hne
  have hd := frameWedge_ne_zero_iff.mp (right_ne_zero_of_smul hne)
  ext v
  rw [hb.mem_range_iff_ι_mul_frameWedge_eq_zero v, hd.mem_range_iff_ι_mul_frameWedge_eq_zero v,
    he, Submodule.coe_smul_of_tower, mul_smul_comm, smul_eq_zero, or_iff_right hc]

/-- An exterior product of independent columns determines their span. -/
theorem Function.Injective.range_eq_of_frameWedge_eq {D : (Fin k → 𝕜) →ₗ[𝕜] R}
    (hb : Function.Injective B) (he : frameWedge B = frameWedge D) :
    LinearMap.range B = LinearMap.range D :=
  hb.range_eq_of_frameWedge_eq_smul (c := 1) (by rwa [one_smul])

variable [FiniteDimensional 𝕜 R]

namespace LinearMap

/-- The determinant coordinates of a frame. -/
noncomputable def frameMinors (B : (Fin k → 𝕜) →ₗ[𝕜] R) (r : RowSelection 𝕜 R k) : 𝕜 :=
  LinearMap.det ((LinearMap.pi fun i ↦ (finBasis 𝕜 R).coord (r i)).comp B)

/-- Each minor is the determinant of the selected rows. -/
theorem frameMinors_def (B : (Fin k → 𝕜) →ₗ[𝕜] R) (r : RowSelection 𝕜 R k) :
    frameMinors B r =
      LinearMap.det ((LinearMap.pi fun i ↦ (finBasis 𝕜 R).coord (r i)).comp B) := (rfl)

/-- Compute each minor in the fixed ambient coordinates. -/
theorem frameMinors_apply (B : (Fin k → 𝕜) →ₗ[𝕜] R) (r : RowSelection 𝕜 R k) :
    frameMinors B r =
      (Matrix.of fun i j ↦ (finBasis 𝕜 R).coord (r i) (B (Pi.single j 1))).det := by
  rw [frameMinors_def, ← LinearMap.det_toMatrix']
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.toMatrix'_apply, comp_apply, pi_apply, Matrix.of_apply]

/-- The coordinates of a wedge of columns are the corresponding frame minors. -/
@[simp] theorem wedgeCoordinates_frameWedge (B : (Fin k → 𝕜) →ₗ[𝕜] R) :
    wedgeCoordinates 𝕜 R k (frameWedge B) = frameMinors B := by
  funext r
  rw [wedgeCoordinates_apply, frameWedge_def, exteriorPower.pairingDual_ιMulti_ιMulti,
    frameMinors_apply, ← Matrix.det_transpose]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply]

/-- A coordinate change multiplies every minor by its determinant. -/
theorem frameMinors_comp (B : (Fin k → 𝕜) →ₗ[𝕜] R)
    (D : (Fin k → 𝕜) →ₗ[𝕜] (Fin k → 𝕜)) :
    frameMinors (B.comp D) = D.det • frameMinors B := by
  funext r
  rw [frameMinors_def, Pi.smul_apply, smul_eq_mul, frameMinors_def, ← comp_assoc,
    LinearMap.det_comp, mul_comm]

end LinearMap

open LinearMap (frameMinors frameMinors_def wedgeCoordinates_frameWedge)

/-- The frame is injective if and only if some determinant is nonzero. -/
theorem TauCeti.frameMinors_ne_zero_iff : frameMinors B ≠ 0 ↔ Function.Injective B := by
  rw [← wedgeCoordinates_frameWedge, ne_eq, map_eq_zero_iff _ wedgeCoordinates_injective,
    ← ne_eq, frameWedge_ne_zero_iff]

/-- Each entry of a frame with identity minor can be read from
the minor with one selected row replaced. -/
theorem Function.LeftInverse.frameMinors_update {r : RowSelection 𝕜 R k}
    (hl : Function.LeftInverse (LinearMap.pi fun j ↦ (finBasis 𝕜 R).coord (r j)) B)
    (i : Fin k) (j : Fin (finrank 𝕜 R)) :
    frameMinors B (Function.update r i j) = (finBasis 𝕜 R).coord j (B (Pi.single i 1)) := by
  let y (a : Fin k) := (finBasis 𝕜 R).coord j (B (Pi.single a 1))
  have he : LinearMap.toMatrix'
      ((LinearMap.pi fun m ↦ (finBasis 𝕜 R).coord (Function.update r i j m)).comp B) =
      (1 : Matrix (Fin k) (Fin k) 𝕜).updateRow i y := by
    ext a b
    rw [LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.pi_apply]
    by_cases ha : a = i
    · subst a
      simp [y]
    rw [Function.update_of_ne ha]
    have h := congrFun (hl (Pi.single b 1)) a
    rw [LinearMap.pi_apply] at h
    rw [h]
    simp [ha, Pi.single_apply, Matrix.one_apply]
  rw [frameMinors_def, ← LinearMap.det_toMatrix', he]
  exact Matrix.det_updateRow_one i y

end

/-- In a seminormed realization of an exterior power, the norm of any element is bounded
by a constant times the norm of its ordered wedge coordinates. -/
theorem LinearMap.exists_norm_le_mul_norm_wedgeCoordinates {𝕜 V E : Type*} {k : ℕ}
    [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (L : (⋀[𝕜]^k V) →ₗ[𝕜] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖L w‖ ≤ C * ‖wedgeCoordinates 𝕜 V k w‖ := by
  let b := (finBasis 𝕜 V).exteriorPower k
  refine ⟨∑ s, ‖L (b s)‖, Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _), fun w ↦ ?_⟩
  calc
    ‖L w‖ = ‖∑ s, b.repr w s • L (b s)‖ := by
      rw [← b.sum_repr w, map_sum]
      simp only [map_smul, b.sum_repr]
    _ ≤ ∑ s, ‖b.repr w s • L (b s)‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [norm_smul, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [b, exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual,
        exteriorPower.ιMulti_family, Function.comp_def, wedgeCoordinates_apply] using
        norm_le_pi_norm (wedgeCoordinates 𝕜 V k w)
          (fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm s j)

variable {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup R] [NormedSpace 𝕜 R]
  {k : ℕ} {B : (Fin k → 𝕜) →L[𝕜] R}

namespace TauCeti

variable [FiniteDimensional 𝕜 R] [CompleteSpace 𝕜]

/-- Project an ambient vector to the coordinates in the selection. -/
noncomputable def selectedRows (r : RowSelection 𝕜 R k) : R →L[𝕜] (Fin k → 𝕜) :=
  (Pi.compRightL 𝕜 (fun _ ↦ 𝕜) r).comp (finBasis 𝕜 R).equivFunL.toContinuousLinearMap

/-- The selected entry is the corresponding ambient coordinate. -/
@[simp] theorem selectedRows_apply (r : RowSelection 𝕜 R k) (x : R) (i : Fin k) :
    selectedRows r x i = (finBasis 𝕜 R).coord (r i) x := by
  simp [selectedRows]

end TauCeti

namespace ContinuousLinearMap

/-- The wedge of the columns of a continuous linear frame. -/
noncomputable abbrev frameWedge (B : (Fin k → 𝕜) →L[𝕜] R) :=
  LinearMap.frameWedge B.toLinearMap

/-- The ordered minors of the columns of a continuous linear frame. -/
noncomputable abbrev frameMinors [FiniteDimensional 𝕜 R] (B : (Fin k → 𝕜) →L[𝕜] R) :=
  LinearMap.frameMinors B.toLinearMap

variable [FiniteDimensional 𝕜 R] [CompleteSpace 𝕜]

/-- Each minor is the determinant of the selected rows. -/
theorem frameMinors_def (B : (Fin k → 𝕜) →L[𝕜] R) (r : RowSelection 𝕜 R k) :
    frameMinors B r = LinearMap.det ((selectedRows r).comp B).toLinearMap := by
  rw [frameMinors, LinearMap.frameMinors_def, toLinearMap_comp]
  congr 2

end ContinuousLinearMap

variable [FiniteDimensional 𝕜 R] [CompleteSpace 𝕜]

open ContinuousLinearMap (frameMinors frameMinors_def)

/-- The vector of all maximal minors depends continuously on the frame. -/
theorem TauCeti.continuous_frameMinors :
    Continuous (frameMinors : ((Fin k → 𝕜) →L[𝕜] R) → RowSelection 𝕜 R k → 𝕜) := by
  apply continuous_pi
  intro r
  simp_rw [frameMinors_def]
  exact ContinuousLinearMap.continuous_det.comp
    ((continuous_const (y := selectedRows r)).clm_comp continuous_id)

/-- All coordinate projections have a common operator norm bound. -/
theorem TauCeti.norm_selectedRows_le (r : RowSelection 𝕜 R k) :
    ‖selectedRows r‖ ≤ ‖(finBasis 𝕜 R).equivFunL.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have he : selectedRows r x = (finBasis 𝕜 R).equivFunL x ∘ r :=
    funext fun i ↦ by simp
  rw [he]
  exact (pi_norm_comp_le ((finBasis 𝕜 R).equivFunL x) r).trans
    ((finBasis 𝕜 R).equivFunL.toContinuousLinearMap.le_opNorm x)

open scoped Matrix.Norms.Operator in
/-- An identity minor gives a norm bound in terms of the largest minor. -/
theorem Function.LeftInverse.norm_le_mul_norm_frameMinors {r : RowSelection 𝕜 R k}
    (hl : Function.LeftInverse (selectedRows r) B) :
    ‖B‖ ≤ k * ‖frameMinors B‖ * ‖(finBasis 𝕜 R).equivFunL.symm.toContinuousLinearMap‖ := by
  let e := (finBasis 𝕜 R).equivFunL
  let F := e.toContinuousLinearMap.comp B
  have ha : ‖LinearMap.toMatrix' F.toLinearMap‖ ≤ Fintype.card (Fin k) * ‖frameMinors B‖ := by
    apply Matrix.linfty_opNorm_le_card_mul_of_norm_apply_le (norm_nonneg _)
    intro j i
    have hl' : Function.LeftInverse
        (LinearMap.pi fun m ↦ (finBasis 𝕜 R).coord (r m)) B.toLinearMap := by
      intro x
      ext a
      simpa using congrFun (hl x) a
    have hup := hl'.frameMinors_update i j
    rw [ContinuousLinearMap.coe_coe] at hup
    unfold F e
    rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, Module.Basis.equivFunL_apply, ← Module.Basis.coord_apply,
      ← hup]
    exact norm_le_pi_norm _ _
  rw [Fintype.card_fin] at ha
  have hf : ‖F‖ ≤ k * ‖frameMinors B‖ := by
    refine F.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) fun x ↦ ?_
    have h := Matrix.linfty_opNorm_mulVec (LinearMap.toMatrix' F.toLinearMap) x
    rw [LinearMap.toMatrix'_mulVec, ContinuousLinearMap.coe_coe] at h
    exact h.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg x))
  have he : e.symm.toContinuousLinearMap.comp F = B := by
    ext x
    simp [F]
  calc
    ‖B‖ = ‖e.symm.toContinuousLinearMap.comp F‖ := by rw [he]
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖F‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * (k * ‖frameMinors B‖) :=
      mul_le_mul_of_nonneg_left hf (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- A frame normalized by a maximal minor has uniformly bounded norm. -/
theorem Function.LeftInverse.norm_le_of_normalized_frame {r : RowSelection 𝕜 R k}
    (hl : Function.LeftInverse (selectedRows r) B) (hm : ‖frameMinors B‖ = 1) :
    ‖B‖ ≤ k * ‖(finBasis 𝕜 R).equivFunL.symm.toContinuousLinearMap‖ := by
  simpa only [hm, mul_one] using hl.norm_le_mul_norm_frameMinors

/-- For an injective frame, choose a minor of maximum norm. Its inverse normalizes the
frame so that this minor becomes the identity matrix and the minors have norm one. -/
theorem Function.Injective.exists_normalized_frame (hi : Function.Injective B) :
    ∃ (r : RowSelection 𝕜 R k) (D : (Fin k → 𝕜) →L[𝕜] R),
      Function.LeftInverse (selectedRows r) D ∧
      LinearMap.range D.toLinearMap = LinearMap.range B.toLinearMap ∧
      B = D.comp ((selectedRows r).comp B) ∧
      ‖frameMinors B r‖ = ‖frameMinors B‖ ∧ ‖frameMinors D‖ = 1 := by
  have hp := norm_pos_iff.mpr ((frameMinors_ne_zero_iff (B := B.toLinearMap)).mpr hi)
  obtain ⟨i, -⟩ := Function.ne_iff.mp ((frameMinors_ne_zero_iff (B := B.toLinearMap)).mpr hi)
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
  have hcomp : frameMinors (D.comp ((selectedRows r).comp B)) =
      ((selectedRows r).comp B).toLinearMap.det • frameMinors D := by
    rw [frameMinors, ContinuousLinearMap.toLinearMap_comp, LinearMap.frameMinors_comp]
  rw [hcomp, norm_smul, ← frameMinors_def, he] at hh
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
  have hker : LinearMap.ker P = Submodule.span 𝕜 {v} := Submodule.ker_projection hW.symm
  rw [← not_iff_not, ← ne_eq, frameMinors, frameMinors_ne_zero_iff,
    ← Submodule.disjoint_span_singleton' hv, ← hker, LinearMap.disjoint_ker_iff_injOn]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_range]
  exact ⟨Function.Injective.injOn_range, fun h ↦ (h.injective_iff _ Set.Subset.rfl).mpr hi⟩
