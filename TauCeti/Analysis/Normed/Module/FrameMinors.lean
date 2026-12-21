/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Module.Determinant

/-!
# Determinant coordinates for tangent frames

Use `exists_normalized_frame` to choose a minor of maximum absolute value.
The selected rows give a left inverse for the normalized frame.
After normalization each entry in the frame is at most one in absolute
value. The size of the original minor is the determinant of the
coordinate change, in absolute value.

The coordinates of `frameWedge` are the ordered minors. The wedge of an
injective frame determines its range by `range_eq_of_frameWedge_eq`.

## References

For the application to homogeneous orbits, see N. A. Shah (1994), Notations 2.15 and
2.17, pp. 22–23, and Proposition 2.24, pp. 25–26. The proofs here use coordinates
in an arbitrary finite-dimensional real normed space.
-/

@[expose] public section

open Set Filter Topology Module Matrix

namespace TauCeti

variable {k : ℕ} {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [FiniteDimensional ℝ R]

/-- A selection of ambient coordinates, with repetitions allowed. -/
abbrev RowSelection (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R] (k : ℕ) :=
  Fin k → Fin (finrank ℝ R)

/-- The coordinates of the fixed ambient basis. -/
noncomputable def ambientCoordinates (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ R] : R ≃L[ℝ] (Fin (finrank ℝ R) → ℝ) :=
  (finBasis ℝ R).equivFun.toContinuousLinearEquiv

/-- Project an ambient vector to the coordinates in the selection. -/
noncomputable def selectedRows (r : RowSelection R k) : R →L[ℝ] (Fin k → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (ContinuousLinearMap.proj (r i)).comp (ambientCoordinates R).toContinuousLinearMap

/-- The determinant coordinates of a frame. -/
noncomputable def frameMinors (B : (Fin k → ℝ) →L[ℝ] R) (r : RowSelection R k) : ℝ :=
  LinearMap.det ((selectedRows r).comp B).toLinearMap

variable {B : (Fin k → ℝ) →L[ℝ] R}

/-- Each minor is a determinant of the selected rows in ambient coordinates. -/
theorem frameMinors_apply (B : (Fin k → ℝ) →L[ℝ] R) (r : RowSelection R k) :
    frameMinors B r = (Matrix.of fun i j ↦ ambientCoordinates R (B (Pi.single j 1)) (r i)).det := by
  rw [frameMinors, ← LinearMap.det_toMatrix']
  congr 1

/-- The exterior product of the columns of the frame. -/
noncomputable def frameWedge (B : (Fin k → ℝ) →L[ℝ] R) : ⋀[ℝ]^k R :=
  exteriorPower.ιMulti ℝ k (fun j ↦ B (Pi.single j 1))

/-- All ordered minors as linear coordinates on the exterior power.
The increasing selections already give a basis of the dual space. -/
noncomputable def wedgeCoordinates (R : Type*) [NormedAddCommGroup R] [NormedSpace ℝ R]
    [FiniteDimensional ℝ R] (k : ℕ) : (⋀[ℝ]^k R) →ₗ[ℝ] (RowSelection R k → ℝ) :=
  LinearMap.pi fun r ↦ exteriorPower.pairingDual ℝ R k
    (exteriorPower.ιMulti ℝ k (fun j ↦ (finBasis ℝ R).coord (r j)))

/-- The exterior coordinates distinguish the signs as well as the sizes of wedges. -/
theorem wedgeCoordinates_injective : Function.Injective (wedgeCoordinates R k) := by
  intro v w hv
  apply ((finBasis ℝ R).exteriorPower k).repr.injective
  ext s
  rw [exteriorPower.basis_repr_apply, exteriorPower.basis_repr_apply]
  exact congrFun hv (fun j ↦ Set.powersetCard.ofFinEmbEquiv.symm s j)

/-- The coordinates of a wedge of columns are the corresponding frame minors. -/
theorem wedgeCoordinates_frameWedge (B : (Fin k → ℝ) →L[ℝ] R) :
    wedgeCoordinates R k (frameWedge B) = frameMinors B := by
  funext r
  simp only [wedgeCoordinates, LinearMap.pi_apply, frameWedge,
    exteriorPower.pairingDual_ιMulti_ιMulti, frameMinors_apply]
  rw [← Matrix.det_transpose]
  rfl

/-- In any normed realization of the wedge space, the norm of the wedge is
bounded by a constant times the largest absolute value of a minor. -/
theorem exists_frameWedge_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : (⋀[ℝ]^k R) →ₗ[ℝ] E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : (Fin k → ℝ) →L[ℝ] R,
      ‖L (frameWedge B)‖ ≤ C * ‖frameMinors B‖ := by
  obtain ⟨q, hq⟩ := (wedgeCoordinates R k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr wedgeCoordinates_injective)
  let F := (L.comp q).toContinuousLinearMap
  refine ⟨‖F‖, norm_nonneg _, fun B ↦ ?_⟩
  have he : q (frameMinors B) = frameWedge B := by
    rw [← wedgeCoordinates_frameWedge, ← LinearMap.comp_apply, hq, LinearMap.id_apply]
  calc
    _ = ‖F (frameMinors B)‖ := by
      rw [← he]
      rfl
    _ ≤ _ := F.le_opNorm _

omit [FiniteDimensional ℝ R] in
/-- The exterior power carries a frame to the frame of the images. -/
theorem frameWedge_comp (L : R →L[ℝ] R) (B : (Fin k → ℝ) →L[ℝ] R) :
    frameWedge (L.comp B) = exteriorPower.map k L.toLinearMap (frameWedge B) := by
  rw [frameWedge, frameWedge, exteriorPower.map_apply_ιMulti]
  rfl

/-- The vector of all maximal minors depends continuously on the frame. -/
theorem continuous_frameMinors :
    Continuous (frameMinors : ((Fin k → ℝ) →L[ℝ] R) → RowSelection R k → ℝ) := by
  apply continuous_pi
  intro r
  exact ContinuousLinearMap.continuous_det.comp
    ((continuous_const (y := selectedRows r)).clm_comp continuous_id)

/-- The frame is injective if and only if some determinant is nonzero. -/
theorem frameMinors_ne_zero_iff : frameMinors B ≠ 0 ↔ Function.Injective B := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Function.ne_iff.mp h
    intro x y he
    exact (((selectedRows r).comp B).toLinearMap.equivOfDetNeZero hr).injective
      (congrArg (selectedRows r) he)
  intro hi
  have he : LinearIndependent ℝ (fun i : Fin k ↦ (Pi.single i 1 : Fin k → ℝ)) :=
    by simp_rw [← Pi.basisFun_apply]; exact (Pi.basisFun ℝ (Fin k)).linearIndependent
  let v := fun j : Fin k ↦ ambientCoordinates R (B (Pi.single j 1))
  have hv : LinearIndependent ℝ v :=
    (he.map' B.toLinearMap (LinearMap.ker_eq_bot.mpr hi)).map'
      (ambientCoordinates R).toLinearEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr
        (ambientCoordinates R).injective)
  obtain ⟨s, hs⟩ := Function.ne_iff.mp ((plucker_ne_zero_iff v).mpr hv)
  refine Function.ne_iff.mpr ⟨Set.powersetCard.ofFinEmbEquiv.symm s, ?_⟩
  rw [frameMinors_apply, ← Matrix.det_transpose]
  rw [plucker_apply] at hs
  exact hs

/-- A coordinate change multiplies every minor by its determinant. -/
theorem frameMinors_comp (B : (Fin k → ℝ) →L[ℝ] R)
    (D : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) :
    frameMinors (B.comp D) = D.toLinearMap.det • frameMinors B := by
  funext r
  change LinearMap.det (((selectedRows r).comp B).toLinearMap ∘ₗ D.toLinearMap) =
    D.toLinearMap.det * _
  rw [LinearMap.det_comp, mul_comm]
  rfl

/-- Each entry of a frame with identity minor can be read from
the minor with one selected row replaced. -/
theorem frameMinors_update {r : RowSelection R k} (hl : Function.LeftInverse (selectedRows r) B)
    (i : Fin k) (j : Fin (finrank ℝ R)) :
    frameMinors B (Function.update r i j) = ambientCoordinates R (B (Pi.single i 1)) j := by
  let y (a : Fin k) := ambientCoordinates R (B (Pi.single a 1)) j
  have he : LinearMap.toMatrix'
      ((selectedRows (Function.update r i j)).comp B).toLinearMap =
      (1 : Matrix (Fin k) (Fin k) ℝ).updateRow i y := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    change ambientCoordinates R (B (Pi.single b 1)) (Function.update r i j a) = _
    by_cases ha : a = i
    · subst a
      simp [y]
    rw [Function.update_of_ne ha]
    change selectedRows r (B (Pi.single b 1)) a = _
    rw [hl]
    simp [ha, Pi.single_apply, Matrix.one_apply]
  rw [frameMinors, ← LinearMap.det_toMatrix', he]
  have hh := Matrix.cramer_apply (1 : Matrix (Fin k) (Fin k) ℝ) y i
  rw [cramer_one, ← det_transpose, ← Matrix.updateRow_transpose, transpose_one] at hh
  exact hh.symm

/-- All coordinate projections have a common operator norm bound. -/
theorem norm_selectedRows_le (r : RowSelection R k) :
    ‖selectedRows r‖ ≤ ‖(ambientCoordinates R).toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  exact (norm_le_pi_norm (ambientCoordinates R x) (r i)).trans
    ((ambientCoordinates R).toContinuousLinearMap.le_opNorm _)

/-- A frame normalized by a maximal minor has uniformly bounded norm. -/
theorem norm_le_of_normalized_frame {r : RowSelection R k}
    (hl : Function.LeftInverse (selectedRows r) B) (hm : ‖frameMinors B‖ = 1) :
    ‖B‖ ≤ k * ‖(ambientCoordinates R).symm.toContinuousLinearMap‖ := by
  let C := (ambientCoordinates R).symm.toContinuousLinearMap
  have hb (i : Fin k) : ‖B (Pi.single i 1)‖ ≤ ‖C‖ := by
    have hh : ‖ambientCoordinates R (B (Pi.single i 1))‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      rw [← frameMinors_update hl]
      exact (norm_le_pi_norm _ _).trans_eq hm
    have hc := C.le_opNorm (ambientCoordinates R (B (Pi.single i 1)))
    rw [show C (ambientCoordinates R (B (Pi.single i 1))) = _ from
      (ambientCoordinates R).symm_apply_apply _] at hc
    exact hc.trans (mul_le_of_le_one_right (norm_nonneg _) hh)
  apply B.opNorm_le_bound (by positivity)
  intro x
  have he : ∑ i, x i • Pi.single i (1 : ℝ) = x := by
    simpa only [Pi.basisFun_equivFun, Pi.basisFun_apply, LinearEquiv.refl_apply]
      using (Pi.basisFun ℝ (Fin k)).sum_equivFun x
  calc
    ‖B x‖ = ‖∑ i, x i • B (Pi.single i 1)‖ := by
      simp_rw [← map_smul, ← map_sum, he]
    _ ≤ ∑ i, ‖x i • B (Pi.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin k, ‖x‖ * ‖C‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm _ _) (hb i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [C]; ring

/-- A maximal minor gives a frame with an identity minor and
determinant coordinates of norm one. -/
theorem exists_normalized_frame (hi : Function.Injective B) :
    ∃ (r : RowSelection R k) (D : (Fin k → ℝ) →L[ℝ] R),
      Function.LeftInverse (selectedRows r) D ∧
      LinearMap.range D.toLinearMap = LinearMap.range B.toLinearMap ∧
      B = D.comp ((selectedRows r).comp B) ∧
      |frameMinors B r| = ‖frameMinors B‖ ∧ ‖frameMinors D‖ = 1 := by
  have hp := norm_pos_iff.mpr (frameMinors_ne_zero_iff.mpr hi)
  have hex : ∃ r, ‖frameMinors B‖ ≤ ‖frameMinors B r‖ := by
    by_contra! hsmall
    exact lt_irrefl _ ((pi_norm_lt_iff hp).mpr hsmall)
  obtain ⟨r, hr⟩ := hex
  have he : |frameMinors B r| = ‖frameMinors B‖ :=
    le_antisymm (norm_le_pi_norm (frameMinors B) r) hr
  have hn : frameMinors B r ≠ 0 := abs_pos.mp (hp.trans_eq he.symm)
  let T := (selectedRows r).comp B
  let e := T.toLinearMap.equivOfDetNeZero hn
  let D := B.comp e.symm.toLinearMap.toContinuousLinearMap
  have hl : Function.LeftInverse (selectedRows r) D := fun z ↦ e.apply_symm_apply z
  have hB : B = D.comp T := by
    ext z
    exact congrArg B (e.symm_apply_apply z).symm
  refine ⟨r, D, hl, ?_, hB, he, ?_⟩
  · change LinearMap.range (B.toLinearMap ∘ₗ e.symm.toLinearMap) = _
    exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective)
  have hh := congrArg (fun F ↦ ‖frameMinors F‖) hB
  simp only [frameMinors_comp, norm_smul, Real.norm_eq_abs] at hh
  change ‖frameMinors B‖ = |frameMinors B r| * ‖frameMinors D‖ at hh
  rw [he] at hh
  exact (mul_left_cancel₀ hp.ne' (hh.symm.trans (mul_one _).symm))

/-- Project along a nonzero vector. The determinant coordinates
of the projected frame vanish precisely when the original subspace
contains the vector. -/
theorem exists_line_projection {v : R} (hv : v ≠ 0) :
    ∃ L : R →L[ℝ] R, ∀ {k : ℕ} (B : (Fin k → ℝ) →L[ℝ] R), Function.Injective B →
      (frameMinors (L.comp B) = 0 ↔ v ∈ LinearMap.range B.toLinearMap) := by
  have he : ambientCoordinates R v ≠ ambientCoordinates R 0 :=
    (ambientCoordinates R).injective.ne hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp he
  let p := (ContinuousLinearMap.proj i).comp (ambientCoordinates R).toContinuousLinearMap
  have hn : p v ≠ 0 := by rw [map_zero] at hi; exact hi
  let q := (p v)⁻¹ • p
  let L : R →L[ℝ] R := ContinuousLinearMap.id ℝ R - q.smulRight v
  have hl (x : R) : L x = x - q x • v := rfl
  have hz : L v = 0 := by
    have hq : q v = 1 := inv_mul_cancel₀ hn
    rw [hl, hq, one_smul, sub_self]
  refine ⟨L, ?_⟩
  intro k B hi
  rw [← not_iff_not, ← ne_eq, frameMinors_ne_zero_iff]
  constructor
  · rintro h ⟨z, hze⟩
    change B z = v at hze
    have he : z = 0 := h (by rw [ContinuousLinearMap.comp_apply, hze, hz, map_zero])
    exact hv (hze.symm.trans (he ▸ map_zero B))
  intro hm z w he
  have hh : L (B (z - w)) = 0 := by rw [map_sub, map_sub, sub_eq_zero]; exact he
  rw [hl, sub_eq_zero] at hh
  have hq : q (B (z - w)) = 0 := by
    by_contra hne
    apply hm
    refine ⟨(q (B (z - w)))⁻¹ • (z - w), ?_⟩
    change B ((q (B (z - w)))⁻¹ • (z - w)) = v
    rw [map_smul, inv_smul_eq_iff₀ hne]
    exact hh
  rw [hq, zero_smul, map_sub] at hh
  exact hi (sub_eq_zero.mp hh)

/-- An exterior product of independent columns determines their span.
To test membership of a nonzero vector, project along its line and check
whether the resulting exterior product vanishes. -/
theorem range_eq_of_frameWedge_eq {D : (Fin k → ℝ) →L[ℝ] R}
    (hb : Function.Injective B)
    (he : frameWedge B = frameWedge D) :
    LinearMap.range B.toLinearMap = LinearMap.range D.toLinearMap := by
  have hd : Function.Injective D := by
    apply frameMinors_ne_zero_iff.mp
    rw [← wedgeCoordinates_frameWedge, ← he, wedgeCoordinates_frameWedge]
    exact frameMinors_ne_zero_iff.mpr hb
  ext v
  by_cases hv : v = 0
  · simp only [hv, Submodule.zero_mem]
  obtain ⟨L, hL⟩ := exists_line_projection hv
  rw [← hL B hb, ← hL D hd, ← wedgeCoordinates_frameWedge, ← wedgeCoordinates_frameWedge,
    frameWedge_comp, frameWedge_comp, he]

end TauCeti
