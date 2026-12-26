/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Quaternion.AffineFace
public import TauCeti.Analysis.Convex.NormalCone.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import Mathlib.Analysis.Calculus.FDeriv.Affine
import TauCeti.Analysis.Distribution.TestFunction.BoxCurrent

/-!
# Surface measure and orientation of quaternionic affine faces

The vector `affineFaceNormal L j` in the quaternionic Cauchy integrals carries both the
area of a face and its orientation. Its length is the Euclidean Hausdorff 3-measure of
the face. Its direction on a front face, and the opposite direction on a back face,
are outward exactly when the determinant of the invertible parametrization is positive.

The parameter integrals of `rawAffineBoundary` can therefore be read as surface integrals
with unit normals. We use Euclidean coordinates for Hausdorff measure, since the ordinary
tuple space used for the parameter integrals has the sup norm. The coefficient is real-linear
in the normal, which keeps the order of quaternion factors in all four Cauchy integrands.

## References

* I. Frenkel and M. Libine, *Quaternionic analysis, representation theory and physics*,
  arXiv:0711.2699v5, §2.2, equation (18) and the outward-first convention before Lemma 6.
* The coordinate inclusion `TauCeti.boxFaceMap` and the frame identity
  `exteriorPower.exists_orthonormal_span_eq_and_ιMulti_eq_norm_smul`.
* The Bochner area formula `TauCeti.integral_image_eq_integral_normDet_fderiv_smul`.
-/

public section

noncomputable section

open MeasureTheory Measure Set WithLp NormedSpace TauCeti.Quaternion
open scoped Quaternion RealInnerProductSpace ENNReal

namespace ContinuousLinearMap

variable (L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)) (p : Fin 4 → ℝ) (j : Fin 4) (c : ℝ)

/-- The affine chart of the slice at parameter coordinate `u j = c`, in Euclidean metrics.
The front and back faces use `c = 1` and `c = 0`, respectively. -/
def affineFaceChart : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  AffineMap.const ℝ _ (toLp 2 p) +
    (LinearMap.withLpMap 2 L.toLinearMap).toAffineMap.comp (TauCeti.boxFaceMap j c).toAffineMap

@[simp]
theorem affineFaceChart_apply (u : EuclideanSpace ℝ (Fin 3)) :
    L.affineFaceChart p j c u = toLp 2 (p + L (j.insertNth c (ofLp u))) := by
  simp [affineFaceChart, WithLp.map]

@[simp]
theorem affineFaceChart_linear_apply (u : EuclideanSpace ℝ (Fin 3)) :
    (L.affineFaceChart p j c).linear u = toLp 2 (L (j.insertNth 0 (ofLp u))) := by
  simp [affineFaceChart, WithLp.map]

/-- The face Jacobian is the length of the oriented surface element, even for singular charts. -/
@[simp]
theorem normDet_affineFaceChart :
    (L.affineFaceChart p j c).linear.normDet = ‖L.affineFaceNormal j‖ := by
  have hcol (r : Fin 3) :
      (L.affineFaceChart p j c).linear (EuclideanSpace.basisFun (Fin 3) ℝ r) =
        toLp 2 (L (Pi.single (j.succAbove r) 1)) := by
    simp only [EuclideanSpace.basisFun_apply, affineFaceChart, AffineMap.add_linear,
      AffineMap.const_linear, zero_add, AffineMap.comp_linear, LinearMap.toAffineMap_linear,
      LinearMap.comp_apply, ← ContinuousAffineMap.coe_contLinear,
      TauCeti.contLinear_boxFaceMap_single]
    simp [WithLp.map]
  rw [← pow_left_inj₀ (LinearMap.normDet_nonneg _) (norm_nonneg _) two_ne_zero,
    norm_affineFaceNormal_sq]
  have h := (L.affineFaceChart p j c).linear.normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun (Fin 3) ℝ)
  simp only [hcol, RCLike.ofReal_real_eq_id, id_eq] at h
  rw [h]
  congr 1
  ext r s
  simp only [Matrix.gram_apply,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    ← map_sub, norm_dq, ← toLp_sub]

/-- On a nondegenerate face the unit parameter normal is the signed value of `Dq` on an
orthonormal frame of the tangent space, in the order induced by the chart. -/
theorem exists_orthonormal_normalize_affineFaceNormal_eq
    (hne : L.affineFaceNormal j ≠ 0) :
    ∃ u : Fin 3 → ℍ, Orthonormal ℝ u ∧
      Submodule.span ℝ (range u) =
        Submodule.span ℝ (range fun r ↦ dq (L (Pi.single (j.succAbove r) 1))) ∧
      normalize (L.affineFaceNormal j) =
        (-1 : ℝ) ^ (j : ℕ) • Dq (QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1) ∘ u) := by
  let v := fun r : Fin 3 ↦ dq (L (Pi.single (j.succAbove r) 1))
  have hv : LinearIndependent ℝ v := by
    apply Matrix.linearIndependent_of_det_gram_ne_zero (𝕜 := ℝ)
    rw [← norm_affineFaceNormal_sq]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  obtain ⟨u, hu, hs, he⟩ := exteriorPower.exists_orthonormal_span_eq_and_ιMulti_eq_norm_smul hv
  refine ⟨u, hu, hs, ?_⟩
  have hvol : ‖exteriorPower.ιMulti ℝ 3 v‖ = ‖L.affineFaceNormal j‖ := by
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      exteriorPower.norm_ιMulti_sq, norm_affineFaceNormal_sq]
  let χ := QuaternionAlgebra.linearEquivTuple (-1 : ℝ) 0 (-1)
  have h := congrArg (exteriorPower.alternatingMapLinearEquiv
    (Dq.toAlternatingMap.compLinearMap χ.toLinearMap)) he
  rw [hvol] at h
  simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, _root_.map_smul,
    AlternatingMap.compLinearMap_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
    LinearEquiv.coe_toLinearMap, v, χ, linearEquivTuple_dq] at h
  apply (smul_right_injective ℍ (norm_ne_zero_iff.mpr hne))
  dsimp only
  rw [norm_smul_normalize, smul_comm, Function.comp_def, ← h, affineFaceNormal_eq]

/-- The geometric face at parameter coordinate `u j = c`, in Euclidean coordinates. -/
def affineFace : Set (EuclideanSpace ℝ (Fin 4)) :=
  (fun u ↦ toLp 2 (p + L (j.insertNth c u))) '' Icc (0 : Fin 3 → ℝ) 1

theorem affineFace_eq_image :
    L.affineFace p j c = (fun u ↦ toLp 2 (p + L (j.insertNth c u))) '' Icc (0 : Fin 3 → ℝ) 1 :=
  (rfl)

/-- For `c ∈ [0, 1]` the face consists of exactly the images of cube points at level `c`.
This characterization does not require injectivity. -/
theorem mem_affineFace_iff {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ L.affineFace p j c ↔ ∃ v ∈ Icc (0 : Fin 4 → ℝ) 1, v j = c ∧ toLp 2 (p + L v) = x := by
  rw [affineFace_eq_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨j.insertNth c u, Fin.insertNth_mem_Icc.mpr ⟨hc, hu⟩, by simp, rfl⟩
  · rintro ⟨v, hv, rfl, rfl⟩
    refine ⟨j.removeNth v, ⟨fun i ↦ hv.1 _, fun i ↦ hv.2 _⟩, ?_⟩
    simp only [Fin.insertNth_self_removeNth]

/-- The same face as the image of a Euclidean parameter cube. -/
theorem affineFace_eq_image_affineFaceChart :
    L.affineFace p j c =
      L.affineFaceChart p j c '' (ofLp ⁻¹' Icc (0 : Fin 3 → ℝ) 1) := by
  rw [affineFace_eq_image]
  ext x
  exact ⟨fun ⟨u, hu, hx⟩ ↦ ⟨toLp 2 u, by simpa using hu, by simpa using hx⟩,
    fun ⟨u, hu, hx⟩ ↦ ⟨ofLp u, hu, by simpa using hx⟩⟩

/-- The normalized Hausdorff 3-measure of a face is the length of its parameter normal.
In particular, collapsed faces have zero area. -/
@[simp]
theorem euclideanHausdorffMeasure_affineFace :
    μHE[3] (L.affineFace p j c) = ENNReal.ofReal ‖L.affineFaceNormal j‖ := by
  have h := (L.affineFaceChart p j c).euclideanHausdorffMeasure_image
    (ofLp ⁻¹' Icc (0 : Fin 3 → ℝ) 1)
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    normDet_affineFaceChart] at h
  simpa [affineFace_eq_image_affineFaceChart, Real.volume_Icc_pi] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Surface area formula for a quaternionic face integral.** Replacing the chart normal
by its unit direction absorbs its length into Euclidean surface measure. This holds for
arbitrary ordered coefficients, including for a collapsed face where both integrals vanish. -/
theorem integral_affineFace_eq_integral_normalize (B : (Fin 4 → ℝ) → ℍ →L[ℝ] E) :
    ∫ u in Icc (0 : Fin 3 → ℝ) 1, B (p + L (j.insertNth c u)) (L.affineFaceNormal j) =
      ∫ x in L.affineFace p j c, B (ofLp x) (normalize (L.affineFaceNormal j)) ∂μHE[3] := by
  by_cases hz : L.affineFaceNormal j = 0
  · simp [hz]
  let A := L.affineFaceChart p j c
  have hi : Function.Injective A.linear := by
    rw [← LinearMap.ker_eq_bot]
    by_contra h
    exact hz (norm_eq_zero.mp ((L.normDet_affineFaceChart p j c).symm.trans
      (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr h)))
  have hd (u) : fderiv ℝ A u = A.linear.toContinuousLinearMap :=
    (ContinuousAffineMap.mk A A.continuous_of_finiteDimensional).fderiv
  have hem : MeasurableEmbedding (@ofLp 2 (Fin 3 → ℝ)) := by
    rw [← MeasurableEquiv.coe_toLp_symm]
    exact (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
  have h := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    (s := ofLp ⁻¹' Icc (0 : Fin 3 → ℝ) 1) (hem.measurable measurableSet_Icc)
    (f := A) (fun u _ ↦ by rw [hd]; exact hi)
    (A.linear_injective_iff.mp hi).injOn (fun x ↦ B (ofLp x) (normalize (L.affineFaceNormal j)))
  rw [← (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb hem,
    affineFace_eq_image_affineFaceChart]
  simpa [hd, A, normDet_affineFaceChart, ← map_smul] using h.symm

/-- A bound on the geometric integrand along the unit normal suffices for the face
estimate. No bound on the operator norm in other directions is needed. -/
theorem norm_integral_affineFace_le_of_normalize {B : (Fin 4 → ℝ) → ℍ →L[ℝ] E} {M : ℝ}
    (hB : ∀ x ∈ L.affineFace p j c, ‖B (ofLp x) (normalize (L.affineFaceNormal j))‖ ≤ M) :
    ‖∫ u in Icc (0 : Fin 3 → ℝ) 1, B (p + L (j.insertNth c u)) (L.affineFaceNormal j)‖ ≤
      M * ‖L.affineFaceNormal j‖ := by
  rw [integral_affineFace_eq_integral_normalize]
  have hfin : μHE[3] (L.affineFace p j c) < ∞ := by
    rw [euclideanHausdorffMeasure_affineFace]
    exact ENNReal.ofReal_lt_top
  simpa [measureReal_def, euclideanHausdorffMeasure_affineFace] using
    norm_setIntegral_le_of_norm_le_const hfin hB

/-- The front-minus-back sum is the sum of the eight surface integrals. On a back face the
minus sign belongs to the normal. -/
theorem rawAffineBoundary_eq_sum_integral_normalize (B : (Fin 4 → ℝ) → ℍ →L[ℝ] E) :
    L.rawAffineBoundary p B = ∑ j : Fin 4,
      ((∫ x in L.affineFace p j 1, B (ofLp x) (normalize (L.affineFaceNormal j)) ∂μHE[3]) +
        ∫ x in L.affineFace p j 0, B (ofLp x) (-normalize (L.affineFaceNormal j)) ∂μHE[3]) := by
  simp only [rawAffineBoundary_eq, integral_affineFace_eq_integral_normalize, map_neg,
    integral_neg, sub_eq_add_neg]

/-- Pairing a displacement with the oriented area vector extracts the change of the
transverse parameter times the signed determinant. In particular all tangents are orthogonal
to this vector. -/
theorem inner_affineFaceNormal_dq (v : Fin 4 → ℝ) :
    ⟪L.affineFaceNormal j, dq (L v)⟫ =
      LinearMap.det L.toLinearMap * v j := by
  have h := (Pi.basisFun ℝ (Fin 4)).det_comp L.toLinearMap
    (Fin.cons v (fun r ↦ Pi.single (j.succAbove r) 1))
  rw [Fin.comp_cons] at h
  simp only [Pi.basisFun_det_apply, coe_coe, Function.comp_def] at h
  have hid : ⟪dq v, (ContinuousLinearMap.id ℝ (Fin 4 → ℝ)).affineFaceNormal j⟫ = v j := by
    rw [affineFaceNormal_id]
    fin_cases j <;> simp [Quaternion.inner_def, dq_apply]
  simp only [affineFaceNormal_eq, ContinuousLinearMap.id_apply, inner_smul_right,
    inner_dq_Dq] at hid
  rw [real_inner_comm, affineFaceNormal_eq, inner_smul_right, inner_dq_Dq]
  rw [h, mul_left_comm, hid]

/-- Signed normal displacement from any point of the slice at `c` to the point with
parameter `v`. The factor multiplying `v j - c` is the signed height of the parallelepiped. -/
theorem inner_normalize_affineFaceNormal_sub {c : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ L.affineFace p j c) (v : Fin 4 → ℝ) :
    ⟪normalize (L.affineFaceNormal j), dq (p + L v) - dq (ofLp x)⟫ =
      ‖L.affineFaceNormal j‖⁻¹ *
        (LinearMap.det L.toLinearMap * (v j - c)) := by
  rw [affineFace_eq_image] at hx
  obtain ⟨u, _, rfl⟩ := hx
  rw [NormedSpace.normalize, real_inner_smul_left, ofLp_toLp]
  rw [← _root_.map_sub, add_sub_add_left_eq_sub, ← _root_.map_sub, inner_affineFaceNormal_dq]
  simp

end ContinuousLinearMap

namespace ContinuousLinearEquiv

open ContinuousLinearMap TauCeti

variable (L : (Fin 4 → ℝ) ≃L[ℝ] (Fin 4 → ℝ)) (j : Fin 4)

/-- No face of a nondegenerate parallelepiped has zero area vector. -/
@[simp]
theorem affineFaceNormal_ne_zero : L.toContinuousLinearMap.affineFaceNormal j ≠ 0 := by
  intro hz
  have h := L.toContinuousLinearMap.inner_affineFaceNormal_dq j 1
  rw [hz, inner_zero_left, Pi.one_apply, mul_one] at h
  exact L.toLinearEquiv.isUnit_det'.ne_zero h.symm

variable (p : Fin 4 → ℝ) {x : EuclideanSpace ℝ (Fin 4)}

/-- On every front face the normalized parameter normal points outward exactly for a
positive determinant. Outwardness means the whole closed parallelepiped lies in the
corresponding closed half-space. -/
theorem innerSL_normalize_affineFaceNormal_mem_normalCone_iff
    (hx : x ∈ L.toContinuousLinearMap.affineFace p j 1) :
    innerSL ℝ (normalize (L.toContinuousLinearMap.affineFaceNormal j)) ∈
      normalCone ((fun v ↦ dq (p + L v)) '' Icc 0 1) (dq (ofLp x)) ↔
        0 < LinearMap.det L.toLinearMap := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr (L.affineFaceNormal_ne_zero j))
  have cancel (t : ℝ) : ‖L.toContinuousLinearMap.affineFaceNormal j‖⁻¹ * t ≤ 0 ↔ t ≤ 0 :=
    smul_nonpos_iff_nonpos_of_pos_left hp
  simp only [mem_normalCone_iff, forall_mem_image, innerSL_apply_apply,
    ← ContinuousLinearEquiv.coe_coe,
    L.toContinuousLinearMap.inner_normalize_affineFaceNormal_sub p j hx, cancel]
  constructor
  · intro h
    exact lt_of_le_of_ne (by simpa using @h 0 (left_mem_Icc.mpr zero_le_one))
      L.toLinearEquiv.isUnit_det'.ne_zero.symm
  · exact fun hdet v hv ↦ mul_nonpos_of_nonneg_of_nonpos hdet.le (sub_nonpos.mpr (hv.2 j))

/-- The back-face sign in the boundary sum gives an outward unit normal exactly when the
determinant is positive. -/
theorem innerSL_neg_normalize_affineFaceNormal_mem_normalCone_iff
    (hx : x ∈ L.toContinuousLinearMap.affineFace p j 0) :
    innerSL ℝ (-normalize (L.toContinuousLinearMap.affineFaceNormal j)) ∈
      normalCone ((fun v ↦ dq (p + L v)) '' Icc 0 1) (dq (ofLp x)) ↔
        0 < LinearMap.det L.toLinearMap := by
  have hp := inv_pos.mpr (norm_pos_iff.mpr (L.affineFaceNormal_ne_zero j))
  simp only [mem_normalCone_iff, forall_mem_image, innerSL_apply_apply, inner_neg_left,
    ← ContinuousLinearEquiv.coe_coe,
    L.toContinuousLinearMap.inner_normalize_affineFaceNormal_sub p j hx,
    neg_nonpos, mul_nonneg_iff_of_pos_left hp, sub_zero]
  constructor
  · intro h
    exact lt_of_le_of_ne (by simpa using @h 1 (right_mem_Icc.mpr zero_le_one))
      L.toLinearEquiv.isUnit_det'.ne_zero.symm
  · exact fun hdet v hv ↦ mul_nonneg hdet.le (hv.1 j)

end ContinuousLinearEquiv
