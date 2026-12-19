/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.SquareRoot
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Topology.Instances.Matrix

/-!
# Congruence normalization of complex symmetric matrices

A nonsingular complex symmetric matrix `H` is congruent to the identity: its quadratic form is
`∑ (L x)ᵢ ^ 2` for a linear automorphism `L` of `ℂⁿ` whose real Jacobian is `‖det H‖`
(`TauCeti.exists_complex_quadratic_normalization`). Near a fixed symmetric `A`, the square root
`R = √(A⁻¹ H)` (`TauCeti.sqrtNearOne`) is a congruence `Rᵀ A R = H`
(`TauCeti.transpose_sqrtNearOne_mul_mul_sqrtNearOne`,
`TauCeti.exists_continuousAt_eventually_transpose_mul_mul_eq`), so on a compact set of nonsingular
symmetric matrices the normalizing coordinates and their inverses can be chosen with a common norm
bound (`TauCeti.exists_bounded_complex_quadratic_normalization`).
-/

public section

open Filter LinearMap Matrix Metric Set Topology

namespace TauCeti

open scoped Matrix.Norms.Operator

/-- For complex symmetric `A` and `H` with `A⁻¹ * H` within distance `1` of `1`, the square root
`R = sqrtNearOne (A⁻¹ * H)` is a congruence from `A` to `H`: `Rᵀ * A * R = H`. The closeness
forces `A` to be invertible. -/
theorem transpose_sqrtNearOne_mul_mul_sqrtNearOne {n : ℕ} {A H : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsSymm) (hH : H.IsSymm) (hclose : ‖A⁻¹ * H - 1‖ < 1) :
    (sqrtNearOne _ (A⁻¹ * H))ᵀ * A * sqrtNearOne _ (A⁻¹ * H) = H := by
  have hdet : IsUnit A.det := by
    by_contra h
    rw [Matrix.nonsing_inv_apply_not_isUnit A h, Matrix.zero_mul, zero_sub, norm_neg] at hclose
    cases isEmpty_or_nonempty (Fin n) with
    | inl _ => exact h (by simp [Matrix.det_isEmpty])
    | inr _ => exact lt_irrefl (1 : ℝ) (by rwa [norm_one] at hclose)
  let adj : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun R ↦ A⁻¹ * Rᵀ * A
  let X := A⁻¹ * H - 1
  have hadj : Continuous adj :=
    (continuous_const.mul continuous_id.matrix_transpose).mul continuous_const
  have hm (P Q : Matrix (Fin n) (Fin n) ℂ) : adj (P * Q) = adj Q * adj P := by
    simp only [adj, transpose_mul, Matrix.mul_assoc, A.mul_nonsing_inv_cancel_left _ hdet]
  have h₁ : adj 1 = 1 := by simp [adj, A.nonsing_inv_mul hdet]
  have hX : adj X = X := by
    simp only [X, adj, transpose_sub, transpose_one, transpose_mul, transpose_nonsing_inv,
      hA.eq, hH.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc, A.nonsing_inv_mul hdet]
  have hpow (j : ℕ) : adj (X ^ j) = X ^ j := by
    induction j with
    | zero => simpa only [pow_zero] using h₁
    | succ j ih =>
      rw [pow_succ, hm, hX, ih, ← pow_succ']
      exact pow_succ X j
  let T := sqrtNearOne _ (A⁻¹ * H)
  let L : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := adj
      map_add' := fun P Q ↦ by simp [adj, Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c P ↦ by simp [adj] }
  have hsum : HasSum (fun j ↦ Ring.choose (2⁻¹ : ℝ) j • X ^ j) (adj T) := by
    have hT : HasSum (fun j ↦ Ring.choose (2⁻¹ : ℝ) j • X ^ j) T :=
      hasSum_sqrtNearOne hclose
    have h := hT.map L hadj
    have hL (j : ℕ) : L (X ^ j) = X ^ j := hpow j
    -- `L` is `adj` bundled as a real linear map.
    change HasSum (fun j ↦ Ring.choose (2⁻¹ : ℝ) j • X ^ j) (L T)
    simpa only [Function.comp_def, map_smul, hL] using h
  have hfix : adj T = T := hsum.unique (hasSum_sqrtNearOne hclose)
  have hAT : Tᵀ * A = A * T := by
    simpa only [adj, ← Matrix.mul_assoc, A.mul_nonsing_inv hdet, Matrix.one_mul] using
      congrArg (fun S ↦ A * S) hfix
  -- `T` is the local name of the square root in the goal.
  change Tᵀ * A * T = H
  rw [hAT, Matrix.mul_assoc, show T * T = A⁻¹ * H from mul_self_sqrtNearOne hclose,
    A.mul_nonsing_inv_cancel_left H hdet]

/-- A nonsingular complex symmetric form is a sum of squares in suitable coordinates.
The modulus of its determinant is the real Jacobian of the change of coordinates. -/
theorem exists_complex_quadratic_normalization {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsSymm) (hdet : H.det ≠ 0) :
    ∃ L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ),
      (∀ x, H.toBilin' x x = ∑ i, (L x i) ^ 2) ∧
      LinearMap.det (L.toLinearMap.restrictScalars ℝ) = ‖H.det‖ := by
  let B := H.toBilin'
  have hb : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hH
  have hd : B.Nondegenerate := BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr hdet
  let D := (1 : Matrix (Fin n) (Fin n) ℂ).toBilin'
  have hds : D.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (by simp)
  have hdd : D.Nondegenerate := BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (by simp)
  have halt {Q : LinearMap.BilinForm ℂ (Fin n → ℂ)} (hq : Q.IsSymm) :
      Q.IsAlt → Q = 0 :=
    TauCeti.BilinForm.eq_zero_of_isSymm_of_isAlt
      (fun _ _ h ↦ mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h) hq
  obtain ⟨e⟩ := hb.equivalent_of_finrank_eq IsAlgClosed.isSquare hd (halt hb)
    hds hdd (halt hds) rfl
  let L := e.toLinearEquiv
  have hcomp : D.comp
      L.toLinearMap L.toLinearMap = B := by
    exact LinearMap.ext₂ fun x y ↦ e.map_app' x y
  refine ⟨L, fun x ↦ ?_, ?_⟩
  · -- `B` is the local name of `H.toBilin'`.
    change B x x = _
    rw [← hcomp]
    simp [D, Matrix.toBilin'_apply', dotProduct, pow_two]
  · have h := BilinForm.det_toMatrix_comp (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n))
      D L.toLinearMap
    rw [hcomp] at h
    have hh : ((BilinForm.toMatrix (Pi.basisFun ℂ (Fin n))) B) = H := by
      rw [BilinForm.toMatrix_basisFun, show B = H.toBilin' by rfl, BilinForm.toMatrix'_toBilin']
    have hD : ((BilinForm.toMatrix (Pi.basisFun ℂ (Fin n))) D) = 1 := by
      rw [BilinForm.toMatrix_basisFun,
        show D = (1 : Matrix (Fin n) (Fin n) ℂ).toBilin' by rfl, BilinForm.toMatrix'_toBilin']
    rw [hh, hD, Matrix.det_one, mul_one, LinearMap.det_toMatrix] at h
    rw [LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq]
    simpa only [norm_pow] using (congrArg norm h).symm

open scoped Matrix.Norms.Operator in
/-- For an invertible matrix `A`, there is a map `R`, continuous at `A`, with `R A = 1`, such that
`(R H)ᵀ * A * R H = H` for every symmetric `H` near `A` (vacuous if `A` is not symmetric). -/
theorem exists_continuousAt_eventually_transpose_mul_mul_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdet : IsUnit A.det) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ,
      ContinuousAt R A ∧ R A = 1 ∧
        ∀ᶠ H in 𝓝 A, H.IsSymm → (R H)ᵀ * A * R H = H := by
  let C : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun H ↦ A⁻¹ * H
  have hC : Continuous C := continuous_const.mul continuous_id
  have hC₁ : C A = 1 := A.nonsing_inv_mul hdet
  let R := sqrtNearOne (Matrix (Fin n) (Fin n) ℂ) ∘ C
  have hca : Tendsto C (𝓝 A) (𝓝 1) := hC₁ ▸ hC.tendsto A
  refine ⟨R, continuousAt_sqrtNearOne.comp_of_eq hC.continuousAt hC₁,
    by simp [R, hC₁, sqrtNearOne_one], ?_⟩
  -- Near `A`, the matrix `A⁻¹ * H` lies in the unit ball about `1`, where the square root is a
  -- congruence from `A` to `H`.
  by_cases hA : A.IsSymm
  · filter_upwards [hca.eventually (Metric.ball_mem_nhds 1 one_pos)] with H hH hsym
    exact transpose_sqrtNearOne_mul_mul_sqrtNearOne hA hsym (by simpa [C, dist_eq_norm] using hH)
  · -- Symmetric matrices form a closed set, so no symmetric matrix is near `A`.
    filter_upwards [(isClosed_eq continuous_id.matrix_transpose continuous_id).isOpen_compl.mem_nhds
      (show A ∈ {H : Matrix (Fin n) (Fin n) ℂ | Hᵀ = H}ᶜ from hA)] with H hH hsym
    exact (hH hsym).elim

private theorem eventually_exists_bounded_complex_quadratic_normalization
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsSymm) (hdet : A.det ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ H in 𝓝 A, H.IsSymm →
      ∃ L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ),
        ‖L.toContinuousLinearMap‖ ≤ M ∧ ‖L.symm.toContinuousLinearMap‖ ≤ M ∧
        (∀ x, H.toBilin' x x = ∑ i, (L x i) ^ 2) ∧
        LinearMap.det (L.toLinearEquiv.toLinearMap.restrictScalars ℝ) = ‖H.det‖ := by
  obtain ⟨L₀, hL₀, hdet₀⟩ := exists_complex_quadratic_normalization hA hdet
  obtain ⟨R, hR, hR₁, hcongr⟩ :=
    exists_continuousAt_eventually_transpose_mul_mul_eq (isUnit_iff_ne_zero.mpr hdet)
  -- Step 1: near `A`, `R H` and `(R H)⁻¹` are close to `1`, hence bounded and invertible.
  let toCLM := (Matrix.toLin' (R := ℂ) (m := Fin n) (n := Fin n)).trans
    (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin n → ℂ) (F' := Fin n → ℂ))
  have hc : Continuous toCLM := toCLM.toLinearMap.continuous_of_finiteDimensional
  have hbd : ∀ᶠ B in 𝓝 (1 : Matrix (Fin n) (Fin n) ℂ), ‖toCLM B‖ < ‖toCLM 1‖ + 1 :=
    hc.continuousAt.norm.eventually_lt (continuousAt_const (x := (1 : Matrix (Fin n) (Fin n) ℂ)))
      (by linarith)
  have hRinv : ContinuousAt (fun H ↦ (R H)⁻¹) A :=
    hR.matrix_inv (by rw [hR₁, Matrix.det_one]; exact one_ne_zero)
  have ht : Tendsto R (𝓝 A) (𝓝 1) := hR₁ ▸ hR
  have hti : Tendsto (fun H ↦ (R H)⁻¹) (𝓝 A) (𝓝 1) := by
    -- `ContinuousAt` is by definition this `Tendsto` statement.
    change Tendsto (fun H ↦ (R H)⁻¹) (𝓝 A) (𝓝 ((R A)⁻¹)) at hRinv
    simpa only [hR₁, inv_one] using hRinv
  have hu : ∀ᶠ H in 𝓝 A, IsUnit (R H).det := by
    refine ht.eventually (p := fun B ↦ IsUnit (Matrix.det B)) ?_
    have hd : ContinuousAt (fun B : Matrix (Fin n) (Fin n) ℂ ↦ B.det) 1 :=
      continuous_id.matrix_det.continuousAt
    filter_upwards [hd.eventually_ne (by simp : Matrix.det (1 : Matrix (Fin n) (Fin n) ℂ) ≠ 0)]
      with B hB using isUnit_iff_ne_zero.mpr hB
  -- Step 2: the coordinates `L = L₀ ∘ R H`, using `(R H)ᵀ * A * R H = H`.
  let e₀ := L₀.toContinuousLinearEquiv
  let M := max ‖e₀.toContinuousLinearMap‖ ‖e₀.symm.toContinuousLinearMap‖ * (‖toCLM 1‖ + 1)
  refine ⟨M, mul_nonneg ((norm_nonneg _).trans (le_max_left ..)) (by positivity), ?_⟩
  filter_upwards [hcongr, ht.eventually hbd, hti.eventually hbd, hu] with H hcon hb hbi hu
  intro hH
  let e := ((R H).toLinearEquiv (Pi.basisFun ℂ (Fin n)) hu).toContinuousLinearEquiv
  let L := e.trans e₀
  have he : e.toContinuousLinearMap = toCLM (R H) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (R H).toLinearEquiv_basisFun_apply hu x
  have hei : e.symm.toContinuousLinearMap = toCLM (R H)⁻¹ := by
    apply ContinuousLinearMap.ext
    intro x
    exact (R H).toLinearEquiv_basisFun_symm_apply hu x
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · refine (ContinuousLinearMap.opNorm_comp_le e₀.toContinuousLinearMap
      e.toContinuousLinearMap).trans ?_
    rw [he]
    exact mul_le_mul (le_max_left ..) hb.le (norm_nonneg _)
      ((norm_nonneg _).trans (le_max_left ..))
  · refine (ContinuousLinearMap.opNorm_comp_le e.symm.toContinuousLinearMap
      e₀.symm.toContinuousLinearMap).trans ?_
    rw [hei, mul_comm]
    exact mul_le_mul (le_max_right ..) hbi.le (norm_nonneg _)
      ((norm_nonneg _).trans (le_max_right ..))
  · intro x
    have hbil : A.toBilin'.comp (R H).mulVecLin (R H).mulVecLin = H.toBilin' := by
      rw [Matrix.toBilin'_comp, hcon hH]
    rw [← hbil]
    -- Unfold `BilinForm.comp`; `L x` is `L₀ (R H *ᵥ x)` by definition of the composite.
    change A.toBilin' ((R H).mulVecLin x) ((R H).mulVecLin x) = ∑ i, (L x i) ^ 2
    rw [hL₀]
    rfl
  · have hedet : LinearMap.det e.toLinearEquiv.toLinearMap = (R H).det := by
      rw [← LinearMap.det_toMatrix' e.toLinearEquiv.toLinearMap]
      exact congrArg Matrix.det (Matrix.toMatrix'_mulVecLin _)
    have hcomp :
        L.toLinearEquiv.toLinearMap.restrictScalars ℝ =
          (L₀.toLinearMap.restrictScalars ℝ).comp (e.toLinearEquiv.toLinearMap.restrictScalars ℝ) :=
      rfl
    have hd := congrArg (fun B : Matrix (Fin n) (Fin n) ℂ ↦ ‖B.det‖) (hcon hH)
    simp only [Matrix.det_mul, Matrix.det_transpose, norm_mul] at hd
    rw [hcomp, LinearMap.det_comp, hdet₀, LinearMap.det_restrictScalars_eq_normSq,
      hedet, Complex.normSq_eq_norm_sq, ← hd]
    ring

/-- On a compact family of nonsingular complex symmetric forms, the coordinates and their
inverses can be chosen with uniformly bounded norms. -/
theorem exists_bounded_complex_quadratic_normalization {n : ℕ}
    {K : Set (Matrix (Fin n) (Fin n) ℂ)} (hK : IsCompact K)
    (hKs : ∀ H ∈ K, H.IsSymm) (hKd : ∀ H ∈ K, H.det ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ H ∈ K, ∃ L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ),
      ‖L.toContinuousLinearMap‖ ≤ M ∧ ‖L.symm.toContinuousLinearMap‖ ≤ M ∧
      (∀ x, H.toBilin' x x = ∑ i, (L x i) ^ 2) ∧
      LinearMap.det (L.toLinearEquiv.toLinearMap.restrictScalars ℝ) = ‖H.det‖ := by
  classical
  choose M hM hloc using fun H hH ↦
    eventually_exists_bounded_complex_quadratic_normalization (hKs H hH) (hKd H hH)
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover' _ hloc
  refine ⟨∑ H ∈ T, M H H.property, Finset.sum_nonneg fun H _ ↦ hM H H.property, ?_⟩
  intro H hH
  obtain ⟨A, hAT, hAH⟩ := mem_iUnion₂.1 (hT hH)
  obtain ⟨L, hL, hLi, hq, hj⟩ := hAH (hKs H hH)
  have hle := Finset.single_le_sum (f := fun B : K ↦ M B B.property)
    (fun B _ ↦ hM B B.property) hAT
  exact ⟨L, hL.trans hle, hLi.trans hle, hq, hj⟩


end TauCeti
