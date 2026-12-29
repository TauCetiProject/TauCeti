/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic

/-!
# The Hilbert–Schmidt inner product

For two linear maps `A B : W →L[ℝ] V` out of a finite-dimensional real inner product space, the
**Hilbert–Schmidt inner product** is `⟪A, B⟫_HS = ∑ᵢ ⟪A eᵢ, B eᵢ⟫` for any orthonormal basis `eᵢ`
of the source. It is defined as the metric trace `LinearMap.BilinMap.metricTrace` of the bilinear
form `(u, v) ↦ ⟪A u, B v⟫`, so it does not depend on a basis. It is symmetric and bilinear, and on
the diagonal it is the square of the Frobenius seminorm
`TauCeti.UnitarilyInvariantSeminorm.frobenius` and of the Hilbert–Schmidt norm
`ContinuousLinearMap.hilbertSchmidtNorm`.

## Main definitions

* `ContinuousLinearMap.hilbertSchmidtInner`: the Hilbert–Schmidt inner product `⟪A, B⟫_HS`.
* `ContinuousLinearMap.hilbertSchmidtInnerL`: the continuous linear functional `B ↦ ⟪A, B⟫_HS`.
* `ContinuousLinearMap.hilbertSchmidtInnerSL`: the continuous bilinear map `(A, B) ↦ ⟪A, B⟫_HS`.

## Main statements

* `ContinuousLinearMap.hilbertSchmidtInner_eq_sum`: `⟪A, B⟫_HS = ∑ᵢ ⟪A eᵢ, B eᵢ⟫` in any
  orthonormal basis.
* `ContinuousLinearMap.hilbertSchmidtInner_eq_sum_sum_inner_mul_inner`: the sum of products of
  matrix coefficients in independently chosen source and target orthonormal bases.
* `ContinuousLinearMap.hilbertSchmidtInner_comm`: symmetry.
* `ContinuousLinearMap.hilbertSchmidtInner_add_left`,
  `ContinuousLinearMap.hilbertSchmidtInner_sub_left`,
  `ContinuousLinearMap.hilbertSchmidtInner_neg_left`,
  `ContinuousLinearMap.hilbertSchmidtInner_smul_left` and their right-hand versions: bilinearity.
* `ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_frobenius` and
  `ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm`: `⟪A, A⟫_HS = ‖A‖_F²`
  and `⟪A, A⟫_HS = ‖A‖_HS²`.
* `ContinuousLinearMap.hilbertSchmidtInner_adjoint_right`: `⟪A, B†⟫_HS = tr (B ∘ A)`.
* `ContinuousLinearMap.hilbertSchmidtInner_rankOne_left` and
  `ContinuousLinearMap.hilbertSchmidtInner_rankOne_right`: `⟪x ⊗ y, A⟫_HS = ⟪x, A y⟫` for the
  rank-one map `x ⊗ y = InnerProductSpace.rankOne ℝ x y`, and its mirror image.
* `ContinuousLinearMap.hilbertSchmidtInner_self_nonneg` and
  `ContinuousLinearMap.hilbertSchmidtInner_self_eq_zero_iff`: positive definiteness.
* `ContinuousLinearMap.sq_hilbertSchmidtInner_le`: the Cauchy–Schwarz inequality.
* `ContinuousLinearMap.hilbertSchmidtInner_comp_comp_of_inner_apply_apply`:
  `⟪A ∘ K, B ∘ K⟫_HS = c ⟪A, B⟫_HS` for a multiple `K` of an isometry, `⟪K u, K v⟫ = c ⟪u, v⟫`.
* `ContinuousLinearMap.continuous_hilbertSchmidtInner`: joint continuity.
* `ContinuousLinearMap.abs_hilbertSchmidtInner_le_finrank_mul_norm_mul_norm`:
  `|⟪A, B⟫_HS| ≤ d ‖A‖ ‖B‖` with `d` the dimension of the source.
-/

public section

open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {W V : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The **Hilbert–Schmidt inner product** `⟪A, B⟫_HS = ∑ᵢ ⟪A eᵢ, B eᵢ⟫` of two linear maps out of
a finite-dimensional real inner product space, for any orthonormal basis `eᵢ` of the source
(`ContinuousLinearMap.hilbertSchmidtInner_eq_sum`): the metric trace of the bilinear form
`(u, v) ↦ ⟪A u, B v⟫`, so it does not depend on a basis. -/
noncomputable def hilbertSchmidtInner (A B : W →L[ℝ] V) : ℝ :=
  LinearMap.BilinMap.metricTrace ((innerₗ V).compl₁₂ (A : W →ₗ[ℝ] V) (B : W →ₗ[ℝ] V))

/-- The Hilbert–Schmidt inner product is the metric trace of `(u, v) ↦ ⟪A u, B v⟫`. -/
theorem hilbertSchmidtInner_def (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInner B =
      LinearMap.BilinMap.metricTrace ((innerₗ V).compl₁₂ (A : W →ₗ[ℝ] V) (B : W →ₗ[ℝ] V)) :=
  (rfl)

/-- The Hilbert–Schmidt inner product in an orthonormal basis: `⟪A, B⟫_HS = ∑ᵢ ⟪A eᵢ, B eᵢ⟫`. -/
theorem hilbertSchmidtInner_eq_sum (A B : W →L[ℝ] V) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) : A.hilbertSchmidtInner B = ∑ i, ⟪A (b i), B (b i)⟫_ℝ := by
  simp only [hilbertSchmidtInner_def, LinearMap.BilinMap.metricTrace_eq_sum _ b,
    LinearMap.compl₁₂_apply, innerₗ_apply_apply, coe_coe]

/-- The Hilbert–Schmidt inner product is the sum of products of matrix coefficients. -/
theorem hilbertSchmidtInner_eq_sum_sum_inner_mul_inner (A B : W →L[ℝ] V)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ W) (c : OrthonormalBasis κ ℝ V) :
    A.hilbertSchmidtInner B =
      ∑ i, ∑ j, inner ℝ (A (b i)) (c j) * inner ℝ (B (b i)) (c j) := by
  rw [hilbertSchmidtInner_eq_sum A B b]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [real_inner_comm (B (b i))] using
    (c.sum_inner_mul_inner (A (b i)) (B (b i))).symm

/-- The Hilbert–Schmidt inner product is symmetric. -/
theorem hilbertSchmidtInner_comm (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInner B = B.hilbertSchmidtInner A := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), real_inner_comm (A _)]

/-- The Hilbert–Schmidt inner product vanishes when its left argument is zero. -/
@[simp]
theorem hilbertSchmidtInner_zero_left (B : W →L[ℝ] V) :
    (0 : W →L[ℝ] V).hilbertSchmidtInner B = 0 := by
  simp [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W)]

/-- The Hilbert–Schmidt inner product vanishes when its right argument is zero. -/
@[simp]
theorem hilbertSchmidtInner_zero_right (A : W →L[ℝ] V) : A.hilbertSchmidtInner 0 = 0 := by
  simp [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W)]

/-- The Hilbert–Schmidt inner product is additive in its left argument. -/
theorem hilbertSchmidtInner_add_left (A₁ A₂ B : W →L[ℝ] V) :
    (A₁ + A₂).hilbertSchmidtInner B = A₁.hilbertSchmidtInner B + A₂.hilbertSchmidtInner B := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), add_apply, inner_add_left,
    Finset.sum_add_distrib]

/-- The Hilbert–Schmidt inner product is additive in its right argument. -/
theorem hilbertSchmidtInner_add_right (A B₁ B₂ : W →L[ℝ] V) :
    A.hilbertSchmidtInner (B₁ + B₂) = A.hilbertSchmidtInner B₁ + A.hilbertSchmidtInner B₂ := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), add_apply, inner_add_right,
    Finset.sum_add_distrib]

/-- The Hilbert–Schmidt inner product is homogeneous in its left argument. -/
theorem hilbertSchmidtInner_smul_left (c : ℝ) (A B : W →L[ℝ] V) :
    (c • A).hilbertSchmidtInner B = c * A.hilbertSchmidtInner B := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), smul_apply,
    real_inner_smul_left, Finset.mul_sum]

/-- The Hilbert–Schmidt inner product is homogeneous in its right argument. -/
theorem hilbertSchmidtInner_smul_right (c : ℝ) (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInner (c • B) = c * A.hilbertSchmidtInner B := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), smul_apply,
    real_inner_smul_right, Finset.mul_sum]

/-- The Hilbert–Schmidt inner product is subtractive in its left argument. -/
theorem hilbertSchmidtInner_sub_left (A₁ A₂ B : W →L[ℝ] V) :
    (A₁ - A₂).hilbertSchmidtInner B = A₁.hilbertSchmidtInner B - A₂.hilbertSchmidtInner B := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), sub_apply, inner_sub_left,
    Finset.sum_sub_distrib]

/-- The Hilbert–Schmidt inner product is subtractive in its right argument. -/
theorem hilbertSchmidtInner_sub_right (A B₁ B₂ : W →L[ℝ] V) :
    A.hilbertSchmidtInner (B₁ - B₂) = A.hilbertSchmidtInner B₁ - A.hilbertSchmidtInner B₂ := by
  simp only [hilbertSchmidtInner_eq_sum _ _ (stdOrthonormalBasis ℝ W), sub_apply, inner_sub_right,
    Finset.sum_sub_distrib]

/-- The Hilbert–Schmidt inner product changes sign with its left argument. -/
theorem hilbertSchmidtInner_neg_left (A B : W →L[ℝ] V) :
    (-A).hilbertSchmidtInner B = -A.hilbertSchmidtInner B := by
  simpa using hilbertSchmidtInner_smul_left (-1) A B

/-- The Hilbert–Schmidt inner product changes sign with its right argument. -/
theorem hilbertSchmidtInner_neg_right (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInner (-B) = -A.hilbertSchmidtInner B := by
  simpa using hilbertSchmidtInner_smul_right (-1) A B

/-- The Hilbert–Schmidt inner product `(A, B) ↦ ⟪A, B⟫_HS` as a continuous bilinear map. -/
noncomputable def hilbertSchmidtInnerSL : (W →L[ℝ] V) →L[ℝ] (W →L[ℝ] V) →L[ℝ] ℝ :=
  ∑ i, (innerSL ℝ (E := V)).bilinearComp (apply ℝ V (stdOrthonormalBasis ℝ W i))
    (apply ℝ V (stdOrthonormalBasis ℝ W i))

/-- The Hilbert–Schmidt inner product `B ↦ ⟪A, B⟫_HS` with a fixed left argument, as a continuous
linear functional. -/
noncomputable def hilbertSchmidtInnerL (A : W →L[ℝ] V) : (W →L[ℝ] V) →L[ℝ] ℝ :=
  hilbertSchmidtInnerSL A

@[simp]
theorem hilbertSchmidtInnerSL_apply (A : W →L[ℝ] V) :
    hilbertSchmidtInnerSL A = A.hilbertSchmidtInnerL :=
  (rfl)

@[simp]
theorem hilbertSchmidtInnerL_apply (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInnerL B = A.hilbertSchmidtInner B := by
  simp [hilbertSchmidtInnerL, hilbertSchmidtInnerSL,
    hilbertSchmidtInner_eq_sum A B (stdOrthonormalBasis ℝ W)]

/-- The Hilbert–Schmidt inner product is jointly continuous for the operator norm. -/
theorem continuous_hilbertSchmidtInner :
    Continuous fun A : (W →L[ℝ] V) × (W →L[ℝ] V) ↦ A.1.hilbertSchmidtInner A.2 := by
  simpa using (hilbertSchmidtInnerSL (W := W) (V := V)).isBoundedBilinearMap.continuous

/-- The Hilbert–Schmidt inner product is controlled by the operator norms:
`|⟪A, B⟫_HS| ≤ d ‖A‖ ‖B‖`, where `d` is the dimension of the source. -/
theorem abs_hilbertSchmidtInner_le_finrank_mul_norm_mul_norm (A B : W →L[ℝ] V) :
    |A.hilbertSchmidtInner B| ≤ Module.finrank ℝ W * ‖A‖ * ‖B‖ := by
  set b := stdOrthonormalBasis ℝ W
  rw [hilbertSchmidtInner_eq_sum _ _ b, mul_assoc]
  calc |∑ i, ⟪A (b i), B (b i)⟫_ℝ| ≤ ∑ _i : Fin (Module.finrank ℝ W), ‖A‖ * ‖B‖ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (abs_real_inner_le_norm _ _).trans ?_
        calc ‖A (b i)‖ * ‖B (b i)‖ ≤ (‖A‖ * ‖b i‖) * (‖B‖ * ‖b i‖) := by
              gcongr <;> exact le_opNorm _ _
          _ = ‖A‖ * ‖B‖ := by rw [b.orthonormal.1 i]; ring
    _ = _ := by simp

/-- On the diagonal, the Hilbert–Schmidt inner product is the square of the Frobenius seminorm:
`⟪A, A⟫_HS = ‖A‖_F²`. -/
theorem hilbertSchmidtInner_self_eq_sq_frobenius (A : W →L[ℝ] V) :
    A.hilbertSchmidtInner A =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ W V A.toLinearMap ^ 2 := by
  set b := stdOrthonormalBasis ℝ W
  rw [hilbertSchmidtInner_eq_sum _ _ b, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
  simp

/-- On the diagonal, the Hilbert–Schmidt inner product is the square of the Hilbert–Schmidt norm:
`⟪A, A⟫_HS = ‖A‖_HS²`. -/
theorem hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (A : W →L[ℝ] V) :
    A.hilbertSchmidtInner A = A.hilbertSchmidtNorm ^ 2 := by
  rw [hilbertSchmidtInner_self_eq_sq_frobenius, hilbertSchmidtNorm_eq_frobenius]

/-- The Hilbert–Schmidt inner product is nonnegative on the diagonal. -/
theorem hilbertSchmidtInner_self_nonneg (A : W →L[ℝ] V) : 0 ≤ A.hilbertSchmidtInner A := by
  rw [hilbertSchmidtInner_self_eq_sq_frobenius]
  exact sq_nonneg _

/-- Pairing with a rank-one map: `⟪x ⊗ y, A⟫_HS = ⟪x, A y⟫`, where
`InnerProductSpace.rankOne ℝ x y = ⟪y, ·⟫ • x` has the matrix coefficients `xⱼ yₖ`. -/
@[simp]
theorem hilbertSchmidtInner_rankOne_left (x : V) (y : W) (A : W →L[ℝ] V) :
    (InnerProductSpace.rankOne ℝ x y).hilbertSchmidtInner A = ⟪x, A y⟫_ℝ := by
  set b := stdOrthonormalBasis ℝ W
  conv_rhs => rw [← b.sum_repr' y]
  simp [hilbertSchmidtInner_eq_sum _ _ b, inner_smul_left, inner_sum, inner_smul_right,
    real_inner_comm]

/-- Pairing with a rank-one map: `⟪A, x ⊗ y⟫_HS = ⟪A y, x⟫`, where
`InnerProductSpace.rankOne ℝ x y = ⟪y, ·⟫ • x`. -/
@[simp]
theorem hilbertSchmidtInner_rankOne_right (A : W →L[ℝ] V) (x : V) (y : W) :
    A.hilbertSchmidtInner (InnerProductSpace.rankOne ℝ x y) = ⟪A y, x⟫_ℝ := by
  rw [hilbertSchmidtInner_comm, hilbertSchmidtInner_rankOne_left, real_inner_comm]

/-- The Hilbert–Schmidt inner product is positive definite: `⟪A, A⟫_HS = 0` exactly when
`A = 0`. -/
@[simp]
theorem hilbertSchmidtInner_self_eq_zero_iff (A : W →L[ℝ] V) :
    A.hilbertSchmidtInner A = 0 ↔ A = 0 := by
  rw [hilbertSchmidtInner_self_eq_sq_frobenius, sq_eq_zero_iff,
    TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_zero_iff, ← toLinearMap_zero, coe_inj]

/-- **The Cauchy–Schwarz inequality** for the Hilbert–Schmidt inner product:
`⟪A, B⟫_HS² ≤ ⟪A, A⟫_HS ⟪B, B⟫_HS`. -/
theorem sq_hilbertSchmidtInner_le (A B : W →L[ℝ] V) :
    A.hilbertSchmidtInner B ^ 2 ≤ A.hilbertSchmidtInner A * B.hilbertSchmidtInner B := by
  let b := stdOrthonormalBasis ℝ W
  simp only [hilbertSchmidtInner_eq_sum _ _ b, real_inner_self_eq_norm_sq]
  refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [← sq_abs]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)

/-- Precomposition with a multiple of an isometry scales the Hilbert–Schmidt inner product: if
`⟪K u, K v⟫ = c ⟪u, v⟫` for an endomorphism `K` of the source, then
`⟪A ∘ K, B ∘ K⟫_HS = c ⟪A, B⟫_HS`. -/
theorem hilbertSchmidtInner_comp_comp_of_inner_apply_apply {K : W →L[ℝ] W} {c : ℝ}
    (hK : ∀ u v, ⟪K u, K v⟫_ℝ = c * ⟪u, v⟫_ℝ) (A B : W →L[ℝ] V) :
    (A ∘L K).hilbertSchmidtInner (B ∘L K) = c * A.hilbertSchmidtInner B := by
  let b := stdOrthonormalBasis ℝ W
  rcases isEmpty_or_nonempty (Fin (Module.finrank ℝ W)) with _ | ⟨⟨i₀⟩⟩
  · simp [hilbertSchmidtInner_eq_sum _ _ b]
  have hc0 : 0 ≤ c := by
    have h := hK (b i₀) (b i₀)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow,
      mul_one] at h
    exact h ▸ sq_nonneg _
  rcases hc0.eq_or_lt with rfl | hpos
  · have hK0 (u : W) : K u = 0 := by rw [← inner_self_eq_zero (𝕜 := ℝ), hK, zero_mul]
    simp [hilbertSchmidtInner_eq_sum _ _ b, hK0]
  -- The vectors `K eᵢ / √c` form a second orthonormal basis.
  have hon : Orthonormal ℝ fun i ↦ (√c)⁻¹ • K (b i) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [real_inner_smul_left, real_inner_smul_right, hK, orthonormal_iff_ite.1 b.orthonormal,
      ← mul_assoc, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc0, inv_mul_cancel₀ hpos.ne',
      one_mul]
  have : Nonempty (Fin (Module.finrank ℝ W)) := ⟨i₀⟩
  let b' := (basisOfOrthonormalOfCardEqFinrank hon (by simp)).toOrthonormalBasis (by simpa)
  have hb' (i) : K (b i) = √c • b' i := by
    simp [b', smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne']
  rw [hilbertSchmidtInner_eq_sum _ _ b, hilbertSchmidtInner_eq_sum _ _ b', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_apply, comp_apply, hb', map_smul, map_smul, real_inner_smul_left,
    real_inner_smul_right, ← mul_assoc, Real.mul_self_sqrt hc0]

section Adjoint

variable [CompleteSpace V]

/-- Pairing with an adjoint is a trace: `⟪A, B†⟫_HS = tr (B ∘ A)`. -/
theorem hilbertSchmidtInner_adjoint_right (A : W →L[ℝ] V) (B : V →L[ℝ] W) :
    A.hilbertSchmidtInner (adjoint B) = LinearMap.trace ℝ W (B ∘L A).toLinearMap := by
  set b := stdOrthonormalBasis ℝ W
  rw [hilbertSchmidtInner_eq_sum _ _ b, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjoint_inner_right, real_inner_comm, coe_coe, comp_apply]

end Adjoint

section SymmetricPart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The symmetric part of an endomorphism has at most its squared Hilbert–Schmidt norm. -/
theorem hilbertSchmidtInner_symmPart_self_le (S : E →L[ℝ] E) :
    ((2 : ℝ)⁻¹ • (S + adjoint S)).hilbertSchmidtInner
      ((2 : ℝ)⁻¹ • (S + adjoint S)) ≤ S.hilbertSchmidtInner S := by
  simpa only [hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm] using
    pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _)
      S.hilbertSchmidtNorm_two_inv_smul_add_adjoint_le_of_finiteDimensional 2

end SymmetricPart

end ContinuousLinearMap
