/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix energy norms

The energy norm of a vector is `‖v‖_A = √(Re (v* A v))` (`Matrix.energyNorm`).
The energy operator norm `Matrix.energyOpNorm A M` is the least nonnegative constant bounding
`‖M v‖_A` by a multiple of `‖v‖_A`, with value zero when no such constant exists.
For positive semidefinite `A`, the vector norm is the Euclidean norm after applying `CFC.sqrt A`;
for positive definite `A`, the operator norm bounds matrix-vector multiplication and is at most
`‖A^{1/2} M A^{-1/2}‖`.
-/

public section

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- The energy norm `‖v‖_A = √(Re (v* A v))` of a vector `v` for a matrix `A`; for `A = 1` it is
the Euclidean norm. It is a norm when `A` is positive definite. -/
noncomputable def energyNorm (A : Matrix ι ι 𝕜) (v : ι → 𝕜) : ℝ :=
  √(RCLike.re (star v ⬝ᵥ (A *ᵥ v)))

/-- The defining formula of `Matrix.energyNorm`. -/
theorem energyNorm_def (A : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    energyNorm A v = √(RCLike.re (star v ⬝ᵥ (A *ᵥ v))) :=
  (rfl)

/-- The energy norm is nonnegative. -/
theorem energyNorm_nonneg (A : Matrix ι ι 𝕜) (v : ι → 𝕜) : 0 ≤ energyNorm A v :=
  Real.sqrt_nonneg _

/-- The energy norm of the zero vector is `0`. -/
@[simp]
theorem energyNorm_zero_right (A : Matrix ι ι 𝕜) : energyNorm A 0 = 0 := by
  simp [energyNorm_def]

/-- For a Gram matrix `Lᴴ L`, the energy norm of `v` is the Euclidean norm of `L v`. -/
theorem energyNorm_conjTranspose_mul_self {κ : Type*} [Fintype κ] (L : Matrix κ ι 𝕜)
    (v : ι → 𝕜) : energyNorm (Lᴴ * L) v = ‖WithLp.toLp 2 (L *ᵥ v)‖ := by
  rw [energyNorm_def, EuclideanSpace.norm_eq, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  congr 1
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, map_sum]
  norm_cast

/-- For `A = 1` the energy norm is the Euclidean norm. -/
@[simp]
theorem energyNorm_one [DecidableEq ι] (v : ι → 𝕜) : energyNorm 1 v = ‖WithLp.toLp 2 v‖ := by
  simpa using energyNorm_conjTranspose_mul_self (1 : Matrix ι ι 𝕜) v

/-- The square of the energy norm is the quadratic form for a positive semidefinite matrix. -/
theorem energyNorm_sq {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) (v : ι → 𝕜) :
    energyNorm A v ^ 2 = RCLike.re (star v ⬝ᵥ (A *ᵥ v)) := by
  rw [energyNorm_def, Real.sq_sqrt (RCLike.nonneg_iff.1 (hA.dotProduct_mulVec_nonneg v)).1]

/-- Scaling a vector scales its energy norm by the absolute value of the scalar. -/
@[simp]
theorem energyNorm_smul (A : Matrix ι ι 𝕜) (c : 𝕜) (v : ι → 𝕜) :
    energyNorm A (c • v) = ‖c‖ * energyNorm A v := by
  rw [energyNorm_def, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, RCLike.star_def, RCLike.conj_mul]
  simp only [smul_eq_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
  rw [Real.sqrt_mul (sq_nonneg ‖c‖), Real.sqrt_sq (norm_nonneg c), energyNorm_def]

/-- Negating a vector preserves its energy norm. -/
@[simp]
theorem energyNorm_neg (A : Matrix ι ι 𝕜) (v : ι → 𝕜) : energyNorm A (-v) = energyNorm A v := by
  simpa only [neg_one_smul, norm_neg, norm_one, one_mul] using energyNorm_smul A (-1) v

/-- The energy norm of a difference is symmetric in its arguments. -/
theorem energyNorm_sub_comm (A : Matrix ι ι 𝕜) (v w : ι → 𝕜) :
    energyNorm A (v - w) = energyNorm A (w - v) := by
  rw [← neg_sub w v, energyNorm_neg]

open scoped Classical in
/-- For a positive semidefinite matrix, the energy norm is the Euclidean norm after applying
its square root. -/
theorem energyNorm_eq_norm_sqrt_mulVec {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) (v : ι → 𝕜) :
    energyNorm A v = ‖WithLp.toLp 2 (CFC.sqrt A *ᵥ v)‖ := by
  classical
  have h := energyNorm_conjTranspose_mul_self (CFC.sqrt A) v
  simpa only [← star_eq_conjTranspose, (CFC.sqrt_nonneg A).star_eq,
    CFC.sqrt_mul_sqrt_self A hA.nonneg] using h

/-- The triangle inequality for the energy norm of a positive semidefinite matrix. -/
theorem energyNorm_add_le {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) (v w : ι → 𝕜) :
    energyNorm A (v + w) ≤ energyNorm A v + energyNorm A w := by
  classical
  simpa only [energyNorm_eq_norm_sqrt_mulVec hA, mulVec_add, WithLp.toLp_add] using
    norm_add_le (WithLp.toLp 2 (CFC.sqrt A *ᵥ v)) (WithLp.toLp 2 (CFC.sqrt A *ᵥ w))

/-- The energy norm of a positive definite matrix vanishes exactly at the zero vector. -/
@[simp]
theorem energyNorm_eq_zero_iff {A : Matrix ι ι 𝕜} (hA : A.PosDef) (v : ι → 𝕜) :
    energyNorm A v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ energyNorm_zero_right A⟩
  by_contra hv
  have hp := (RCLike.pos_iff.1 (hA.dotProduct_mulVec_pos hv)).1
  have := energyNorm_sq hA.posSemidef v
  rw [h, zero_pow two_ne_zero] at this
  exact hp.ne' this.symm

/-- The operator norm `‖M‖_A` of a matrix `M` in the energy norm of `A`: the least `c ≥ 0` with
`‖M v‖_A ≤ c ‖v‖_A` for every `v`, and the junk value `0` when there is no such `c` (which does
not happen for positive definite `A`). -/
noncomputable def energyOpNorm (A M : Matrix ι ι 𝕜) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v}

/-- The defining formula of `Matrix.energyOpNorm`. -/
theorem energyOpNorm_def (A M : Matrix ι ι 𝕜) :
    energyOpNorm A M = sInf {c : ℝ | 0 ≤ c ∧ ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v} :=
  (rfl)

/-- The energy operator norm is nonnegative. -/
theorem energyOpNorm_nonneg (A M : Matrix ι ι 𝕜) : 0 ≤ energyOpNorm A M :=
  Real.sInf_nonneg fun _ hc ↦ hc.1

/-- A constant `c ≥ 0` with `‖M v‖_A ≤ c ‖v‖_A` for every `v` bounds `‖M‖_A`. -/
theorem energyOpNorm_le {A M : Matrix ι ι 𝕜} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v) : energyOpNorm A M ≤ c :=
  csInf_le ⟨0, fun _ hd ↦ hd.1⟩ ⟨hc, h⟩

variable [DecidableEq ι]

/-- For positive definite `A`, `‖M v‖_A ≤ ‖A^{1/2} M A^{-1/2}‖ ‖v‖_A` for every `v`. -/
theorem energyNorm_mulVec_le_l2_opNorm_mul {A : Matrix ι ι 𝕜} (hA : A.PosDef)
    (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    energyNorm A (M *ᵥ v) ≤ ‖CFC.sqrt A * M * (CFC.sqrt A)⁻¹‖ * energyNorm A v := by
  have hX : (CFC.sqrt A * M * (CFC.sqrt A)⁻¹) *ᵥ (CFC.sqrt A *ᵥ v) = CFC.sqrt A *ᵥ (M *ᵥ v) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hA.isUnit_det_sqrt,
      Matrix.mul_one, mulVec_mulVec]
  have h := l2_opNorm_mulVec (CFC.sqrt A * M * (CFC.sqrt A)⁻¹) (WithLp.toLp 2 (CFC.sqrt A *ᵥ v))
  rw [WithLp.ofLp_toLp, hX] at h
  simpa only [energyNorm_eq_norm_sqrt_mulVec hA.posSemidef,
    PiLp.coe_symm_continuousLinearEquiv] using h

/-- For positive definite `A`, the energy norm of `M` is at most the spectral norm of
`A^{1/2} M A^{-1/2}`. -/
theorem energyOpNorm_le_l2_opNorm {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M : Matrix ι ι 𝕜) :
    energyOpNorm A M ≤ ‖CFC.sqrt A * M * (CFC.sqrt A)⁻¹‖ :=
  energyOpNorm_le (norm_nonneg _) (energyNorm_mulVec_le_l2_opNorm_mul hA M)

omit [DecidableEq ι] in
/-- For positive definite `A`, `‖M v‖_A ≤ ‖M‖_A ‖v‖_A` for every `v`. -/
theorem energyNorm_mulVec_le {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M : Matrix ι ι 𝕜) (v : ι → 𝕜) :
    energyNorm A (M *ᵥ v) ≤ energyOpNorm A M * energyNorm A v := by
  classical
  have hmem : ‖CFC.sqrt A * M * (CFC.sqrt A)⁻¹‖ ∈
      {c : ℝ | 0 ≤ c ∧ ∀ v, energyNorm A (M *ᵥ v) ≤ c * energyNorm A v} :=
    ⟨norm_nonneg _, energyNorm_mulVec_le_l2_opNorm_mul hA M⟩
  rcases (energyNorm_nonneg A v).eq_or_lt with h0 | hpos
  · have h := energyNorm_mulVec_le_l2_opNorm_mul hA M v
    rw [← h0, mul_zero] at h ⊢
    exact h
  rw [← div_le_iff₀ hpos, energyOpNorm_def]
  exact le_csInf ⟨_, hmem⟩ fun c hc ↦ (div_le_iff₀ hpos).2 (hc.2 v)

omit [DecidableEq ι] in
/-- The energy operator norm of the zero matrix is zero. -/
@[simp]
theorem energyOpNorm_zero (A : Matrix ι ι 𝕜) : energyOpNorm A 0 = 0 := by
  apply le_antisymm _ (energyOpNorm_nonneg _ _)
  exact energyOpNorm_le le_rfl fun v ↦ by simp

/-- The energy operator norm of the identity is at most one, including on an empty index type. -/
theorem energyOpNorm_one_le (A : Matrix ι ι 𝕜) : energyOpNorm A 1 ≤ 1 :=
  energyOpNorm_le zero_le_one fun v ↦ by simp

omit [DecidableEq ι] in
/-- The energy operator norm of a product is at most the product of the energy operator norms. -/
theorem energyOpNorm_mul_le {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M N : Matrix ι ι 𝕜) :
    energyOpNorm A (M * N) ≤ energyOpNorm A M * energyOpNorm A N := by
  apply energyOpNorm_le (mul_nonneg (energyOpNorm_nonneg _ _) (energyOpNorm_nonneg _ _))
  intro v
  rw [← mulVec_mulVec, mul_assoc]
  exact (energyNorm_mulVec_le hA M _).trans
    (mul_le_mul_of_nonneg_left (energyNorm_mulVec_le hA N v) (energyOpNorm_nonneg _ _))

omit [DecidableEq ι] in
/-- The energy operator norm of a sum is at most the sum of the energy operator norms. -/
theorem energyOpNorm_add_le {A : Matrix ι ι 𝕜} (hA : A.PosDef) (M N : Matrix ι ι 𝕜) :
    energyOpNorm A (M + N) ≤ energyOpNorm A M + energyOpNorm A N := by
  apply energyOpNorm_le (add_nonneg (energyOpNorm_nonneg _ _) (energyOpNorm_nonneg _ _))
  intro v
  rw [add_mulVec, add_mul]
  exact (energyNorm_add_le hA.posSemidef _ _).trans
    (add_le_add (energyNorm_mulVec_le hA M v) (energyNorm_mulVec_le hA N v))

end Matrix
