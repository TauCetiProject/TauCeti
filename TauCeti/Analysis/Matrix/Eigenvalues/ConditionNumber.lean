/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.InnerProductSpace.Euclidean.Space
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Lp.PiLp.Holder
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Condition number of a simple eigenvalue

For a simple eigenvalue with nonzero right eigenvector `x` and left eigenvector `yᴴ`,
`TauCeti.eigenvalueVariation x y` is the linear functional `E ↦ yᴴ E x / yᴴ x` in the
derivative formula of `Matrix.exists_eigenvalue_branch_hasDerivAt` in
`TauCeti.Analysis.Matrix.Eigenvalues.Perturbation`. Its largest modulus on the closed
Euclidean operator norm unit ball is `‖x‖₂ ‖y‖₂ / |yᴴ x|`
(`TauCeti.isGreatest_norm_eigenvalueVariation`). The normalized outer product
`y xᴴ / (‖x‖₂ ‖y‖₂)` attains this value.

Rescaling the eigenvectors `x` and `y` by nonzero scalars changes neither the functional nor the
condition number. By the Cauchy–Schwarz inequality the condition number is at least one when the
pairing is nonzero (`TauCeti.one_le_eigenvalueConditionNumber_iff`), and `y = x` gives one
(`TauCeti.eigenvalueConditionNumber_self`).

## References

* Y. Saad, *Numerical Methods for Large Eigenvalue Problems*, 2nd ed., SIAM (2011),
  §3.3.1, Definition 3.1, p. 71.
* `Matrix.norm_star_dotProduct_mulVec_le_l2_opNorm` gives the upper bound and
  `Matrix.l2_opNorm_vecMulVec` gives the norm of the maximizing perturbation.
-/

public section

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n]

namespace TauCeti

section Variation

variable {K : Type*} [Semifield K]

section

variable [Star K]

/-- The first variation as a linear functional of the perturbation, with right vector `x`
and left row `yᴴ`. It vanishes when the pairing is zero. -/
noncomputable def eigenvalueVariation (x y : n → K) : Matrix n n K →ₗ[K] K :=
  (star y ⬝ᵥ x)⁻¹ • (dotProductBilin K K (star y)).comp ((mulVecBilin K K).flip x)

/-- Evaluate the first variation in direction `E`. -/
@[simp low] theorem eigenvalueVariation_apply (x y : n → K) (E : Matrix n n K) :
    eigenvalueVariation x y E = (star y ⬝ᵥ (E *ᵥ x)) / (star y ⬝ᵥ x) := by
  simp only [eigenvalueVariation, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.flip_apply, mulVecBilin_apply, dotProductBilin_apply_apply, smul_eq_mul,
    inv_mul_eq_div]

/-- The first variation vanishes exactly when the pairing is zero. -/
@[simp] theorem eigenvalueVariation_eq_zero_iff {x y : n → K} :
    eigenvalueVariation x y = 0 ↔ star y ⬝ᵥ x = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · -- At the identity the variation is one when the pairing is nonzero.
    by_contra hne
    simpa [hne] using congr($h 1)
  · ext E
    simp [h]

/-- A zero right vector gives the zero functional. -/
@[to_fun (attr := simp) eigenvalueVariation_fun_zero_left, simp]
theorem eigenvalueVariation_zero_left (y : n → K) :
    eigenvalueVariation 0 y = 0 :=
  eigenvalueVariation_eq_zero_iff.mpr (dotProduct_zero _)

/-- Rescaling the right vector by a nonzero scalar does not change the first variation. -/
@[simp] theorem eigenvalueVariation_smul_left {c : K} (hc : c ≠ 0) (x y : n → K) :
    eigenvalueVariation (c • x) y = eigenvalueVariation x y := by
  refine LinearMap.ext fun E ↦ ?_
  simp only [eigenvalueVariation_apply, mulVec_smul, dotProduct_smul, smul_eq_mul,
    mul_div_mul_left _ _ hc]

end

/-- For a multiplicative star, rescaling the left vector by a nonzero scalar does not change the
first variation. -/
@[simp] theorem eigenvalueVariation_smul_right [StarMul K] {c : K} (hc : c ≠ 0) (x y : n → K) :
    eigenvalueVariation x (c • y) = eigenvalueVariation x y := by
  have hc' : star c ≠ 0 := hc.isUnit.star.ne_zero
  refine LinearMap.ext fun E ↦ ?_
  simp only [eigenvalueVariation_apply, star_smul, smul_dotProduct, smul_eq_mul,
    mul_div_mul_left _ _ hc']

variable [StarAddMonoid K]

/-- For an additive star, a zero left vector gives the zero functional. -/
@[to_fun (attr := simp) eigenvalueVariation_fun_zero_right, simp]
theorem eigenvalueVariation_zero_right (x : n → K) :
    eigenvalueVariation x 0 = 0 :=
  eigenvalueVariation_eq_zero_iff.mpr (by simp)

end Variation

section ConditionNumber

variable {𝕜 : Type*} [NonUnitalSeminormedRing 𝕜] [Star 𝕜]

/-- Absolute condition number of a simple eigenvalue from its right eigenvector `x` and
left eigenvector `yᴴ`. For arbitrary vectors with zero pairing this returns zero. -/
noncomputable def eigenvalueConditionNumber (x y : n → 𝕜) : ℝ :=
  ‖toLp 2 x‖ * ‖toLp 2 y‖ / ‖star y ⬝ᵥ x‖

/-- The condition number is the reciprocal of the normalized absolute pairing. -/
theorem eigenvalueConditionNumber_def (x y : n → 𝕜) :
    eigenvalueConditionNumber x y = ‖toLp 2 x‖ * ‖toLp 2 y‖ / ‖star y ⬝ᵥ x‖ :=
  (rfl)

/-- The eigenvalue condition number is nonnegative for every pair of vectors. -/
theorem eigenvalueConditionNumber_nonneg (x y : n → 𝕜) :
    0 ≤ eigenvalueConditionNumber x y := by
  rw [eigenvalueConditionNumber_def]
  positivity

/-- A zero right vector gives condition number zero by convention. -/
@[to_fun (attr := simp) eigenvalueConditionNumber_fun_zero_left, simp]
theorem eigenvalueConditionNumber_zero_left (y : n → 𝕜) :
    eigenvalueConditionNumber 0 y = 0 := by simp [eigenvalueConditionNumber_def]

/-- A zero left vector gives condition number zero by convention. -/
@[to_fun (attr := simp) eigenvalueConditionNumber_fun_zero_right, simp]
theorem eigenvalueConditionNumber_zero_right (x : n → 𝕜) :
    eigenvalueConditionNumber x 0 = 0 := by simp [eigenvalueConditionNumber_def]

end ConditionNumber

/-- For an isometric ring star, exchanging the two eigenvectors, as for the conjugate transpose of
the matrix, keeps the condition number. -/
theorem eigenvalueConditionNumber_comm {𝕜 : Type*} [NonUnitalSeminormedRing 𝕜] [StarRing 𝕜]
    [NormedStarGroup 𝕜] (x y : n → 𝕜) :
    eigenvalueConditionNumber x y = eigenvalueConditionNumber y x := by
  rw [eigenvalueConditionNumber_def, eigenvalueConditionNumber_def, star_dotProduct, norm_star,
    mul_comm ‖toLp 2 x‖]

section NormedCommRing

variable {𝕜 : Type*} [NonUnitalNormedCommRing 𝕜] [NormMulClass 𝕜]

/-- Over a normed commutative ring with multiplicative norm, not necessarily unital, rescaling the
right vector by a nonzero scalar does not change the condition number. -/
@[simp] theorem eigenvalueConditionNumber_smul_left [Star 𝕜] {c : 𝕜} (hc : c ≠ 0)
    (x y : n → 𝕜) :
    eigenvalueConditionNumber (c • x) y = eigenvalueConditionNumber x y := by
  have hx : ‖toLp 2 (c • x)‖ = ‖toLp 2 x‖ * ‖c‖ := by
    simpa only [smul_eq_mul, mul_comm, Pi.smul_def] using
      PiLp.norm_toLp_smul_const (p := 2) two_ne_zero x c
  have hxy : star y ⬝ᵥ (c • x) = (star y ⬝ᵥ x) * c := by
    rw [dotProduct_comm, smul_dotProduct, smul_eq_mul, mul_comm c, dotProduct_comm x]
  rw [eigenvalueConditionNumber_def, eigenvalueConditionNumber_def, hx, hxy, norm_mul,
    mul_right_comm, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hc)]

/-- Over a normed commutative ring with multiplicative norm and isometric ring star, not necessarily
unital, rescaling the left vector by a nonzero scalar does not change the condition number. -/
@[simp] theorem eigenvalueConditionNumber_smul_right [StarRing 𝕜] [NormedStarGroup 𝕜] {c : 𝕜}
    (hc : c ≠ 0) (x y : n → 𝕜) :
    eigenvalueConditionNumber x (c • y) = eigenvalueConditionNumber x y := by
  rw [eigenvalueConditionNumber_comm, eigenvalueConditionNumber_smul_left hc,
    eigenvalueConditionNumber_comm]

end NormedCommRing

/-- For a normed ring, not necessarily unital, with additive star, the condition number is zero
exactly when the pairing is zero. -/
@[simp] theorem eigenvalueConditionNumber_eq_zero_iff {𝕜 : Type*} [NonUnitalNormedRing 𝕜]
    [StarAddMonoid 𝕜] (x y : n → 𝕜) :
    eigenvalueConditionNumber x y = 0 ↔ star y ⬝ᵥ x = 0 := by
  simp only [eigenvalueConditionNumber_def, div_eq_zero_iff, mul_eq_zero, norm_eq_zero,
    toLp_eq_zero]
  aesop

/-- For a normed ring, not necessarily unital, with isometric additive star, the condition number
is at least one exactly when the pairing is nonzero. Over `ℝ` or `ℂ` a common right and left
eigenvector attains this lower bound (`TauCeti.eigenvalueConditionNumber_self`). -/
@[simp] theorem one_le_eigenvalueConditionNumber_iff {𝕜 : Type*} [NonUnitalNormedRing 𝕜]
    [StarAddMonoid 𝕜] [NormedStarGroup 𝕜] {x y : n → 𝕜} :
    1 ≤ eigenvalueConditionNumber x y ↔ star y ⬝ᵥ x ≠ 0 := by
  refine ⟨fun h h0 ↦ ?_, fun h ↦ ?_⟩
  · rw [(eigenvalueConditionNumber_eq_zero_iff x y).mpr h0] at h
    exact zero_lt_one.not_ge h
  · rw [eigenvalueConditionNumber_def, one_le_div (norm_pos_iff.mpr h), mul_comm,
      ← PiLp.norm_toLp_star y]
    simpa only [dotProduct, ofLp_toLp] using
      PiLp.norm_sum_mul_le (toLp 2 (star y)) (toLp 2 x)

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A common nonzero right and left eigenvector gives condition number one. -/
@[simp] theorem eigenvalueConditionNumber_self {x : n → 𝕜} (hx : x ≠ 0) :
    eigenvalueConditionNumber x x = 1 := by
  rw [eigenvalueConditionNumber_def, ← sq, EuclideanSpace.norm_star_dotProduct_self]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (by simpa using hx)))

/-- The first variation quotient is bounded by the spectral norm of the perturbation times
the eigenvalue condition number. -/
theorem _root_.Matrix.norm_eigenvalueVariation_le [DecidableEq n] (E : Matrix n n 𝕜) (x y : n → 𝕜) :
    ‖eigenvalueVariation x y E‖ ≤ ‖E‖ * eigenvalueConditionNumber x y := by
  rw [eigenvalueVariation_apply, eigenvalueConditionNumber_def, norm_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  exact (E.norm_star_dotProduct_mulVec_le_l2_opNorm y x).trans_eq (by ring)

/-- The normalized outer product `y xᴴ` realizes the condition number, including the zero
convention for orthogonal vectors. -/
theorem norm_eigenvalueVariation_smul_vecMulVec (x y : n → 𝕜) :
    ‖eigenvalueVariation x y ((‖toLp 2 x‖ * ‖toLp 2 y‖)⁻¹ • vecMulVec y (star x))‖ =
      eigenvalueConditionNumber x y := by
  rw [eigenvalueVariation_apply, eigenvalueConditionNumber_def, norm_div]
  refine congrArg (· / ‖star y ⬝ᵥ x‖) ?_
  rw [smul_mulVec, dotProduct_smul, norm_smul_of_nonneg (by positivity)]
  rw [dotProduct_mulVec, vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, norm_mul]
  simp only [EuclideanSpace.norm_star_dotProduct_self]
  refine Eq.trans ?_ (inv_mul_mul_self _)
  ring

/-- The largest absolute first variation over the closed spectral unit ball is the
condition number of the eigenvalue. The formula holds for all pairs of vectors. -/
theorem isGreatest_norm_eigenvalueVariation [DecidableEq n] (x y : n → 𝕜) :
    IsGreatest ((fun E ↦ ‖eigenvalueVariation x y E‖) '' {E | ‖E‖ ≤ 1})
      (eigenvalueConditionNumber x y) := by
  have hle : ‖(‖toLp 2 x‖ * ‖toLp 2 y‖)⁻¹ • vecMulVec y (star x)‖ ≤ 1 := by
    let := Matrix.l2OpNormedSpaceReal (𝕜 := 𝕜) (m := n) (n := n)
    simpa only [l2_opNorm_vecMulVec, PiLp.norm_toLp_star, mul_comm ‖toLp 2 y‖] using
      norm_inv_norm_smul_le_one (vecMulVec y (star x))
  refine ⟨⟨_, hle, norm_eigenvalueVariation_smul_vecMulVec x y⟩, ?_⟩
  rintro _ ⟨E, hE, rfl⟩
  exact (E.norm_eigenvalueVariation_le x y).trans
    (mul_le_of_le_one_left (eigenvalueConditionNumber_nonneg x y) hE)

end TauCeti
