/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# The Hadamard pairing of complex matrices

For square complex matrices `G` and `K` and a weight `w`, `Matrix.hadamardPairing G K w` is the real
part of `∑ p q, K p q * G p q` divided by `w`: the trace pairing of `K` with the transpose of `G`,
or equivalently the sum of the entries of their Hadamard product. For positive semidefinite matrices
and a nonnegative weight `0 ≤ w` it is nonnegative and monotone in the Loewner order of `K`. For
positive semidefinite matrices and any weight its square root is subadditive over a block
decomposition of the index type (`Matrix.sqrt_hadamardPairing_le_sum`), because the Hadamard product
factors as a Gram matrix. It bounds weighted sums of squared norms of coefficient combinations of a
family of vectors (`Matrix.sum_norm_sq_le_hadamardPairing`); these are the Gram estimates behind the
large-sieve tower inequality.
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

/-- The squared norm of a finite sum is the real part of the sum of all pairwise inner products. -/
theorem norm_sum_sq_eq_re_sum_inner {α F : Type*} [Fintype α] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (v : α → F) :
    ‖∑ p, v p‖ ^ 2 = (∑ p, ∑ q, ⟪v p, v q⟫_ℂ).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum]
  rfl

namespace Matrix

/-- The real part of the entrywise pairing `∑ p q, K p q * G p q`, divided by the weight `w`. -/
noncomputable def hadamardPairing {ι : Type*} [Fintype ι] (G K : Matrix ι ι ℂ) (w : ℝ) :
    ℝ :=
  (∑ p, ∑ q, K p q * G p q).re / w

theorem hadamardPairing_def {ι : Type*} [Fintype ι] (G K : Matrix ι ι ℂ) (w : ℝ) :
    hadamardPairing G K w = (∑ p, ∑ q, K p q * G p q).re / w := (rfl)

/-- The pairing of two positive semidefinite matrices with a nonnegative weight is nonnegative. -/
theorem hadamardPairing_nonneg {ι : Type*} [Fintype ι] {G K : Matrix ι ι ℂ} {w : ℝ}
    (hG : G.PosSemidef) (hK : K.PosSemidef) (hw : 0 ≤ w) : 0 ≤ hadamardPairing G K w := by
  classical
  apply div_nonneg _ hw
  simpa [hadamardPairing, dotProduct, Matrix.mulVec] using
    (hK.hadamard hG).re_dotProduct_nonneg (fun _ => 1)

/-- The pairing is monotone in the Loewner order of its second matrix. -/
theorem hadamardPairing_mono {ι : Type*} [Fintype ι] {G K J : Matrix ι ι ℂ} {w : ℝ}
    (hG : G.PosSemidef) (hKJ : (J - K).PosSemidef) (hw : 0 ≤ w) :
    hadamardPairing G K w ≤ hadamardPairing G J w := by
  have h := hadamardPairing_nonneg hG hKJ hw
  simpa only [hadamardPairing, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Complex.sub_re,
    sub_div, sub_nonneg] using h

/-- The pairing with fixed `G` and `w`, as a real-linear map in the second matrix. -/
noncomputable def hadamardPairingLinear {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ)
    (w : ℝ) : Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun K := hadamardPairing G K w
  map_add' K J := by
    simp only [hadamardPairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re,
      add_div]
  map_smul' a K := by
    simp only [hadamardPairing, Matrix.smul_apply, Complex.real_smul, mul_assoc, ← Finset.mul_sum,
      Complex.re_ofReal_mul, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

@[simp] theorem hadamardPairingLinear_apply {ι : Type*} [Fintype ι] (G K : Matrix ι ι ℂ) (w : ℝ) :
    hadamardPairingLinear G w K = hadamardPairing G K w := (rfl)

/-- If `⟪v p, v q⟫ = K p q * G p q`, the square root of the pairing restricted along `g` is the
norm of `∑ x, v (g x)` divided by `√w`. -/
theorem sqrt_hadamardPairing_submatrix_eq_norm {ι X : Type*} [Fintype X] {G K : Matrix ι ι ℂ}
    {w : ℝ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (v : ι → F) (hv : ∀ p q, ⟪v p, v q⟫_ℂ = K p q * G p q) (g : X → ι) :
    √(hadamardPairing (G.submatrix g g) (K.submatrix g g) w) = ‖∑ x, v (g x)‖ / √w := by
  have heq : hadamardPairing (G.submatrix g g) (K.submatrix g g) w = ‖∑ x, v (g x)‖ ^ 2 / w := by
    rw [norm_sum_sq_eq_re_sum_inner]
    simp only [hv, hadamardPairing, submatrix_apply]
  rw [heq, Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (norm_nonneg _)]

/-- For positive semidefinite `G` and `K`, the square root of the pairing is at most the sum of
the square roots of its diagonal blocks along a decomposition `ι ≃ Σ a, B a`. -/
theorem sqrt_hadamardPairing_le_sum {ι A : Type*} {B : A → Type*} [Fintype ι] [Fintype A]
    [∀ a, Fintype (B a)] (e : ι ≃ Σ a, B a) {G K : Matrix ι ι ℂ}
    (hG : G.PosSemidef) (hK : K.PosSemidef) (w : ℝ) :
    √(hadamardPairing G K w) ≤ ∑ a, √(hadamardPairing
      (G.submatrix (fun b => e.symm ⟨a, b⟩) (fun b => e.symm ⟨a, b⟩))
      (K.submatrix (fun b => e.symm ⟨a, b⟩) (fun b => e.symm ⟨a, b⟩)) w) := by
  classical
  obtain ⟨M, hM⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp (hK.hadamard hG)
  let v (p : ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun q => M q p)
  have hv (p q : ι) : ⟪v p, v q⟫_ℂ = K p q * G p q := by
    rw [← hadamard_apply]
    rw [hM, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, mul_comm]
  have hid := sqrt_hadamardPairing_submatrix_eq_norm (w := w) v hv (id : ι → ι)
  simp only [submatrix_id_id, id_eq] at hid
  rw [hid]
  simp_rw [sqrt_hadamardPairing_submatrix_eq_norm v hv, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← e.symm.sum_comp v, Fintype.sum_sigma]
  exact norm_sum_le _ _

/-- Coefficient sums against a family of vectors are bounded by the Gram pairing: if
`K - ∑ ρ ∈ R, c ρ (c ρ)ᴴ` is positive semidefinite and `G` agrees on the support of `K`
with the transpose of the Gram matrix of `V`, that is `G p q = ⟪V q, V p⟫`, then
`∑ ρ ∈ R, ‖∑ p, c ρ p • V p‖ ^ 2` is at most the pairing of `G` and `K`. -/
theorem sum_norm_sq_le_hadamardPairing {ι α F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] (V : ι → F) (c : α → ι → ℂ) (R : Finset α)
    (G K : Matrix ι ι ℂ) (hK : (K - ∑ ρ ∈ R,
      of (fun p q => c ρ p * conj (c ρ q))).PosSemidef)
    (hG : ∀ p q, K p q ≠ 0 → G p q = ⟪V q, V p⟫_ℂ) :
    ∑ ρ ∈ R, ‖∑ p, c ρ p • V p‖ ^ 2 ≤ hadamardPairing G K 1 := by
  let A := (gram ℂ V)ᵀ
  let B (ρ : α) : Matrix ι ι ℂ := of fun p q => c ρ p * conj (c ρ q)
  have hA : A.PosSemidef := (posSemidef_gram ℂ V).transpose
  have hs (ρ : α) : ‖∑ p, c ρ p • V p‖ ^ 2 = hadamardPairing A (B ρ) 1 := by
    rw [norm_sum_sq_eq_re_sum_inner, hadamardPairing, div_one]
    apply congrArg Complex.re
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    -- Unfold the entries of the transposed Gram matrix and of `B ρ`.
    change ⟪c ρ q • V q, c ρ p • V p⟫_ℂ = (c ρ p * conj (c ρ q)) * ⟪V q, V p⟫_ℂ
    rw [inner_smul_left, inner_smul_right]
    ring
  have heq : hadamardPairing A K 1 = hadamardPairing G K 1 := by
    simp only [hadamardPairing, div_one]
    apply congrArg Complex.re
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hk : K p q = 0
    · rw [hk, zero_mul, zero_mul]
    · rw [hG p q hk]
      rfl
  simp_rw [hs]
  -- Each summand is by definition `hadamardPairingLinear A 1 (B ρ)`.
  change (∑ ρ ∈ R, hadamardPairingLinear A 1 (B ρ)) ≤ _
  rw [← map_sum, ← heq]
  exact hadamardPairing_mono hA hK zero_le_one

end Matrix
