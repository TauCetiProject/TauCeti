/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# The Hadamard pairing of matrices over `RCLike` fields

For square matrices `G` and `K` over an `RCLike` field `𝕜` and a weight `w`,
`Matrix.hadamardPairing G K w` is the real part of `∑ p q, K p q * G p q` divided by `w`: the trace
pairing of `K` with the transpose of `G`, or equivalently the sum of the entries of their Hadamard
product. For positive semidefinite matrices and a nonnegative weight `0 ≤ w` it is nonnegative and
monotone in the Loewner order of `K`. For positive semidefinite matrices and any weight its square
root is subadditive over a block decomposition of the index type
(`Matrix.sqrt_hadamardPairing_le_sum`), because the Hadamard product factors as a Gram matrix. It
bounds weighted sums of squared norms of coefficient combinations of a family of vectors
(`Matrix.sum_norm_sq_le_hadamardPairing`); these are the Gram estimates behind the large-sieve
tower inequality.
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace Matrix

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The real part of the entrywise pairing `∑ p q, K p q * G p q`, divided by the weight `w`. -/
noncomputable def hadamardPairing {ι : Type*} [Fintype ι] (G K : Matrix ι ι 𝕜) (w : ℝ) :
    ℝ :=
  RCLike.re (∑ p, ∑ q, K p q * G p q) / w

theorem hadamardPairing_def {ι : Type*} [Fintype ι] (G K : Matrix ι ι 𝕜) (w : ℝ) :
    hadamardPairing G K w = RCLike.re (∑ p, ∑ q, K p q * G p q) / w := (rfl)

/-- The pairing of two positive semidefinite matrices with a nonnegative weight is nonnegative. -/
theorem hadamardPairing_nonneg {ι : Type*} [Fintype ι] {G K : Matrix ι ι 𝕜} {w : ℝ}
    (hG : G.PosSemidef) (hK : K.PosSemidef) (hw : 0 ≤ w) : 0 ≤ hadamardPairing G K w := by
  classical
  apply div_nonneg _ hw
  simpa [hadamardPairing, dotProduct, Matrix.mulVec] using
    (hK.hadamard hG).re_dotProduct_nonneg (fun _ => 1)

/-- The pairing is monotone in the Loewner order of its second matrix. -/
theorem hadamardPairing_mono {ι : Type*} [Fintype ι] {G K J : Matrix ι ι 𝕜} {w : ℝ}
    (hG : G.PosSemidef) (hKJ : (J - K).PosSemidef) (hw : 0 ≤ w) :
    hadamardPairing G K w ≤ hadamardPairing G J w := by
  have h := hadamardPairing_nonneg hG hKJ hw
  simpa only [hadamardPairing, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, map_sub,
    sub_div, sub_nonneg] using h

/-- The pairing with fixed `G` and `w`, as a real-linear map in the second matrix. -/
noncomputable def hadamardPairingLinear {ι : Type*} [Fintype ι] (G : Matrix ι ι 𝕜)
    (w : ℝ) : Matrix ι ι 𝕜 →ₗ[ℝ] ℝ where
  toFun K := hadamardPairing G K w
  map_add' K J := by
    simp only [hadamardPairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib, map_add,
      add_div]
  map_smul' a K := by
    simp only [hadamardPairing, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, mul_assoc,
      ← Finset.mul_sum, RCLike.re_ofReal_mul, RingHom.id_apply, smul_eq_mul, mul_div_assoc]

@[simp] theorem hadamardPairingLinear_apply {ι : Type*} [Fintype ι] (G K : Matrix ι ι 𝕜) (w : ℝ) :
    hadamardPairingLinear G w K = hadamardPairing G K w := (rfl)

/-- If `⟪v p, v q⟫ = K p q * G p q`, the square root of the pairing restricted along `g` is the
norm of `∑ x, v (g x)` divided by `√w`. -/
theorem sqrt_hadamardPairing_submatrix_eq_norm_div_sqrt {ι X : Type*} [Fintype X]
    {G K : Matrix ι ι 𝕜} {w : ℝ} {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    (v : ι → F) (hv : ∀ p q, ⟪v p, v q⟫_𝕜 = K p q * G p q) (g : X → ι) :
    √(hadamardPairing (G.submatrix g g) (K.submatrix g g) w) = ‖∑ x, v (g x)‖ / √w := by
  have heq : hadamardPairing (G.submatrix g g) (K.submatrix g g) w = ‖∑ x, v (g x)‖ ^ 2 / w := by
    rw [TauCeti.norm_sum_sq_eq_re_sum_inner (𝕜 := 𝕜)]
    simp only [hv, hadamardPairing, submatrix_apply]
  rw [heq, Real.sqrt_div (sq_nonneg _) _, Real.sqrt_sq (norm_nonneg _)]

/-- For positive semidefinite `G` and `K`, the square root of the pairing is at most the sum of
the square roots of its diagonal blocks along a decomposition `ι ≃ Σ a, B a`. -/
theorem sqrt_hadamardPairing_le_sum {ι A : Type*} {B : A → Type*} [Fintype ι] [Fintype A]
    [∀ a, Fintype (B a)] (e : ι ≃ Σ a, B a) {G K : Matrix ι ι 𝕜}
    (hG : G.PosSemidef) (hK : K.PosSemidef) (w : ℝ) :
    √(hadamardPairing G K w) ≤ ∑ a, √(hadamardPairing
      (G.submatrix (fun b => e.symm ⟨a, b⟩) (fun b => e.symm ⟨a, b⟩))
      (K.submatrix (fun b => e.symm ⟨a, b⟩) (fun b => e.symm ⟨a, b⟩)) w) := by
  classical
  obtain ⟨M, hM⟩ := posSemidef_iff_eq_conjTranspose_mul_self.mp (hK.hadamard hG)
  let v (p : ι) : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (fun q => M q p)
  have hv (p q : ι) : ⟪v p, v q⟫_𝕜 = K p q * G p q := by
    rw [← hadamard_apply]
    rw [hM, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Pi.star_apply, mul_comm]
  have hid := sqrt_hadamardPairing_submatrix_eq_norm_div_sqrt (w := w) v hv (id : ι → ι)
  simp only [submatrix_id_id, id_eq] at hid
  rw [hid]
  simp_rw [sqrt_hadamardPairing_submatrix_eq_norm_div_sqrt v hv, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [← e.symm.sum_comp v, Fintype.sum_sigma]
  exact norm_sum_le _ _

/-- Coefficient sums against a family of vectors are bounded by the Gram pairing: if
`K - ∑ ρ ∈ R, c ρ (c ρ)ᴴ` is positive semidefinite and `G` agrees on the support of `K`
with the transpose of the Gram matrix of `V`, that is `G p q = ⟪V q, V p⟫`, then
`∑ ρ ∈ R, ‖∑ p, c ρ p • V p‖ ^ 2` is at most the pairing of `G` and `K`. -/
theorem sum_norm_sq_le_hadamardPairing {ι α F : Type*} [Fintype ι] [SeminormedAddCommGroup F]
    [InnerProductSpace 𝕜 F] (V : ι → F) (c : α → ι → 𝕜) (R : Finset α)
    (G K : Matrix ι ι 𝕜) (hK : (K - ∑ ρ ∈ R,
      of (fun p q => c ρ p * conj (c ρ q))).PosSemidef)
    (hG : ∀ p q, K p q ≠ 0 → G p q = ⟪V q, V p⟫_𝕜) :
    ∑ ρ ∈ R, ‖∑ p, c ρ p • V p‖ ^ 2 ≤ hadamardPairing G K 1 := by
  let A := (gram 𝕜 V)ᵀ
  let B (ρ : α) : Matrix ι ι 𝕜 := of fun p q => c ρ p * conj (c ρ q)
  have hA : A.PosSemidef := (posSemidef_gram 𝕜 V).transpose
  have hs (ρ : α) : ‖∑ p, c ρ p • V p‖ ^ 2 = hadamardPairing A (B ρ) 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← star_dotProduct_gram_mulVec, hadamardPairing, div_one,
      dotProduct, Finset.sum_comm]
    refine congrArg RCLike.re (Finset.sum_congr rfl fun q _ => ?_)
    rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [A, B, transpose_apply, gram_apply, of_apply, Pi.star_apply, RCLike.star_def]
    ring
  have heq : hadamardPairing A K 1 = hadamardPairing G K 1 := by
    simp only [hadamardPairing, div_one]
    refine congrArg RCLike.re (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_)
    by_cases hk : K p q = 0
    · rw [hk, zero_mul, zero_mul]
    · simp only [A, hG p q hk, transpose_apply, gram_apply]
  simp_rw [hs]
  -- Each summand is by definition `hadamardPairingLinear A 1 (B ρ)`.
  change (∑ ρ ∈ R, hadamardPairingLinear A 1 (B ρ)) ≤ _
  rw [← map_sum, ← heq]
  exact hadamardPairing_mono hA hK zero_le_one

end Matrix
