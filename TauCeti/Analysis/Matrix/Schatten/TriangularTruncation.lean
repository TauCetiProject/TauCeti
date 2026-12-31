/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Schatten
import TauCeti.Analysis.Matrix.Schatten.Holder
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Schatten
import TauCeti.Data.ENNReal.Holder
import TauCeti.Data.ENNReal.InterpolatedExponent

/-!
# Triangular truncation on the Schatten classes of matrices

Label the rows and the columns of a square matrix `A` over `ℝ` or `ℂ` by elements `r i` and `c j`
of a linear order, and let `T A` keep the entries with `c j ≤ r i` and replace the others by zero.
For `1 < p < ∞` this file proves

  `‖T A‖_p ≤ (2 max(p, q) - 1) ‖A‖_p`, where `1 / p + 1 / q = 1`,

in the Schatten `p`-norm, for matrices of every order
(`TauCeti.SchattenMatrix.norm_ofMatrix_ite_le`). For `r = c = id` this is Macaev's theorem that the
lower triangular part of a matrix is bounded in `S_p`, uniformly in the order. At `p = 1` and
`p = ∞` the norm of triangular truncation grows logarithmically with the order.

## Proof

Comparing the labels of two rows gives an analogue of Cotlar's identity,

  `T A (T A)ᴴ = T' (A (T A)ᴴ) + T A Aᴴ - T' (T A Aᴴ)`,

where `T'` is the truncation with the row labels on both sides. By Hölder's inequality and
`‖B‖_{2p}² ≤ ‖B Bᴴ‖_p`, a bound `C` for all truncations on `S_p` gives the bound `1 + 2 C` on
`S_{2p}`. On `S₂`, whose norm is the Frobenius norm, truncation is a contraction, so on `S_{2ᵏ}` it
has norm at most `2ᵏ - 1`. Complex interpolation covers `2 ≤ p < ∞`, and trace duality
`1 < p ≤ 2`.

## References

* I. C. Gohberg and M. G. Krein, *Theory and Applications of Volterra Operators in Hilbert Space*,
  Translations of Mathematical Monographs 24, American Mathematical Society, 1970, Chapter III.
* M. Cotlar, *A unified theory of Hilbert transforms and ergodic theorems*, Rev. Mat. Cuyana 1
  (1955), 105–167.
-/

public section

open Matrix Set
open scoped ENNReal

namespace TauCeti.SchattenMatrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
  [Fact (1 ≤ q)]
  {α : Type*} [LinearOrder α]

/-- Keeping the entries `(i, j)` with `c j ≤ r i`, as a linear map. -/
private def truncation (r c : n → α) : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜 where
  toFun A := of fun i j ↦ if c j ≤ r i then A i j else 0
  map_add' A B := by ext i j; simp only [of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' a A := by ext i j; simp

omit [Fintype n] [DecidableEq n] in
private theorem truncation_apply (r c : n → α) (A : Matrix n n 𝕜) :
    truncation r c A = of fun i j ↦ if c j ≤ r i then A i j else 0 := rfl

omit [DecidableEq n] in
/-- Cotlar's identity for the truncation `T`: `T A (T A)ᴴ = T' (A (T A)ᴴ) + (1 - T') (T A Aᴴ)`,
where `T'` truncates by the row labels on both sides. -/
private theorem truncation_mul_conjTranspose (r c : n → α) (A : Matrix n n 𝕜) :
    truncation r c A * (truncation r c A)ᴴ = truncation r r (A * (truncation r c A)ᴴ) +
      (truncation r c A * Aᴴ - truncation r r (truncation r c A * Aᴴ)) := by
  ext i j
  simp only [truncation_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply,
    conjTranspose_apply, of_apply]
  by_cases hij : r j ≤ r i
  · simp only [ite_eq_left hij, sub_self, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : c k ≤ r j
    · simp [hk, hk.trans hij]
    · simp [hk]
  · simp only [ite_eq_right hij, sub_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : c k ≤ r i
    · simp [hk, hk.trans (not_le.1 hij).le]
    · simp [hk]

private theorem norm_truncation_two_le (r c : n → α) (A : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n 2 (truncation r c A)‖ ≤ ‖ofMatrix 𝕜 n 2 A‖ := by
  open scoped Matrix.Norms.Frobenius in
  rw [norm_ofMatrix_two, norm_ofMatrix_two, frobenius_norm_def, frobenius_norm_def]
  gcongr with i _ j _
  rw [truncation_apply, of_apply]
  split_ifs <;> simp

/-- **Cotlar's doubling step**: a bound `C` for all truncations at the exponent `p` gives the bound
`1 + 2 C` at `2 p`. -/
private theorem norm_truncation_double_le (hpq : q = 2 * p) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (r c : n → α) (A : Matrix n n 𝕜),
      ‖ofMatrix 𝕜 n p (truncation r c A)‖ ≤ C * ‖ofMatrix 𝕜 n p A‖)
    (r c : n → α) (A : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n q (truncation r c A)‖ ≤ (1 + 2 * C) * ‖ofMatrix 𝕜 n q A‖ := by
  have : q.HolderTriple q p := ⟨by
    rw [hpq, ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  set B := truncation r c A
  have h₁ : ‖ofMatrix 𝕜 n p (A * Bᴴ)‖ ≤ ‖ofMatrix 𝕜 n q A‖ * ‖ofMatrix 𝕜 n q B‖ := by
    simpa using norm_ofMatrix_mul_le q q p A Bᴴ
  have h₂ : ‖ofMatrix 𝕜 n p (B * Aᴴ)‖ ≤ ‖ofMatrix 𝕜 n q A‖ * ‖ofMatrix 𝕜 n q B‖ := by
    simpa [mul_comm] using norm_ofMatrix_mul_le q q p B Aᴴ
  have key : ‖ofMatrix 𝕜 n q B‖ ^ 2 ≤
      (1 + 2 * C) * (‖ofMatrix 𝕜 n q A‖ * ‖ofMatrix 𝕜 n q B‖) := by
    calc ‖ofMatrix 𝕜 n q B‖ ^ 2 ≤ ‖ofMatrix 𝕜 n p (B * Bᴴ)‖ :=
          sq_norm_ofMatrix_le_norm_ofMatrix_mul_conjTranspose hpq.ge B
      _ ≤ ‖ofMatrix 𝕜 n p (truncation r r (A * Bᴴ))‖ + (‖ofMatrix 𝕜 n p (B * Aᴴ)‖ +
          ‖ofMatrix 𝕜 n p (truncation r r (B * Aᴴ))‖) := by
        rw [truncation_mul_conjTranspose, map_add, map_sub]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ C * (‖ofMatrix 𝕜 n q A‖ * ‖ofMatrix 𝕜 n q B‖) +
          (‖ofMatrix 𝕜 n q A‖ * ‖ofMatrix 𝕜 n q B‖ +
            C * (‖ofMatrix 𝕜 n q A‖ * ‖ofMatrix 𝕜 n q B‖)) := by
        gcongr
        · exact (h r r _).trans (by gcongr)
        · exact (h r r _).trans (by gcongr)
      _ = _ := by ring
  rcases (norm_nonneg (ofMatrix 𝕜 n q B)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    linarith [key, sq (‖ofMatrix 𝕜 n q B‖)]

private theorem norm_truncation_two_pow_le (k : ℕ) (hp : p = 2 ^ (k + 1)) (r c : n → α)
    (A : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n p (truncation r c A)‖ ≤ (2 ^ (k + 1) - 1) * ‖ofMatrix 𝕜 n p A‖ := by
  induction k generalizing p r c A with
  | zero =>
    obtain rfl : p = 2 := by simpa using hp
    exact (norm_truncation_two_le r c A).trans_eq (by norm_num)
  | succ k ih =>
    have : Fact (1 ≤ (2 : ℝ≥0∞) ^ (k + 1)) := ⟨one_le_pow₀ one_le_two⟩
    have h1 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ one_le_two
    refine (norm_truncation_double_le (p := 2 ^ (k + 1)) (by rw [hp, pow_succ' _ (k + 1)])
      (sub_nonneg.2 h1) (fun r c A ↦ ih rfl r c A) r c A).trans_eq ?_
    ring

private theorem norm_truncation_le_of_two_le (hp : 2 ≤ p) (hp' : p ≠ ∞) (r c : n → α)
    (A : Matrix n n ℂ) :
    ‖ofMatrix ℂ n p (truncation r c A)‖ ≤ (2 * p.toReal - 1) * ‖ofMatrix ℂ n p A‖ := by
  have h2 : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near (one_le_two.trans h2) one_lt_two
  have : Fact (1 ≤ (2 : ℝ≥0∞) ^ (k + 1)) := ⟨one_le_pow₀ one_le_two⟩
  set P : ℝ := 2 ^ (k + 1) with hP
  have hP2 : 2 * p.toReal ≥ P := by rw [hP, pow_succ']; linarith
  have h0 : (0 : ℝ) < 1 / 2 - 1 / P := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt two_pos (h2.trans_lt hk')
  have hθ₀ : 0 ≤ (1 / 2 - 1 / p.toReal) := sub_nonneg.2 (one_div_le_one_div_of_le two_pos h2)
  have hθ₁ : (1 / 2 - 1 / p.toReal) ≤ 1 / 2 - 1 / P :=
    sub_le_sub_left (one_div_le_one_div_of_le (by linarith) hk'.le) _
  set θ : ℝ := (1 / 2 - 1 / p.toReal) / (1 / 2 - 1 / P)
  have hθ : θ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hθ₀ h0.le, (div_le_one h0).2 hθ₁⟩
  have hexp : p⁻¹ = ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
      ENNReal.ofReal θ * ((2 : ℝ≥0∞) ^ (k + 1))⁻¹ := by
    refine inv_eq_of_inv_toReal_eq (zero_lt_two.trans_le hp).ne' two_ne_zero (by simp) hθ ?_
    have h : θ * (1 / 2 - 1 / P) = 1 / 2 - 1 / p.toReal := div_mul_cancel₀ _ h0.ne'
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← hP]
    simp only [one_div] at h
    linarith
  refine (norm_ofMatrix_apply_le hθ hexp hexp (truncation r c) (M₀ := 1) (M₁ := P - 1)
    (fun x ↦ by simpa using norm_truncation_two_le r c x)
    (fun x ↦ norm_truncation_two_pow_le k rfl r c x) A).trans ?_
  have hP1 : 1 ≤ P - 1 := by linarith
  gcongr
  rw [Real.one_rpow, one_mul]
  calc (P - 1) ^ θ ≤ (P - 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 hθ.2
    _ ≤ _ := by rw [Real.rpow_one]; linarith

omit [Fact (1 ≤ q)] in
/-- **Triangular truncation is bounded on the Schatten classes** (Macaev; Gohberg and Krein). Let
`1 < p < ∞` with conjugate exponent `q`, and label the rows and the columns of a matrix `A` by
elements `r i` and `c j` of a linear order. Keeping the entries with `c j ≤ r i` and replacing the
others by zero multiplies the Schatten `p`-norm by at most `2 max(p, q) - 1`, whatever the order of
the matrix. With `r = c = id` this is the lower triangular part, including the diagonal. -/
theorem norm_ofMatrix_ite_le [p.HolderConjugate q] (hp : 1 < p) (hp' : p ≠ ∞) (r c : n → α)
    (A : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n p (of fun i j ↦ if c j ≤ r i then A i j else 0)‖ ≤
      (2 * max p.toReal q.toReal - 1) * ‖ofMatrix 𝕜 n p A‖ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  have hA : (truncation r c A).toComplex = truncation r c A.toComplex := by
    ext i j
    simp only [truncation_apply, toComplex_def, map_apply, of_apply]
    split_ifs <;> simp
  rw [← truncation_apply, ← norm_ofMatrix_toComplex, hA, ← norm_ofMatrix_toComplex A]
  rcases le_total 2 p with h | h
  · exact (norm_truncation_le_of_two_le h hp' r c _).trans (by gcongr; exact le_max_left _ _)
  · have hq : 2 ≤ q := by
      rw [← ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
      exact ENNReal.two_le_conjExponent h
    have hq' : q ≠ ∞ := by
      rw [← ENNReal.HolderConjugate.conjExponent_eq (p := p) (q := q)]
      exact ENNReal.conjExponent_ne_top hp
    have hq2 : 2 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq' hq
    have hC : 0 ≤ 2 * q.toReal - 1 := by linarith
    refine le_trans (norm_ofMatrix_le_of_forall_norm_trace_mul_le (q := q)
      (C := (2 * q.toReal - 1) * ‖ofMatrix ℂ n p A.toComplex‖) (by positivity) fun y ↦ ?_)
      (by gcongr; exact le_max_right _ _)
    have htr : (truncation r c A.toComplex * y).trace =
        (A.toComplex * truncation (OrderDual.toDual ∘ c) (OrderDual.toDual ∘ r) y).trace := by
      simp only [trace, diag_apply, Matrix.mul_apply, truncation_apply, of_apply,
        Function.comp_apply, OrderDual.toDual_le_toDual, ite_mul, mul_ite, zero_mul, mul_zero]
    rw [htr]
    calc _ ≤ ‖ofMatrix ℂ n p A.toComplex‖ * ‖ofMatrix ℂ n q
          (truncation (OrderDual.toDual ∘ c) (OrderDual.toDual ∘ r) y)‖ := norm_trace_mul_le p q _ _
      _ ≤ ‖ofMatrix ℂ n p A.toComplex‖ * ((2 * q.toReal - 1) * ‖ofMatrix ℂ n q y‖) := by
        gcongr
        exact norm_truncation_le_of_two_le hq hq' _ _ y
      _ = _ := by ring

end TauCeti.SchattenMatrix
