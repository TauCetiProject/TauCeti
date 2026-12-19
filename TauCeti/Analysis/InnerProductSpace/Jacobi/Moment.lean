/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Jacobi.Recurrence
public import TauCeti.Analysis.OrthogonalPolynomials.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.MeasureTheory.Function.PolynomialMemLp

/-!
# The moment sequence of a Jacobi matrix and the solutions of its moment problem

For real sequences `a b : ℕ → ℝ`, let `τ` be the Jacobi expression
`(τ u)ₙ = aₙ uₙ₊₁ + bₙ uₙ + aₙ₋₁ uₙ₋₁` and `e₀ = (1, 0, 0, …)`. The *moment sequence* of the
Jacobi matrix is `sₙ = (τⁿ e₀)₀` (`TauCeti.JacobiMatrix.jacobiMoment`), with `s₀ = 1`,
`s₁ = b₀`, `s₂ = b₀² + a₀²`, and its *moment problem* asks for the probability measures `μ` on
`ℝ` with `∫ xⁿ dμ = sₙ` for every `n` (`TauCeti.JacobiMatrix.jacobiMeasures`).

## Main results

* `TauCeti.JacobiMatrix.mem_jacobiMeasures_iff`: when no `aₙ` vanishes, a measure `μ` on `ℝ`
  solves the moment problem exactly when the polynomials of the first kind are orthonormal in
  `L²(μ)`, `∫ pₘ pₙ dμ = δₘₙ`; no integrability is assumed, since orthonormality forces finite
  moments;
* `TauCeti.JacobiMatrix.sq_prod_le_jacobiMoment_two_mul`: the moment bound
  `s₂ₙ ≥ (a₀ ⋯ aₙ₋₁)²`, for all real sequences `a` and `b`;
* `TauCeti.JacobiMatrix.X_mul_firstKind_zero`, `TauCeti.JacobiMatrix.X_mul_firstKind_succ`: the
  symmetric form `x pₙ = aₙ pₙ₊₁ + bₙ pₙ + aₙ₋₁ pₙ₋₁` of the recurrence of the first kind.

## Proof

The vectors `vᵢ = τⁱ e₀` are real, vanish beyond the index `i`, and have `(vₙ)ₙ = a₀ ⋯ aₙ₋₁`;
the Green sum makes `τ` symmetric on them, so `s_{i+j} = ∑ₖ (vᵢ)ₖ (vⱼ)ₖ`, and `s₂ₙ = ‖vₙ‖²` gives
the moment bound. For a measure, both orthonormality and the moment condition are equivalent to
`∫ xⁱ pₙ dμ = (vᵢ)ₙ` for all `i` and `n`, by induction with the recurrence: on `i` from
orthonormality, on `n` from the moments. Then `pₘ` has degree `m` and leading coefficient
`(a₀ ⋯ aₘ₋₁)⁻¹`, so `∫ pₘ pₙ dμ = δₘₙ` for `m ≤ n`.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  §5.3, p. 103, Theorem 5.14, p. 104, Proposition 5.6, p. 98, and (6.11), p. 132.
-/

public section

noncomputable section

open Finset Polynomial MeasureTheory TauCeti.OrthogonalPolynomials

namespace TauCeti.JacobiMatrix

/-- The moment sequence of the Jacobi matrix, `sₙ = (τⁿ e₀)₀`, with `s₀ = 1` (Schmüdgen 2017,
§5.3, p. 103). -/
def jacobiMoment (a b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((jacobiExpr a b)^[n] (Pi.single 0 1) 0).re

/-- The defining formula of `TauCeti.JacobiMatrix.jacobiMoment`. -/
theorem jacobiMoment_def (a b : ℕ → ℝ) (n : ℕ) :
    jacobiMoment a b n = ((jacobiExpr a b)^[n] (Pi.single 0 1) 0).re := (rfl)

/-- The solutions of the moment problem of the Jacobi matrix: the probability measures on `ℝ`
with finite moments `∫ xⁿ dμ = sₙ`. -/
def jacobiMeasures (a b : ℕ → ℝ) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧
    ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x, x ^ n ∂μ = jacobiMoment a b n}

/-- Membership in `TauCeti.JacobiMatrix.jacobiMeasures`. -/
theorem mem_jacobiMeasures {a b : ℕ → ℝ} {μ : Measure ℝ} :
    μ ∈ jacobiMeasures a b ↔ IsProbabilityMeasure μ ∧
      ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ ∧ ∫ x, x ^ n ∂μ = jacobiMoment a b n := Iff.rfl

section Vectors

variable (a b : ℕ → ℝ)

/-- The symmetric form of the recurrence at `0`: `x p₀ = a₀ p₁ + b₀ p₀` when `a₀ ≠ 0`. -/
theorem X_mul_firstKind_zero (h : a 0 ≠ 0) :
    X * firstKind a b 0 = C (a 0) * firstKind a b 1 + C (b 0) * firstKind a b 0 := by
  rw [firstKind_one, firstKind_zero, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1]
  ring

/-- The symmetric form of the recurrence, `x pₙ₊₁ = aₙ₊₁ pₙ₊₂ + bₙ₊₁ pₙ₊₁ + aₙ pₙ` when
`aₙ₊₁ ≠ 0` (Schmüdgen 2017, Proposition 5.6). -/
theorem X_mul_firstKind_succ {n : ℕ} (h : a (n + 1) ≠ 0) :
    X * firstKind a b (n + 1) = C (a (n + 1)) * firstKind a b (n + 2) +
      C (b (n + 1)) * firstKind a b (n + 1) + C (a n) * firstKind a b n := by
  rw [firstKind_add_two, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1]
  ring

/-! ### The vectors `τⁱ e₀` -/

/-- The vector `τⁱ e₀`. -/
private def momentVec (i : ℕ) : ℕ → ℂ := (jacobiExpr a b)^[i] (Pi.single 0 1)

private lemma momentVec_zero : momentVec a b 0 = Pi.single 0 1 := (rfl)

private lemma momentVec_succ (i : ℕ) :
    momentVec a b (i + 1) = jacobiExpr a b (momentVec a b i) :=
  Function.iterate_succ_apply' _ _ _

private lemma jacobiMoment_eq_re_momentVec (n : ℕ) :
    jacobiMoment a b n = (momentVec a b n 0).re := (rfl)

private lemma im_momentVec (i n : ℕ) : (momentVec a b i n).im = 0 := by
  induction i generalizing n with
  | zero => rcases n with _ | n <;> simp [momentVec_zero]
  | succ i ih => rcases n with _ | n <;> simp [momentVec_succ, ih]

private lemma re_momentVec_succ_zero (i : ℕ) :
    (momentVec a b (i + 1) 0).re =
      a 0 * (momentVec a b i 1).re + b 0 * (momentVec a b i 0).re := by
  simp [momentVec_succ]

private lemma re_momentVec_succ_succ (i n : ℕ) :
    (momentVec a b (i + 1) (n + 1)).re = a (n + 1) * (momentVec a b i (n + 2)).re +
      b (n + 1) * (momentVec a b i (n + 1)).re + a n * (momentVec a b i n).re := by
  simp [momentVec_succ]

private lemma momentVec_eq_zero {i n : ℕ} (h : i < n) : momentVec a b i n = 0 := by
  induction i generalizing n with
  | zero => simp [momentVec_zero, h.ne']
  | succ i ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [momentVec_succ, jacobiExpr_apply, jacobiSeq_succ, ih (by omega), ih (by omega),
      ih (by omega)]
    simp

private lemma momentVec_self (n : ℕ) : momentVec a b n n = ∏ k ∈ range n, (a k : ℂ) := by
  induction n with
  | zero => simp [momentVec_zero]
  | succ n ih =>
    rw [momentVec_succ, jacobiExpr_apply, jacobiSeq_succ, momentVec_eq_zero a b (by omega),
      momentVec_eq_zero a b (by omega), ih, prod_range_succ]
    ring

/-- `s_{i+j} = ∑ₖ (τⁱ e₀)ₖ (τʲ e₀)ₖ`, by the symmetry of `τ` (the Green sum). -/
private lemma momentVec_add (i j : ℕ) :
    momentVec a b (i + j) 0 = ∑ k ∈ range (i + 1), momentVec a b i k * momentVec a b j k := by
  induction i generalizing j with
  | zero => simp [momentVec_zero]
  | succ i ih =>
    have hW := sum_jacobiExpr_mul_sub a b (momentVec a b i) (momentVec a b j) (i + 1)
    rw [wronskian_def, momentVec_eq_zero a b (by omega : i < i + 1 + 1),
      momentVec_eq_zero a b (by omega : i < i + 1), zero_mul, zero_mul, sub_zero, mul_zero,
      sum_sub_distrib, sub_eq_zero,
      sum_range_succ (fun k ↦ momentVec a b i k * jacobiExpr a b (momentVec a b j) k) (i + 1),
      momentVec_eq_zero a b (by omega : i < i + 1), zero_mul, add_zero] at hW
    rw [show i + 1 + j = i + (j + 1) by omega, ih, momentVec_succ a b j, momentVec_succ a b i,
      hW]

/-- **The moment bound** `s₂ₙ ≥ (a₀ ⋯ aₙ₋₁)²`, for all real sequences `a` and `b` (Schmüdgen 2017,
(6.11)): `s₂ₙ = ‖τⁿ e₀‖²`, and the `n`-th entry of `τⁿ e₀` is `a₀ ⋯ aₙ₋₁`. -/
theorem sq_prod_le_jacobiMoment_two_mul (n : ℕ) :
    (∏ k ∈ range n, a k) ^ 2 ≤ jacobiMoment a b (2 * n) := by
  have hsq (k : ℕ) : (momentVec a b n k * momentVec a b n k).re = (momentVec a b n k).re ^ 2 := by
    simp [Complex.mul_re, im_momentVec, sq]
  rw [jacobiMoment_eq_re_momentVec, two_mul, momentVec_add, Complex.re_sum]
  simp only [hsq]
  calc (∏ k ∈ range n, a k) ^ 2 = (momentVec a b n n).re ^ 2 := by
        rw [momentVec_self, ← Complex.ofReal_prod, Complex.ofReal_re]
    _ ≤ ∑ k ∈ range (n + 1), (momentVec a b n k).re ^ 2 :=
        single_le_sum (f := fun k ↦ (momentVec a b n k).re ^ 2) (fun k _ ↦ sq_nonneg _)
          (self_mem_range_succ n)

end Vectors

/-! ### Orthonormality -/

section Orthonormal

variable {a b : ℕ → ℝ} {μ : Measure ℝ}

/-- `pₙ` has degree at most `n`. -/
private lemma natDegree_firstKind_le (n : ℕ) : (firstKind a b n).natDegree ≤ n := by
  rw [firstKind_eq_C_mul_monicThreeTerm]
  exact (natDegree_C_mul_le _ _).trans (natDegree_monicThreeTerm _ _ n).le

/-- The coefficient of `xⁿ` in `pₙ` is `(a₀ ⋯ aₙ₋₁)⁻¹`. -/
private lemma coeff_firstKind_self (n : ℕ) :
    (firstKind a b n).coeff n = (∏ k ∈ range n, a k)⁻¹ := by
  have h := (monic_monicThreeTerm b (fun k ↦ a (k - 1) ^ 2) n).coeff_natDegree
  rw [natDegree_monicThreeTerm] at h
  rw [firstKind_eq_C_mul_monicThreeTerm, coeff_C_mul, h, mul_one]

/-- From orthonormality, `∫ xⁱ pₙ dμ = (τⁱ e₀)ₙ`, by induction on `i`. -/
private lemma pairing_X_pow_firstKind_of_orthonormal (ha : ∀ n, a n ≠ 0)
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (horth : ∀ m n, pairing μ (firstKind a b m) (firstKind a b n) = if m = n then 1 else 0)
    (i n : ℕ) : pairing μ (X ^ i) (firstKind a b n) = (momentVec a b i n).re := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero, ← firstKind_zero a b, horth, momentVec_zero]
    rcases n with _ | n <;> simp
  | succ i ih =>
    rw [pow_succ', pairing_X_mul]
    rcases n with _ | n
    · rw [X_mul_firstKind_zero a b (ha 0), pairing_add_right hint, pairing_C_mul_right,
        pairing_C_mul_right, ih, ih, re_momentVec_succ_zero]
    · rw [X_mul_firstKind_succ a b (ha _), pairing_add_right hint, pairing_add_right hint,
        pairing_C_mul_right, pairing_C_mul_right, pairing_C_mul_right, ih, ih, ih,
        re_momentVec_succ_succ]

/-- From the moments, `∫ xⁱ pₙ dμ = (τⁱ e₀)ₙ`, by induction on `n`. -/
private lemma pairing_X_pow_firstKind_of_moment (ha : ∀ n, a n ≠ 0)
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (hmom : ∀ i, pairing μ (X ^ i) (firstKind a b 0) = (momentVec a b i 0).re) (n : ℕ) :
    ∀ i, pairing μ (X ^ i) (firstKind a b n) = (momentVec a b i n).re := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i
  match n, ih with
  | 0, _ => exact hmom i
  | 1, _ =>
    have h := congrArg (pairing μ (X ^ i)) (X_mul_firstKind_zero a b (ha 0))
    rw [pairing_add_right hint, pairing_C_mul_right, pairing_C_mul_right, ← pairing_X_mul,
      ← pow_succ', hmom, hmom, re_momentVec_succ_zero] at h
    exact mul_left_cancel₀ (ha 0) (by linarith)
  | n + 2, ih =>
    have h := congrArg (pairing μ (X ^ i)) (X_mul_firstKind_succ a b (ha (n + 1)))
    rw [pairing_add_right hint, pairing_add_right hint, pairing_C_mul_right, pairing_C_mul_right,
      pairing_C_mul_right, ← pairing_X_mul, ← pow_succ', ih (n + 1) (by omega),
      ih (n + 1) (by omega), ih n (by omega), re_momentVec_succ_succ] at h
    exact mul_left_cancel₀ (ha (n + 1)) (by linarith)

/-- If `∫ xⁱ pₙ dμ = (τⁱ e₀)ₙ` for all `i` and `n`, then `∫ pₘ pₙ dμ = δₘₙ` for `m ≤ n`. -/
private lemma pairing_firstKind_of_le (ha : ∀ n, a n ≠ 0)
    (hint : ∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n) μ)
    (h : ∀ i n, pairing μ (X ^ i) (firstKind a b n) = (momentVec a b i n).re) {m n : ℕ}
    (hmn : m ≤ n) : pairing μ (firstKind a b m) (firstKind a b n) = if m = n then 1 else 0 := by
  rw [as_sum_range_C_mul_X_pow' _ (Nat.lt_succ_of_le (natDegree_firstKind_le m)),
    pairing_sum_left hint]
  simp only [pairing_C_mul_left, h]
  rcases hmn.lt_or_eq with hlt | rfl
  · simp only [hlt.ne, ↓reduceIte]
    exact sum_eq_zero fun i hi ↦ by
      rw [momentVec_eq_zero a b (by simp at hi; omega), Complex.zero_re, mul_zero]
  · simp only [↓reduceIte]
    rw [sum_range_succ, momentVec_self, ← Complex.ofReal_prod, Complex.ofReal_re,
      coeff_firstKind_self, inv_mul_cancel₀ (prod_ne_zero_iff.2 fun k _ ↦ ha k), add_eq_right]
    exact sum_eq_zero fun i hi ↦ by
      rw [momentVec_eq_zero a b (by simp at hi; omega), Complex.zero_re, mul_zero]

/-- Orthonormality of the polynomials of the first kind forces finite moments: `pₙ ∈ L²(μ)`
for every `n`, and `xⁿ` is `(a₀ ⋯ aₙ₋₁) pₙ` minus a polynomial of lower degree. -/
private lemma integrable_pow_of_orthonormal (ha : ∀ n, a n ≠ 0)
    (horth : ∀ m n, ∫ x, (firstKind a b m).eval x * (firstKind a b n).eval x ∂μ =
      if m = n then 1 else 0) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ := by
  have hsq (k : ℕ) : Integrable (fun x ↦ (firstKind a b k).eval x ^ 2) μ :=
    Integrable.of_integral_ne_zero (by simp only [sq, horth]; simp)
  have hfin : IsFiniteMeasure μ := by
    have := hsq 0
    simp only [firstKind_zero, eval_one, one_pow] at this
    exact (integrable_const_iff.1 this).resolve_left one_ne_zero
  have hL2 (k : ℕ) : MemLp (fun x ↦ (firstKind a b k).eval x) 2 μ :=
    (memLp_two_iff_integrable_sq (Polynomial.continuous _).aestronglyMeasurable).2 (hsq k)
  have hpow (k : ℕ) : MemLp (fun x : ℝ ↦ x ^ k) 2 μ := by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    set P := monicThreeTerm b (fun j ↦ a (j - 1) ^ 2) k
    have hP : P ≠ 0 := (monic_monicThreeTerm _ _ k).ne_zero
    have hdeg : (P - X ^ k).degree < (k : WithBot ℕ) := by
      have := degree_sub_lt_left (q := X ^ k) (by rw [degree_monicThreeTerm, degree_X_pow]) hP
        (by rw [(monic_monicThreeTerm _ _ k).leadingCoeff, leadingCoeff_X_pow])
      rwa [degree_monicThreeTerm] at this
    have hr : MemLp (fun x : ℝ ↦ (P - X ^ k).eval x) 2 μ :=
      memLp_eval_of_forall_mem_support (g := id) fun j hj ↦
        ih j (by exact_mod_cast (le_degree_of_mem_supp j hj).trans_lt hdeg)
    have hPeq : P = C (∏ j ∈ range k, a j) * firstKind a b k := by
      rw [firstKind_eq_C_mul_monicThreeTerm, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ (prod_ne_zero_iff.2 fun j _ ↦ ha j), C_1, one_mul]
    have hPk : MemLp (fun x : ℝ ↦ P.eval x) 2 μ := by
      simpa only [hPeq, eval_mul, eval_C] using (hL2 k).const_mul (∏ j ∈ range k, a j)
    have hfun : (fun x : ℝ ↦ x ^ k) = (fun x ↦ P.eval x) - fun x ↦ (P - X ^ k).eval x := by
      funext x
      simp
    rw [hfun]
    exact hPk.sub hr
  exact (hpow n).integrable one_le_two

end Orthonormal

/-- **Orthonormality.** When no `aₙ` vanishes, a measure `μ` on `ℝ` solves the moment problem of
the Jacobi matrix exactly when the polynomials of the first kind are orthonormal in `L²(μ)`,
`∫ pₘ pₙ dμ = δₘₙ` (Schmüdgen 2017, Theorem 5.14 and Proposition 5.6). Neither side assumes
integrability: orthonormality forces `μ` to be a probability measure with finite moments. -/
theorem mem_jacobiMeasures_iff {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0) (b : ℕ → ℝ) {μ : Measure ℝ} :
    μ ∈ jacobiMeasures a b ↔ ∀ m n : ℕ,
      ∫ x, (firstKind a b m).eval x * (firstKind a b n).eval x ∂μ = if m = n then 1 else 0 := by
  constructor
  · rintro ⟨-, hmom⟩
    have hint (n : ℕ) := (hmom n).1
    have h := pairing_X_pow_firstKind_of_moment (b := b) ha hint fun i ↦ by
      simp [pairing_def, (hmom i).2, jacobiMoment_eq_re_momentVec]
    intro m n
    rcases le_total m n with hmn | hnm
    · rw [← pairing_def]
      exact pairing_firstKind_of_le ha hint (fun i n ↦ h n i) hmn
    · rw [← pairing_def, pairing_comm, pairing_firstKind_of_le ha hint (fun i n ↦ h n i) hnm]
      exact if_congr eq_comm rfl rfl
  · intro horth
    have hint (n : ℕ) := integrable_pow_of_orthonormal ha horth n
    have h := pairing_X_pow_firstKind_of_orthonormal ha hint fun m n ↦ by
      rw [pairing_def]
      exact horth m n
    refine ⟨⟨?_⟩, fun n ↦ ⟨hint n, ?_⟩⟩
    · have h00 := horth 0 0
      simp only [firstKind_zero, eval_one, mul_one, integral_const, smul_eq_mul, ↓reduceIte] at h00
      exact (ENNReal.toReal_eq_one_iff _).1 h00
    · simpa [pairing_def, jacobiMoment_eq_re_momentVec] using h n 0

end TauCeti.JacobiMatrix
