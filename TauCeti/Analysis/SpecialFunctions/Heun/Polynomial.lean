/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots

/-!
# Heun polynomials: the polynomial criterion and the reality of the eigenvalues

The local Heun function `Hl(a, q; α, β, γ, δ; z) = ∑ cⱼ zʲ` is a polynomial exactly when its
Maclaurin coefficients vanish from some index on. For `a ≠ 0` and `γ ∉ {0, -1, -2, …}` this
happens if and only if `α` or `β` is a nonpositive integer `-n` and the accessory parameter `q` is
an eigenvalue of the `(n + 1) × (n + 1)` tridiagonal matrix `Mₙ` of DLMF 31.5.1, with diagonal
`-Q₀, …, -Qₙ`, superdiagonal `R₀, …, Rₙ₋₁` and subdiagonal `P₁, …, Pₙ`. The key identity is
`R₀ R₁ ⋯ Rₙ cₙ₊₁ = det(q - Mₙ)`: the expansion of the determinant along its last row is the
three-term recurrence of the coefficients, multiplied by `R₀ ⋯ Rₙ`.

In general nothing can be said about the location of these eigenvalues. For real `a < 0`,
`γ > 0`, `β > 0`, real `δ` and `α = -n`, the products `Rⱼ₋₁ Pⱼ` of opposite off-diagonal entries
of `Mₙ` are positive, and the `n + 1` eigenvalues are real and simple. For real `a > 1`, `δ > 0`,
`β > 0` and real `γ` the same follows from the case `1 - a < 0`: `Mₙ` is the matrix of Heun's
operator on the polynomials of degree at most `n`, and the reflection `z ↦ 1 - z` carries the
polynomial solutions with `(a, q; -n, β, γ, δ)` to those with `(1 - a, αβ - q; -n, β, δ, γ)`.

## Main definitions

* `TauCeti.heunPolyMatrix a α β γ δ n`: the matrix `Mₙ`, a Jacobi matrix `TauCeti.jacobiMatrix`.

## Main results

* `TauCeti.heunPolyMatrix_apply`: the entries of `Mₙ`.
* `TauCeti.charpoly_heunPolyMatrix`: the characteristic polynomial of `Mₙ` is the monic
  polynomial of degree `n + 1` of the three-term recurrence with coefficients `-Qⱼ` and
  `Rⱼ₋₁ Pⱼ`.
* `TauCeti.prod_heunR_mul_heunLocalCoeff`: `R₀ ⋯ Rₙ cₙ₊₁ = det(q - Mₙ)`.
* `TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff`: `det(q - Mₙ) = 0` if and only if
  `cₙ₊₁ = 0`.
* `TauCeti.heunLocalCoeff_eq_zero_of_le`: two consecutive vanishing coefficients force all later
  ones to vanish.
* `TauCeti.heunLocal_polynomial_iff`: the polynomial criterion.
* `TauCeti.heunLocalCoeff_eq_zero_of_lt`, `TauCeti.heunLocal_eq_sum_range`: if `α = -n` or
  `β = -n` and `det(q - Mₙ) = 0`, then `Hl` is a polynomial of degree at most `n`.
* `TauCeti.heunLocalCoeff_ne_zero_of_eval_charpoly_eq_zero`: if moreover neither `α` nor `β` lies
  in `{0, -1, …, -(n - 1)}`, then `cₙ ≠ 0`, so the degree is exactly `n`.
* `TauCeti.ncard_setOf_eval_charpoly_heunPolyMatrix_eq_zero_le`: for each `n` there are at most
  `n + 1` such `q`.
* `TauCeti.eval_charpoly_heunPolyMatrix_one_sub_eq_zero_iff`: for `α = -n` or `β = -n`, `q` is an
  eigenvalue of `Mₙ(a; γ, δ)` if and only if `αβ - q` is one of `Mₙ(1 - a; δ, γ)`.
* `TauCeti.heunPolyMatrix_eigenvalues_real_of_neg`: for real `a < 0`, `γ > 0`, `β > 0` and real
  `δ`, the characteristic polynomial of `Mₙ` with `α = -n` has `n + 1` real simple roots.
* `TauCeti.heunPolyMatrix_eigenvalues_real_of_one_lt`: the same for real `a > 1`, `δ > 0`,
  `β > 0` and real `γ`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §3.3, (3.3.10)–(3.3.11), p. 36, and §3.6, (3.6.1)–(3.6.6), pp. 41–43.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, (8.7) and §8.3, p. 146.
* *NIST Digital Library of Mathematical Functions*, 31.3.6, 31.5.1–31.5.2 and 31.10.4.

The determinant identity and the termination criterion are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Heun/PolynomialCriterion.lean`
(`heunLocalCoeff_terminates_iff`, `charpoly_heunPolyMatrix_eval_eq`,
`charpoly_heunPolyMatrix_isRoot_iff`), with the continuant expansion replaced by
`TauCeti.charpoly_jacobiMatrix`.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Matrix

namespace TauCeti

/-- The `(n + 1) × (n + 1)` tridiagonal matrix `Mₙ` of DLMF 31.5.1, with diagonal
`-Q₀, …, -Qₙ`, superdiagonal `R₀, …, Rₙ₋₁` and subdiagonal `P₁, …, Pₙ`, where `Pⱼ`, `Qⱼ`, `Rⱼ`
are the coefficients of the three-term recurrence of the local Heun function. It does not depend
on the accessory parameter `q`. -/
def heunPolyMatrix (a α β γ δ : ℂ) (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  jacobiMatrix (heunR a γ) (fun j ↦ -heunQ a α β γ δ j) (heunP α β) (n + 1)

variable {a q α β γ δ : ℂ}

/-- `Mₙ` is the Jacobi matrix with superdiagonal `Rⱼ`, diagonal `-Qⱼ` and subdiagonal `Pⱼ`. -/
theorem heunPolyMatrix_def (a α β γ δ : ℂ) (n : ℕ) :
    heunPolyMatrix a α β γ δ n =
      jacobiMatrix (heunR a γ) (fun j ↦ -heunQ a α β γ δ j) (heunP α β) (n + 1) :=
  (rfl)

/-- The entries of `Mₙ`: `-Qᵢ` on the diagonal, `Rᵢ` at `(i, i + 1)`, `Pᵢ` at `(i, i - 1)`, and
`0` elsewhere. -/
theorem heunPolyMatrix_apply (a α β γ δ : ℂ) {n : ℕ} (i j : Fin (n + 1)) :
    heunPolyMatrix a α β γ δ n i j =
      if (j : ℕ) = i then -heunQ a α β γ δ i
      else if (j : ℕ) = i + 1 then heunR a γ i
      else if (i : ℕ) = j + 1 then heunP α β i
      else 0 := by
  rw [heunPolyMatrix_def, jacobiMatrix_apply]

/-- The characteristic polynomial of `Mₙ` is the monic recurrence polynomial of degree `n + 1`
with coefficients `-Qⱼ` and `Rⱼ₋₁ Pⱼ`: `p₀ = 1`, `p₁ = X + Q₀` and
`pⱼ₊₂ = (X + Qⱼ₊₁) pⱼ₊₁ - Rⱼ Pⱼ₊₁ pⱼ`. -/
theorem charpoly_heunPolyMatrix (a α β γ δ : ℂ) (n : ℕ) :
    (heunPolyMatrix a α β γ δ n).charpoly =
      monicThreeTerm (fun j ↦ -heunQ a α β γ δ j) (fun j ↦ heunR a γ (j - 1) * heunP α β j)
        (n + 1) :=
  charpoly_jacobiMatrix _ _ _ _

/-- The identity `R₀ ⋯ Rₙ₋₁ cₙ = pₙ(q)` for the recurrence polynomials `pₙ` of
`TauCeti.charpoly_heunPolyMatrix`, when `R₀, …, Rₙ₋₁` do not vanish. -/
private theorem prod_heunR_mul_heunLocalCoeff_eq_eval {n : ℕ}
    (hR : ∀ i < n, heunR a γ i ≠ 0) :
    (∏ i ∈ range n, heunR a γ i) * heunLocalCoeff a q α β γ δ n =
      (monicThreeTerm (fun j ↦ -heunQ a α β γ δ j) (fun j ↦ heunR a γ (j - 1) * heunP α β j)
        n).eval q := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h₀ : a * γ ≠ 0 := by simpa [heunR_def] using hR 0 one_pos
    simp only [range_one, prod_singleton, heunLocalCoeff_one, monicThreeTerm_one, eval_sub,
      eval_X, eval_C, heunR_def, heunQ_def, Nat.cast_zero, zero_add, mul_one, zero_mul, neg_zero,
      sub_zero]
    exact mul_div_cancel₀ q h₀
  | more n ih₀ ih₁ =>
    rw [prod_range_succ, mul_assoc, heunR_mul_heunLocalCoeff_add_two (hR _ (by omega)),
      eval_monicThreeTerm_add_two,
      ← ih₀ fun i hi ↦ hR i (by omega), ← ih₁ fun i hi ↦ hR i (by omega), prod_range_succ,
      Nat.add_sub_cancel]
    ring

/-- **The coefficients as determinants** (Ronveaux Part A, (3.6.5), p. 43): for `a ≠ 0` and
`γ ∉ {0, -1, …, -n}`, `R₀ R₁ ⋯ Rₙ cₙ₊₁ = det(q - Mₙ)`, the characteristic polynomial of `Mₙ`
at `q`. -/
theorem prod_heunR_mul_heunLocalCoeff (ha : a ≠ 0) (n : ℕ) (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ)) :
    (∏ i ∈ range (n + 1), heunR a γ i) * heunLocalCoeff a q α β γ δ (n + 1) =
      (heunPolyMatrix a α β γ δ n).charpoly.eval q := by
  rw [charpoly_heunPolyMatrix]
  exact prod_heunR_mul_heunLocalCoeff_eq_eval fun i hi ↦ heunR_ne_zero ha (hγ i (by omega))

/-- For `a ≠ 0` and `γ ∉ {0, -1, …, -n}`, `q` is an eigenvalue of `Mₙ` if and only if the
coefficient `cₙ₊₁` of `Hl` vanishes. -/
theorem eval_charpoly_heunPolyMatrix_eq_zero_iff (ha : a ≠ 0) {n : ℕ}
    (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ)) :
    (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 ↔ heunLocalCoeff a q α β γ δ (n + 1) = 0 := by
  rw [← prod_heunR_mul_heunLocalCoeff ha n hγ, mul_eq_zero,
    or_iff_right (prod_ne_zero_iff.2 fun i hi ↦ heunR_ne_zero ha (hγ i (by simpa using hi)))]

/-- If two consecutive coefficients `cₘ`, `cₘ₊₁` of `Hl` vanish, then so does every later
coefficient. This holds for all parameters, since the recurrence expresses `cⱼ₊₂` linearly in
`cⱼ₊₁` and `cⱼ`. -/
theorem heunLocalCoeff_eq_zero_of_le {m j : ℕ} (h₀ : heunLocalCoeff a q α β γ δ m = 0)
    (h₁ : heunLocalCoeff a q α β γ δ (m + 1) = 0) (hj : m ≤ j) :
    heunLocalCoeff a q α β γ δ j = 0 := by
  have key (k : ℕ) :
      heunLocalCoeff a q α β γ δ (m + k) = 0 ∧ heunLocalCoeff a q α β γ δ (m + k + 1) = 0 := by
    induction k with
    | zero => exact ⟨h₀, h₁⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [show m + (k + 1) + 1 = m + k + 2 by omega, heunLocalCoeff_add_two, ih.1, ih.2]
      simp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (key k).1

/-- **Termination** (DLMF 31.5.2): if `α = -n` or `β = -n` and `q` is an eigenvalue of `Mₙ`, and
`γ ∉ {0, -1, …, -n}`, then the coefficients `cⱼ` of `Hl` with `j > n` vanish. For `a = 0` they
vanish for every `j ≥ 1` by Lean's convention `x / 0 = 0`. -/
theorem heunLocalCoeff_eq_zero_of_lt {n : ℕ} (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ))
    (hαβ : α = -n ∨ β = -n) (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) {j : ℕ}
    (hj : n < j) : heunLocalCoeff a q α β γ δ j = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
    exact heunLocalCoeff_zero_left_succ _
  have h₁ := (eval_charpoly_heunPolyMatrix_eq_zero_iff ha hγ).1 hq
  have hP : heunP α β (n + 1) = 0 := by
    rw [heunP_add_one]
    rcases hαβ with rfl | rfl <;> simp
  refine heunLocalCoeff_eq_zero_of_le h₁ ?_ hj
  rw [heunLocalCoeff_add_two, h₁, hP]
  simp

/-- **The Heun polynomial**: under the hypotheses of `TauCeti.heunLocalCoeff_eq_zero_of_lt`,
`Hl(a, q; α, β, γ, δ; z) = ∑_{j ≤ n} cⱼ zʲ` for every `z ∈ ℂ`, a polynomial of degree at most
`n`. -/
theorem heunLocal_eq_sum_range {n : ℕ} (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ)) (hαβ : α = -n ∨ β = -n)
    (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) (z : ℂ) :
    heunLocal a q α β γ δ z = ∑ j ∈ range (n + 1), heunLocalCoeff a q α β γ δ j * z ^ j := by
  rw [heunLocal_def, tsum_eq_sum (s := range (n + 1)) fun j hj ↦ by
    rw [heunLocalCoeff_eq_zero_of_lt hγ hαβ hq (by simpa using hj), zero_mul]]

/-- **The polynomial criterion** (DLMF 31.5.1–31.5.2; Ronveaux Part A, §3.6, pp. 41–44;
Kristensson (8.7), p. 146). For `a ≠ 0` and `γ ∉ {0, -1, -2, …}`, the coefficients of `Hl`
vanish from some index on if and only if `α` or `β` is a nonpositive integer `-n` and `q` is an
eigenvalue of `Mₙ`. -/
theorem heunLocal_polynomial_iff (ha : a ≠ 0) (hγ : ∀ n : ℕ, γ ≠ -n) :
    (∃ N : ℕ, ∀ j, N ≤ j → heunLocalCoeff a q α β γ δ j = 0) ↔
      ∃ n : ℕ, (α = -n ∨ β = -n) ∧ (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨n, hαβ, hq⟩ ↦
    ⟨n + 1, fun j hj ↦ heunLocalCoeff_eq_zero_of_lt (fun j _ ↦ hγ j) hαβ hq hj⟩⟩
  have hex : ∃ n, ∀ j, n < j → heunLocalCoeff a q α β γ δ j = 0 :=
    h.imp fun N hN j hj ↦ hN j hj.le
  -- The last nonzero coefficient `cₙ`: `cₙ₊₁ = cₙ₊₂ = 0`, and the recurrence gives
  -- `Pₙ₊₁ cₙ = 0`, so `Pₙ₊₁ = (n + α)(n + β) = 0`.
  set n := Nat.find hex
  have hn : ∀ j, n < j → heunLocalCoeff a q α β γ δ j = 0 := Nat.find_spec hex
  have hcn : heunLocalCoeff a q α β γ δ n ≠ 0 := by
    intro h0
    rcases hn0 : n with _ | k
    · simp [hn0] at h0
    · refine Nat.find_min hex (show k < n by omega) fun j hj ↦ ?_
      rcases (show j = k + 1 ∨ n < j by omega) with rfl | hj
      · rwa [← hn0]
      · exact hn j hj
  have hP := (mul_eq_zero.1 (heunP_mul_heunLocalCoeff_eq_zero (heunR_ne_zero ha (hγ (n + 1)))
    (hn _ (by omega)) (hn _ (by omega)))).resolve_right hcn
  rw [heunP_add_one, mul_eq_zero] at hP
  exact ⟨n, hP.imp (fun h ↦ by linear_combination h) (fun h ↦ by linear_combination h),
    (eval_charpoly_heunPolyMatrix_eq_zero_iff ha fun j _ ↦ hγ j).2 (hn _ n.lt_succ_self)⟩

/-- Two consecutive coefficients `cₘ`, `cₘ₊₁` of `Hl` do not both vanish when `R₁, …, Rₘ` and
`P₁, …, Pₘ` do not vanish: otherwise the recurrence, run backwards, gives `c₀ = 0`. -/
private theorem heunLocalCoeff_ne_zero_or_ne_zero {m : ℕ}
    (hR : ∀ k < m, heunR a γ (k + 1) ≠ 0) (hP : ∀ k < m, heunP α β (k + 1) ≠ 0) :
    heunLocalCoeff a q α β γ δ m ≠ 0 ∨ heunLocalCoeff a q α β γ δ (m + 1) ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine or_iff_not_imp_left.2 fun h₁ h₂ ↦ ?_
    have hc := (mul_eq_zero.1 (heunP_mul_heunLocalCoeff_eq_zero (hR m m.lt_succ_self)
      (not_not.1 h₁) h₂)).resolve_left (hP m m.lt_succ_self)
    exact (ih (fun k hk ↦ hR k (by omega)) (fun k hk ↦ hP k (by omega))).elim (· hc) h₁

/-- **Exact degree** (DLMF 31.5.2): for `a ≠ 0`, `γ ∉ {0, -1, …, -n}`, `α, β ∉ {0, -1, …,
-(n - 1)}` and `q` an eigenvalue of `Mₙ`, the coefficient `cₙ` of `Hl` does not vanish. Together
with `TauCeti.heunLocalCoeff_eq_zero_of_lt`, `Hl` is then a polynomial of degree exactly `n` when
`α = -n` or `β = -n`. -/
theorem heunLocalCoeff_ne_zero_of_eval_charpoly_eq_zero (ha : a ≠ 0) {n : ℕ}
    (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ)) (hα : ∀ k < n, α ≠ -(k : ℂ)) (hβ : ∀ k < n, β ≠ -(k : ℂ))
    (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) :
    heunLocalCoeff a q α β γ δ n ≠ 0 := by
  refine (heunLocalCoeff_ne_zero_or_ne_zero (fun k hk ↦ heunR_ne_zero ha (hγ _ (by omega)))
    (fun k hk ↦ ?_)).resolve_right
    (not_not.2 ((eval_charpoly_heunPolyMatrix_eq_zero_iff ha hγ).1 hq))
  rw [heunP_add_one]
  exact mul_ne_zero (fun h ↦ hα k hk (eq_neg_of_add_eq_zero_right h))
    (fun h ↦ hβ k hk (eq_neg_of_add_eq_zero_right h))

/-- **At most `n + 1` eigenvalues** (Ronveaux Part A, (3.6.5), p. 43): for each `n` the
accessory parameters `q` with `det(q - Mₙ) = 0` are the roots of a polynomial of degree `n + 1`,
so there are at most `n + 1` of them (`Matrix.ncard_setOf_eval_charpoly_eq_zero_le`). -/
theorem ncard_setOf_eval_charpoly_heunPolyMatrix_eq_zero_le (a α β γ δ : ℂ) (n : ℕ) :
    {q : ℂ | (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0}.ncard ≤ n + 1 := by
  simpa using Matrix.ncard_setOf_eval_charpoly_eq_zero_le (heunPolyMatrix a α β γ δ n)

/-! ### Heun's operator on polynomials and the reflection `z ↦ 1 - z` -/

/-- Heun's operator `D_z = z(z - 1)(z - a) ∂² + (γ(z - 1)(z - a) + δz(z - a) + εz(z - 1)) ∂ + αβz`
(DLMF 31.10.4) acting on polynomials. On the coefficients of a polynomial of degree at most `n`
it acts by `Mₙ` when `Pₙ₊₁ = 0` (`heunPolyMatrix_mulVec_coeff`). -/
private noncomputable def heunPolyOp (a α β γ δ : ℂ) (p : ℂ[X]) : ℂ[X] :=
  X * (X - 1) * (X - C a) * derivative (derivative p) +
    (C γ * (X - 1) * (X - C a) + C δ * X * (X - C a) + C (heunEps α β γ δ) * X * (X - 1)) *
      derivative p + C (α * β) * X * p

/-- Heun's operator expanded in powers of `X`, the form in which its coefficients are read off. -/
private theorem heunPolyOp_eq (p : ℂ[X]) : heunPolyOp a α β γ δ p =
    X ^ 3 * derivative (derivative p) - C (1 + a) * (X ^ 2 * derivative (derivative p)) +
      C a * (X ^ 1 * derivative (derivative p)) +
      C (γ + δ + heunEps α β γ δ) * (X ^ 2 * derivative p) -
      C (γ * (1 + a) + a * δ + heunEps α β γ δ) * (X ^ 1 * derivative p) +
      C (γ * a) * derivative p + C (α * β) * (X ^ 1 * p) := by
  simp only [heunPolyOp, map_add, map_mul, map_one]
  ring

/-- The constant coefficient of `D_z p` is `R₀ p₁` (`Q₀ = 0`). -/
private theorem coeff_heunPolyOp_zero (p : ℂ[X]) :
    (heunPolyOp a α β γ δ p).coeff 0 = heunR a γ 0 * p.coeff 1 := by
  simp only [heunPolyOp_eq, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative]
  simp [heunR_def, mul_comm]

/-- The coefficient of `Xⁱ⁺¹` in `D_z p` is `Pᵢ₊₁ pᵢ - Qᵢ₊₁ pᵢ₊₁ + Rᵢ₊₁ pᵢ₊₂`: Heun's operator is
the three-term recurrence of the local Heun function. -/
private theorem coeff_heunPolyOp_succ (p : ℂ[X]) (i : ℕ) :
    (heunPolyOp a α β γ δ p).coeff (i + 1) = heunP α β (i + 1) * p.coeff i -
      heunQ a α β γ δ (i + 1) * p.coeff (i + 1) + heunR a γ (i + 1) * p.coeff (i + 2) := by
  simp only [heunPolyOp_eq, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_derivative,
    heunR_def, heunP_def, heunQ_def, heunEps]
  rcases i with _ | _ | i
  · simp
    ring
  · simp
    ring
  · simp [show i + 1 + 1 + 1 - 3 = i by omega, show i + 1 + 1 + 1 - 2 = i + 1 by omega]
    ring

/-- **Heun's operator commutes with the reflection** `z ↦ 1 - z` up to the parameter change of
`TauCeti.heun_moebius_one_sub`: `D_z(a; γ, δ)(p(1 - z)) = (αβ p - D_z(1 - a; δ, γ) p)(1 - z)`. -/
private theorem heunPolyOp_comp_one_sub (p : ℂ[X]) :
    heunPolyOp a α β γ δ (p.comp (1 - X)) =
      (C (α * β) * p - heunPolyOp (1 - a) α β δ γ p).comp (1 - X) := by
  simp only [heunPolyOp, derivative_comp_one_sub_X, derivative_neg, heunEps_swap, sub_comp,
    mul_comp, add_comp, C_comp, X_comp, one_comp, map_sub, map_one]
  ring

/-- `Mₙ` is the matrix of Heun's operator on the coefficients of a polynomial of degree at most
`n`. -/
private theorem heunPolyMatrix_mulVec_coeff {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n)
    (i : Fin (n + 1)) :
    (heunPolyMatrix a α β γ δ n *ᵥ fun j ↦ p.coeff j) i = (heunPolyOp a α β γ δ p).coeff i := by
  have hc (k : ℕ) (hk : n < k) : p.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [Matrix.mulVec, dotProduct, heunPolyMatrix_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j = i then -heunQ a α β γ δ i else
    if j = i + 1 then heunR a γ i else if (i : ℕ) = j + 1 then heunP α β i else 0) * p.coeff j)]
  obtain ⟨i, hi⟩ := i
  dsimp only
  -- Only the entries in the columns `i - 1`, `i`, `i + 1` of row `i` survive.
  rcases i with _ | m
  · have h (j : ℕ) : (if j = 0 then -heunQ a α β γ δ 0 else if j = 0 + 1 then heunR a γ 0 else
        if 0 = j + 1 then heunP α β 0 else 0) * p.coeff j =
        (if j = 0 then -heunQ a α β γ δ 0 * p.coeff j else 0) +
          (if j = 1 then heunR a γ 0 * p.coeff j else 0) := by
      split_ifs <;> first | omega | simp_all
    simp only [h, sum_add_distrib, sum_ite_eq', mem_range, coeff_heunPolyOp_zero]
    split_ifs with h₁
    · simp [heunQ_def]
    · simp [heunQ_def, hc 1 (by omega)]
  · have h (j : ℕ) : (if j = m + 1 then -heunQ a α β γ δ (m + 1) else if j = m + 1 + 1 then
        heunR a γ (m + 1) else if m + 1 = j + 1 then heunP α β (m + 1) else 0) * p.coeff j =
        (if j = m + 1 then -heunQ a α β γ δ (m + 1) * p.coeff j else 0) +
          (if j = m + 2 then heunR a γ (m + 1) * p.coeff j else 0) +
          (if j = m then heunP α β (m + 1) * p.coeff j else 0) := by
      split_ifs <;> first | omega | simp_all
    simp only [h, sum_add_distrib, sum_ite_eq', mem_range, coeff_heunPolyOp_succ]
    split_ifs <;> first | omega | (simp [hc (m + 2) (by omega)]; ring) | ring

/-- When `Pₙ₊₁ = 0`, Heun's operator maps polynomials of degree at most `n` to polynomials of
degree at most `n`. -/
private theorem natDegree_heunPolyOp_le {n : ℕ} (hP : heunP α β (n + 1) = 0) {p : ℂ[X]}
    (hp : p.natDegree ≤ n) : (heunPolyOp a α β γ δ p).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [coeff_heunPolyOp_succ, coeff_eq_zero_of_natDegree_lt (show p.natDegree < m + 1 by omega),
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < m + 2 by omega)]
  rcases (show m = n ∨ n < m by omega) with rfl | hm
  · rw [hP]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < m by omega)]
    ring

/-- When `Pₙ₊₁ = 0`, the eigenvalues of `Mₙ` are the `q` for which `D_z p = q p` has a nonzero
polynomial solution `p` of degree at most `n`. -/
private theorem eval_charpoly_heunPolyMatrix_eq_zero_iff_exists {n : ℕ}
    (hP : heunP α β (n + 1) = 0) (q : ℂ) :
    (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 ↔
      ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ heunPolyOp a α β γ δ p = C q * p := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨d, hd, hMd⟩
    set p : ℂ[X] := ∑ j : Fin (n + 1), C (d j) * X ^ (j : ℕ) with hp
    have hdeg : p.natDegree ≤ n := by
      rw [hp]
      refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ (natDegree_C_mul_X_pow_le _ _).trans ?_
      omega
    have hv : (fun j : Fin (n + 1) ↦ p.coeff j) = d := funext fun i ↦ by simp [hp, Fin.val_inj]
    refine ⟨p, fun h0 ↦ hd (by rw [← hv, h0]; exact funext fun _ ↦ coeff_zero _), hdeg, ?_⟩
    ext k
    rcases le_or_gt k n with hk | hk
    · have := congrFun hMd ⟨k, by omega⟩
      rw [Matrix.sub_mulVec, ← hv, Pi.sub_apply, heunPolyMatrix_mulVec_coeff hdeg] at this
      simp only [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.zero_apply] at this
      rw [coeff_C_mul]
      linear_combination -this
    · rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk),
        coeff_eq_zero_of_natDegree_lt ((natDegree_heunPolyOp_le hP hdeg).trans_lt hk), mul_zero]
  · rintro ⟨p, hp0, hdeg, hL⟩
    refine ⟨fun j ↦ p.coeff j, fun h0 ↦ hp0 ?_, funext fun i ↦ ?_⟩
    · ext k
      rcases le_or_gt k n with hk | hk
      · simpa using congrFun h0 ⟨k, by omega⟩
      · simp [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk)]
    · rw [Matrix.sub_mulVec, Pi.sub_apply, heunPolyMatrix_mulVec_coeff hdeg, hL]
      simp [coeff_C_mul]

/-- **The reflection `z ↦ 1 - z` on the polynomial eigenvalues**: for `α = -n` or `β = -n`,
`αβ - q` is an eigenvalue of `Mₙ(1 - a; δ, γ)` if and only if `q` is an eigenvalue of
`Mₙ(a; γ, δ)`. A polynomial solution `p` of degree at most `n` of Heun's equation
with `(a, q; α, β, γ, δ)` gives the polynomial solution `p(1 - z)` with
`(1 - a, αβ - q; α, β, δ, γ)` (DLMF 31.3.6). -/
theorem eval_charpoly_heunPolyMatrix_one_sub_eq_zero_iff {n : ℕ} (hαβ : α = -n ∨ β = -n)
    (q : ℂ) : (heunPolyMatrix (1 - a) α β δ γ n).charpoly.eval (α * β - q) = 0 ↔
      (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 := by
  have hP : heunP α β (n + 1) = 0 := by
    rw [heunP_add_one]
    rcases hαβ with rfl | rfl <;> simp
  -- The reflection is an involution of the polynomials of degree at most `n`.
  have hinv (p : ℂ[X]) : (p.comp (1 - X)).comp (1 - X) = p := by
    rw [comp_assoc, sub_comp, one_comp, X_comp, sub_sub_cancel, comp_X]
  have hdeg (p : ℂ[X]) : (p.comp (1 - X)).natDegree = p.natDegree := by
    rw [natDegree_comp, natDegree_sub_eq_right_of_natDegree_lt (by simp), natDegree_X, mul_one]
  rw [eval_charpoly_heunPolyMatrix_eq_zero_iff_exists hP,
    eval_charpoly_heunPolyMatrix_eq_zero_iff_exists hP]
  constructor
  · rintro ⟨p, hp0, hpn, hL⟩
    refine ⟨p.comp (1 - X), fun h ↦ hp0 ?_, (hdeg p).le.trans hpn, ?_⟩
    · rw [← hinv p, h, zero_comp]
    · rw [heunPolyOp_comp_one_sub, hL, ← sub_mul, ← map_sub, sub_sub_cancel, mul_comp, C_comp]
  · rintro ⟨p, hp0, hpn, hL⟩
    refine ⟨p.comp (1 - X), fun h ↦ hp0 ?_, (hdeg p).le.trans hpn, ?_⟩
    · rw [← hinv p, h, zero_comp]
    · rw [heunPolyOp_comp_one_sub, sub_sub_cancel, hL, ← sub_mul, ← map_sub, mul_comp, C_comp]

/-! ### Reality and simplicity of the eigenvalues -/

/-- **Real simple eigenvalues for `a < 0`**: for real `a < 0`, `γ > 0`, `β > 0` and real `δ`,
the characteristic polynomial of `Mₙ` with `α = -n` has `n + 1` real simple roots
`e₀ < ⋯ < eₙ`, and no other complex roots. The products of opposite off-diagonal entries
`Rⱼ₋₁ Pⱼ = a j (j - 1 + γ)(j - 1 - n)(j - 1 + β)`, `1 ≤ j ≤ n`, are positive, so
`Polynomial.exists_strictMono_monicThreeTerm_eq_prod` applies. -/
theorem heunPolyMatrix_eigenvalues_real_of_neg {a β γ : ℝ} (δ : ℝ) (ha : a < 0) (hγ : 0 < γ)
    (hβ : 0 < β) (n : ℕ) :
    ∃ e : Fin (n + 1) → ℝ, StrictMono e ∧
      (heunPolyMatrix a (-n) β γ δ n).charpoly = ∏ i, (X - C (e i : ℂ)) := by
  -- The recurrence coefficients `-Qⱼ` and `Rⱼ₋₁ Pⱼ` of `charpoly_heunPolyMatrix` are real.
  set A : ℕ → ℝ := fun j ↦ -(j * ((j - 1 + γ) * (1 + a) + a * δ + (-n + β + 1 - γ - δ)))
  set B : ℕ → ℝ := fun j ↦
    a * (((j - 1 : ℕ) : ℝ) + 1) * (((j - 1 : ℕ) : ℝ) + γ) * ((j - 1 + -n) * (j - 1 + β))
  have hB : ∀ j, 0 < j → j < n + 1 → 0 < B j := by
    intro j hj hjn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hj
    have hm : (m : ℝ) < n := by exact_mod_cast (show m < n by omega)
    have h := mul_pos (mul_pos (mul_pos (neg_pos.2 ha) (by positivity : (0 : ℝ) < m + 1))
      (by positivity : (0 : ℝ) < m + γ)) (mul_pos (sub_pos.2 hm) (by positivity : (0 : ℝ) < m + β))
    simp only [B]
    push_cast
    linarith
  obtain ⟨e, he, hp⟩ := exists_strictMono_monicThreeTerm_eq_prod A B hB
  refine ⟨e, he, ?_⟩
  have hA' : (fun j ↦ -heunQ a (-n) β γ δ j) = Complex.ofRealHom ∘ A := by
    ext j
    simp only [heunQ_def, heunEps, A, Function.comp_apply, Complex.ofRealHom_eq_coe]
    push_cast
    ring
  have hB' : (fun j ↦ heunR a γ (j - 1) * heunP (-n) β j) = Complex.ofRealHom ∘ B := by
    ext j
    simp only [heunR_def, heunP_def, B, Function.comp_apply, Complex.ofRealHom_eq_coe]
    push_cast
    ring
  rw [charpoly_heunPolyMatrix, hA', hB', ← map_monicThreeTerm, hp, Polynomial.map_prod]
  simp

/-- **Real simple eigenvalues for `a > 1`**: for real `a > 1`, `δ > 0`, `β > 0` and real `γ`,
the characteristic polynomial of `Mₙ` with `α = -n` has `n + 1` real simple roots
`e₀ < ⋯ < eₙ`, and no other complex roots. The reflection `z ↦ 1 - z`
(`TauCeti.eval_charpoly_heunPolyMatrix_one_sub_eq_zero_iff`) carries the eigenvalues `e'ᵢ` of
`Mₙ(1 - a; δ, γ)`, real and simple by `TauCeti.heunPolyMatrix_eigenvalues_real_of_neg` since
`1 - a < 0`, to the `n + 1` distinct eigenvalues `αβ - e'ᵢ` of `Mₙ(a; γ, δ)`. -/
theorem heunPolyMatrix_eigenvalues_real_of_one_lt {a β δ : ℝ} (γ : ℝ) (ha : 1 < a) (hδ : 0 < δ)
    (hβ : 0 < β) (n : ℕ) :
    ∃ e : Fin (n + 1) → ℝ, StrictMono e ∧
      (heunPolyMatrix a (-n) β γ δ n).charpoly = ∏ i, (X - C (e i : ℂ)) := by
  obtain ⟨e', he', hp'⟩ := heunPolyMatrix_eigenvalues_real_of_neg γ (sub_neg.2 ha) hδ hβ n
  push_cast at hp'
  set e : Fin (n + 1) → ℝ := fun i ↦ -n * β - e' i.rev with he
  have hmono : StrictMono e := fun i j hij ↦ by simpa [he] using he' (Fin.rev_lt_rev.2 hij)
  refine ⟨e, hmono, ?_⟩
  have hroot (i : Fin (n + 1)) : (heunPolyMatrix a (-n) β γ δ n).charpoly.IsRoot (e i) := by
    rw [IsRoot.def, ← eval_charpoly_heunPolyMatrix_one_sub_eq_zero_iff (Or.inl rfl),
      show -(n : ℂ) * β - (e i : ℂ) = e' i.rev by simp [he], hp', eval_prod,
      prod_eq_zero_iff]
    exact ⟨i.rev, mem_univ _, by simp⟩
  -- A monic polynomial of degree `n + 1` with the `n + 1` distinct roots `eᵢ` is `∏ (X - eᵢ)`.
  have hinj : Function.Injective fun i ↦ (e i : ℂ) := fun i j h ↦
    hmono.injective (Complex.ofReal_injective h)
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _)
    (Matrix.charpoly_monic _) (Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj)
      fun i ↦ dvd_iff_isRoot.2 (hroot i)) ?_
  rw [Matrix.charpoly_natDegree_eq_dim, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _]
  simp

end TauCeti
