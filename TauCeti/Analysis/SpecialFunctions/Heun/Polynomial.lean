/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Heun polynomials: the polynomial criterion

The local Heun function `Hl(a, q; α, β, γ, δ; z) = ∑ cⱼ zʲ` is a polynomial exactly when its
Maclaurin coefficients vanish from some index on. For `a ≠ 0` and `γ ∉ {0, -1, -2, …}` this
happens if and only if `α` or `β` is a nonpositive integer `-n` and the accessory parameter `q` is
an eigenvalue of the `(n + 1) × (n + 1)` tridiagonal matrix `Mₙ` of DLMF 31.5.1, with diagonal
`-Q₀, …, -Qₙ`, superdiagonal `R₀, …, Rₙ₋₁` and subdiagonal `P₁, …, Pₙ`. The key identity is
`R₀ R₁ ⋯ Rₙ cₙ₊₁ = det(q - Mₙ)`: the expansion of the determinant along its last row is the
three-term recurrence of the coefficients, multiplied by `R₀ ⋯ Rₙ`.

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

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §3.3, (3.3.10)–(3.3.11), p. 36, and §3.6, (3.6.1)–(3.6.5), pp. 41–43.
* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, (8.7) and §8.3, p. 146.
* *NIST Digital Library of Mathematical Functions*, 31.5.1–31.5.2.

The determinant identity and the termination criterion are adapted from B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Heun/PolynomialCriterion.lean`
(`heunLocalCoeff_terminates_iff`, `charpoly_heunPolyMatrix_eval_eq`,
`charpoly_heunPolyMatrix_isRoot_iff`), with the continuant expansion replaced by
`TauCeti.charpoly_jacobiMatrix`.
-/

public section

noncomputable section

open Finset Polynomial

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

/-- `Pₙ₊₁ = (n + α)(n + β)`. -/
private theorem heunP_add_one (n : ℕ) : heunP α β (n + 1) = ((n : ℂ) + α) * ((n : ℂ) + β) := by
  rw [heunP_def]
  push_cast
  ring

/-- **Termination** (DLMF 31.5.2): if `α = -n` or `β = -n` and `q` is an eigenvalue of `Mₙ`, and
`γ ∉ {0, -1, …, -n}`, then the coefficients `cⱼ` of `Hl` with `j > n` vanish. For `a = 0` they
vanish for every `j ≥ 1` by Lean's convention `x / 0 = 0`. -/
theorem heunLocalCoeff_eq_zero_of_lt {n : ℕ} (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ))
    (hαβ : α = -n ∨ β = -n) (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) {j : ℕ}
    (hj : n < j) : heunLocalCoeff a q α β γ δ j = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
    rcases n + j with _ | k
    · simp
    · simp [heunLocalCoeff_add_two, heunR_def]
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
  have hrec := heunR_mul_heunLocalCoeff_add_two (q := q) (α := α) (β := β) (δ := δ)
    (heunR_ne_zero ha (hγ (n + 1)))
  rw [hn _ (by omega), hn _ (by omega), mul_zero, mul_zero, zero_sub, zero_eq_neg,
    mul_eq_zero, or_iff_left hcn, heunP_add_one, mul_eq_zero, add_eq_zero_iff_eq_neg',
    add_eq_zero_iff_eq_neg'] at hrec
  exact ⟨n, hrec,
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
    have hrec := heunR_mul_heunLocalCoeff_add_two (q := q) (α := α) (β := β) (δ := δ)
      (hR m m.lt_succ_self)
    rw [not_not.1 h₁, h₂, mul_zero, mul_zero, zero_sub, zero_eq_neg,
      mul_eq_zero, or_iff_right (hP m m.lt_succ_self)] at hrec
    exact (ih (fun k hk ↦ hR k (by omega)) (fun k hk ↦ hP k (by omega))).elim (· hrec) h₁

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
so there are at most `n + 1` of them. -/
theorem ncard_setOf_eval_charpoly_heunPolyMatrix_eq_zero_le (a α β γ δ : ℂ) (n : ℕ) :
    {q : ℂ | (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0}.ncard ≤ n + 1 := by
  have hne := (Matrix.charpoly_monic (heunPolyMatrix a α β γ δ n)).ne_zero
  convert ncard_rootSet_le (heunPolyMatrix a α β γ δ n).charpoly ℂ using 1
  · congr 1
    ext q
    simp [mem_rootSet, hne]
  · simp

end TauCeti
