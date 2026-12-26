/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.FHomotopic
public import TauCeti.Analysis.SpecialFunctions.Heun.LocalSolution
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Comp.OneSubX
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence.Operator
import TauCeti.RingTheory.Polynomial.Vieta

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

The same matrix governs every polynomial solution, not only `Hl`: Heun's equation has a nonzero
polynomial solution of degree `n` only if `α = -n` or `β = -n` (its exponent `-n` at `∞` is one
of `α`, `β`). It has a nonzero polynomial solution exactly when, for some `n` with `α = -n` or
`β = -n`, `q` is moreover an eigenvalue of `Mₙ`, with no condition on `a` or `γ`; the eigenvalue
condition only gives a solution of degree at most `n`, since for resonant parameters (`α` or `β`
also in `{0, -1, …, -(n - 1)}`) the degree can be smaller. Multiplying by the powers
`z ^ (1 - γ)`, `(z - 1) ^ (1 - δ)` and `(z - a) ^ (1 - ε)` (the F-homotopic transformations)
gives Ronveaux's eight classes of solutions `z ^ σ₀ (z - 1) ^ σ₁ (z - a) ^ σ_a p(z)` with `p` a
polynomial: each class is the polynomial problem for transformed parameters, and its solutions
have exponent `-(σ₀ + σ₁ + σ_a + n)` at `∞`, which must be `α` or `β`.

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
* `TauCeti.IsHeunSolutionOn.eq_neg_natDegree_or_eq_neg_natDegree`: a nonzero polynomial
  solution of degree `n` has `α = -n` or `β = -n`.
* `TauCeti.exists_isHeunSolutionOn_eval_iff`: Heun's equation has a nonzero polynomial solution
  if and only if `α = -n` or `β = -n` and `det(q - Mₙ) = 0` for some `n`.
* `TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn`: for `α = -n` or
  `β = -n`, `det(q - Mₙ) = 0` if and only if there is a nonzero polynomial solution of degree at
  most `n`.
* `TauCeti.isHeunSolutionOn_one_iff`: the constant `1` is a solution if and only if `q = 0` and
  `αβ = 0`.
* `TauCeti.differentiable_heunLocal_of_eval_charpoly_eq_zero`,
  `TauCeti.isHeunSolutionOn_heunLocal_of_eval_charpoly_eq_zero`: a Heun polynomial is entire and,
  for `a ≠ 0`, solves Heun's equation on every set avoiding `0`, `1` and `a`.
* `TauCeti.exists_isHeunSolutionOn_fHomotopicComp_eval_iff`: the eight classes, each the
  polynomial problem for the parameters of an F-homotopic transformation.
* `TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn_fHomotopicComp`: the
  same for a given `n`, with the degree bound.
* `TauCeti.IsHeunSolutionOn.eq_neg_or_eq_neg_of_fHomotopicComp`: the exponent
  `-(σ₀ + σ₁ + σ_a + n)` at `∞` of a solution of class `σ` is `α` or `β` (Ronveaux's table
  (3.6.9)).

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §3.3, (3.3.10)–(3.3.11), p. 36, and §3.6, (3.6.1)–(3.6.9), pp. 41–44.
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
  have hP : heunP α β (n + 1) = 0 := (heunP_add_one_eq_zero_iff α β n).2 hαβ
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
  exact ⟨n, (heunP_add_one_eq_zero_iff α β n).1 hP,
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
it acts by `Mₙ` when `Pₙ₊₁ = 0` (`eval_charpoly_heunPolyMatrix_eq_zero_iff_exists`). -/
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

/-- When `Pₙ₊₁ = 0`, the eigenvalues of `Mₙ` are the `q` for which `D_z p = q p` has a nonzero
polynomial solution `p` of degree at most `n`: `Mₙ` is the matrix of Heun's operator on the
coefficients of a polynomial of degree at most `n`. -/
private theorem eval_charpoly_heunPolyMatrix_eq_zero_iff_exists {n : ℕ}
    (hP : heunP α β (n + 1) = 0) (q : ℂ) :
    (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 ↔
      ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ heunPolyOp a α β γ δ p = C q * p := by
  refine heunPolyMatrix_def a α β γ δ n ▸
    eval_charpoly_jacobiMatrix_eq_zero_iff_exists_polynomial (fun p ↦ ?_) (fun p i ↦ ?_) hP q
  · rw [coeff_heunPolyOp_zero]
    simp [heunQ_def]
  · rw [coeff_heunPolyOp_succ]
    ring

/-- The reflection `z ↦ 1 - z` carries a polynomial solution `p` of degree at most `n` of
`D_z(1 - a; δ, γ) p = (αβ - q) p` to the polynomial solution `p(1 - z)` of
`D_z(a; γ, δ) p = q p`. -/
private theorem exists_heunPolyOp_eq_of_one_sub {n : ℕ}
    (h : ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ heunPolyOp (1 - a) α β δ γ p = C (α * β - q) * p) :
    ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ heunPolyOp a α β γ δ p = C q * p := by
  obtain ⟨p, hp0, hpn, hL⟩ := h
  refine ⟨p.comp (1 - X), fun h ↦ hp0 (comp_one_sub_X_eq_zero_iff.1 h), ?_, ?_⟩
  · rwa [natDegree_comp_one_sub_X]
  · rw [heunPolyOp_comp_one_sub, hL, ← sub_mul, ← map_sub, sub_sub_cancel, mul_comp, C_comp]

/-- **The reflection `z ↦ 1 - z` on the polynomial eigenvalues**: for `α = -n` or `β = -n`,
`αβ - q` is an eigenvalue of `Mₙ(1 - a; δ, γ)` if and only if `q` is an eigenvalue of
`Mₙ(a; γ, δ)`. A polynomial solution `p` of degree at most `n` of Heun's equation
with `(a, q; α, β, γ, δ)` gives the polynomial solution `p(1 - z)` with
`(1 - a, αβ - q; α, β, δ, γ)` (DLMF 31.3.6). -/
theorem eval_charpoly_heunPolyMatrix_one_sub_eq_zero_iff {n : ℕ} (hαβ : α = -n ∨ β = -n)
    (q : ℂ) : (heunPolyMatrix (1 - a) α β δ γ n).charpoly.eval (α * β - q) = 0 ↔
      (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 := by
  have hP : heunP α β (n + 1) = 0 := (heunP_add_one_eq_zero_iff α β n).2 hαβ
  rw [eval_charpoly_heunPolyMatrix_eq_zero_iff_exists hP,
    eval_charpoly_heunPolyMatrix_eq_zero_iff_exists hP]
  refine ⟨exists_heunPolyOp_eq_of_one_sub, fun h ↦ ?_⟩
  -- The converse is the same statement for `(1 - a, αβ - q; α, β, δ, γ)`.
  exact exists_heunPolyOp_eq_of_one_sub (a := 1 - a) (γ := δ) (δ := γ) (q := α * β - q)
    (by simpa only [sub_sub_cancel] using h)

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
  exact eq_prod_X_sub_C_of_monic_of_isRoot (s := univ) (Matrix.charpoly_monic _)
    (by simp [Matrix.charpoly_natDegree_eq_dim]) hinj.injOn fun i _ ↦ hroot i

/-! ### Polynomial solutions and the eight classes -/

/-- On a set avoiding `0`, `1` and `a`, a polynomial `p` solves Heun's equation exactly where
`D_z p - q p` vanishes: Heun's equation multiplied by `z(z - 1)(z - a)` is `D_z p = q p`. -/
private theorem isHeunSolutionOn_eval_iff_forall {p : ℂ[X]} {U : Set ℂ} (h₀ : 0 ∉ U)
    (h₁ : 1 ∉ U) (ha : a ∉ U) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U ↔
      ∀ z ∈ U, (heunPolyOp a α β γ δ p - C q * p).eval z = 0 := by
  have hd : deriv (fun z ↦ p.eval z) = fun z ↦ p.derivative.eval z := funext fun _ ↦ p.deriv
  rw [isHeunSolutionOn_iff, and_iff_right p.differentiable.differentiableOn, hd]
  refine forall₂_congr fun z hz ↦ ?_
  have hz₀ : z ≠ 0 := ne_of_mem_of_not_mem hz h₀
  have hz₁ : z - 1 ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz h₁)
  have hza : z - a ≠ 0 := sub_ne_zero.2 (ne_of_mem_of_not_mem hz ha)
  have key : p.derivative.derivative.eval z + (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a))
      * p.derivative.eval z + (α * β * z - q) / (z * (z - 1) * (z - a)) * p.eval z =
      (heunPolyOp a α β γ δ p - C q * p).eval z / (z * (z - 1) * (z - a)) := by
    simp only [heunPolyOp, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_one]
    field_simp
    ring
  rw [Polynomial.deriv, key, div_eq_zero_iff, or_iff_left (by simp [hz₀, hz₁, hza])]

/-- On an infinite set avoiding `0`, `1` and `a`, a polynomial `p` solves Heun's equation if and
only if `D_z p = q p`. -/
private theorem isHeunSolutionOn_eval_iff {p : ℂ[X]} {U : Set ℂ} (hU : U.Infinite) (h₀ : 0 ∉ U)
    (h₁ : 1 ∉ U) (ha : a ∉ U) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U ↔ heunPolyOp a α β γ δ p = C q * p := by
  rw [isHeunSolutionOn_eval_iff_forall h₀ h₁ ha, ← sub_eq_zero]
  exact ⟨fun h ↦ eq_zero_of_infinite_isRoot _ (hU.mono fun y hy ↦ h y hy),
    fun h z _ ↦ by rw [h, eval_zero]⟩

/-- If `D_z p = q p` for a nonzero polynomial `p` of degree `n`, then `Pₙ₊₁ = 0`: the coefficient
of `Xⁿ⁺¹` in `D_z p - q p` is `Pₙ₊₁` times the leading coefficient of `p`. -/
private theorem heunP_natDegree_add_one_eq_zero {p : ℂ[X]} (hp : p ≠ 0)
    (h : heunPolyOp a α β γ δ p = C q * p) : heunP α β (p.natDegree + 1) = 0 := by
  have hc := congrArg (fun r : ℂ[X] ↦ r.coeff (p.natDegree + 1)) h
  have h₂ : p.coeff (p.natDegree + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  simp only [coeff_heunPolyOp_succ, coeff_C_mul, coeff_natDegree_succ_eq_zero, h₂] at hc
  simpa [leadingCoeff_ne_zero.2 hp] using hc

/-- **The exponent at `∞` of a polynomial solution** (Ronveaux Part A, §3.6): if a nonzero
polynomial `p` of degree `n` solves Heun's equation on an infinite set avoiding `0`, `1` and `a`,
then `α = -n` or `β = -n`. Since `p(z)` behaves like `z ^ n = z ^ (-(-n))` at `∞`, this says
that `-n` is one of the exponents `α`, `β` there. -/
theorem IsHeunSolutionOn.eq_neg_natDegree_or_eq_neg_natDegree {p : ℂ[X]} {U : Set ℂ}
    (h : IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U) (hU : U.Infinite) (h₀ : 0 ∉ U)
    (h₁ : 1 ∉ U) (ha : a ∉ U) (hp : p ≠ 0) :
    α = -p.natDegree ∨ β = -p.natDegree :=
  (heunP_add_one_eq_zero_iff α β _).1
    (heunP_natDegree_add_one_eq_zero hp ((isHeunSolutionOn_eval_iff hU h₀ h₁ ha).1 h))

/-- **Polynomial solutions of degree at most `n`** (Ronveaux Part A, §3.6, (3.6.1)–(3.6.5)): if
`α = -n` or `β = -n`, then `q` is an eigenvalue of `Mₙ` if and only if Heun's equation with
`(a, q; α, β, γ, δ)` has a nonzero polynomial solution of degree at most `n` on an infinite set
avoiding `0`, `1` and `a`. There is no hypothesis on `a` or `γ`. -/
theorem eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn {n : ℕ} {U : Set ℂ}
    (hαβ : α = -n ∨ β = -n) (hU : U.Infinite) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U) (ha : a ∉ U) :
    (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 ↔
      ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U := by
  simp_rw [isHeunSolutionOn_eval_iff hU h₀ h₁ ha]
  exact eval_charpoly_heunPolyMatrix_eq_zero_iff_exists
    ((heunP_add_one_eq_zero_iff α β n).2 hαβ) q

/-- **Polynomial solutions of Heun's equation** (Ronveaux Part A, §3.6, (3.6.1)–(3.6.5)): on an
infinite set avoiding `0`, `1` and `a`, Heun's equation with `(a, q; α, β, γ, δ)` has a nonzero
polynomial solution if and only if `α` or `β` is a nonpositive integer `-n` and `q` is an
eigenvalue of `Mₙ`. This equivalence does not record the degree; for a given `n`,
`TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn` gives a solution of
degree at most `n` (not necessarily exactly `n`). Unlike `TauCeti.heunLocal_polynomial_iff`,
which is about the local solution `Hl` and needs `a ≠ 0` and `γ ∉ {0, -1, -2, …}`, there is no
hypothesis on the parameters, and the polynomial need not be normalized at `0`. -/
theorem exists_isHeunSolutionOn_eval_iff {U : Set ℂ} (hU : U.Infinite) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U)
    (ha : a ∉ U) :
    (∃ p : ℂ[X], p ≠ 0 ∧ IsHeunSolutionOn a q α β γ δ (fun z ↦ p.eval z) U) ↔
      ∃ n : ℕ, (α = -n ∨ β = -n) ∧ (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0 := by
  simp_rw [isHeunSolutionOn_eval_iff hU h₀ h₁ ha]
  constructor
  · rintro ⟨p, hp, hL⟩
    have hP := heunP_natDegree_add_one_eq_zero hp hL
    exact ⟨p.natDegree, (heunP_add_one_eq_zero_iff α β _).1 hP,
      (eval_charpoly_heunPolyMatrix_eq_zero_iff_exists hP q).2 ⟨p, hp, le_rfl, hL⟩⟩
  · rintro ⟨n, hαβ, hq⟩
    obtain ⟨p, hp, -, hL⟩ := (eval_charpoly_heunPolyMatrix_eq_zero_iff_exists
      ((heunP_add_one_eq_zero_iff α β n).2 hαβ) q).1 hq
    exact ⟨p, hp, hL⟩

/-- The constant `1` solves Heun's equation on an infinite set avoiding `0`, `1` and `a` if and
only if `q = 0` and `αβ = 0`: the case `n = 0` of the polynomial problem, where `M₀ = (0)`. -/
theorem isHeunSolutionOn_one_iff {U : Set ℂ} (hU : U.Infinite) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U)
    (ha : a ∉ U) :
    IsHeunSolutionOn a q α β γ δ (fun _ ↦ 1) U ↔ q = 0 ∧ α * β = 0 := by
  have h := isHeunSolutionOn_eval_iff (p := 1) (q := q) (α := α) (β := β) (γ := γ) (δ := δ) hU
    h₀ h₁ ha
  simp only [eval_one, heunPolyOp, derivative_one, derivative_zero, mul_zero, zero_add, add_zero,
    mul_one] at h
  rw [h]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hq, hαβ⟩ ↦ by simp [hq, hαβ]⟩
  · simpa using (congrArg (fun r : ℂ[X] ↦ r.coeff 0) h).symm
  · simpa using congrArg (fun r : ℂ[X] ↦ r.coeff 1) h

/-- Under the hypotheses of `TauCeti.heunLocalCoeff_eq_zero_of_lt`, `Hl` is the polynomial function
of `∑_{j ≤ n} cⱼ Xʲ`. -/
private theorem heunLocal_eq_eval_sum {n : ℕ} (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ))
    (hαβ : α = -n ∨ β = -n) (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) :
    heunLocal a q α β γ δ =
      fun z ↦ (∑ j ∈ range (n + 1), C (heunLocalCoeff a q α β γ δ j) * X ^ j).eval z := by
  funext z
  simp [heunLocal_eq_sum_range hγ hαβ hq, eval_finsetSum]

/-- Under the hypotheses of `TauCeti.heunLocalCoeff_eq_zero_of_lt` and `a ≠ 0`, the polynomial
`p = ∑_{j ≤ n} cⱼ Xʲ` of `Hl` satisfies `D_z p = q p`: its coefficients are all the `cⱼ`, and the
coefficients of `D_z p - q p` are the three-term recurrence. -/
private theorem heunPolyOp_sum_heunLocalCoeff (ha : a ≠ 0) {n : ℕ} (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ))
    (hαβ : α = -n ∨ β = -n) (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) :
    heunPolyOp a α β γ δ (∑ j ∈ range (n + 1), C (heunLocalCoeff a q α β γ δ j) * X ^ j) =
      C q * ∑ j ∈ range (n + 1), C (heunLocalCoeff a q α β γ δ j) * X ^ j := by
  have hc (j : ℕ) : (∑ i ∈ range (n + 1), C (heunLocalCoeff a q α β γ δ i) * X ^ i).coeff j =
      heunLocalCoeff a q α β γ δ j := by
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
    split_ifs with h
    · rfl
    · exact (heunLocalCoeff_eq_zero_of_lt hγ hαβ hq (by omega)).symm
  have hlt {j : ℕ} (hj : n < j) := heunLocalCoeff_eq_zero_of_lt hγ hαβ hq hj
  ext (_ | i)
  · rw [coeff_heunPolyOp_zero, coeff_C_mul, hc, hc, heunR_def]
    linear_combination mul_heunLocalCoeff_one (q := q) (α := α) (β := β) (δ := δ) ha
      (by simpa using hγ 0 (Nat.zero_le n))
  rw [coeff_heunPolyOp_succ, coeff_C_mul, hc, hc, hc]
  by_cases hi : i + 1 ≤ n
  · linear_combination heunR_mul_heunLocalCoeff_add_two (q := q) (δ := δ) (α := α) (β := β)
      (heunR_ne_zero ha (hγ (i + 1) hi))
  -- Beyond the degree: `cᵢ₊₁ = cᵢ₊₂ = 0`, and `Pₙ₊₁ = 0` or `cᵢ = 0` kills the remaining term.
  have hP : heunP α β (i + 1) * heunLocalCoeff a q α β γ δ i = 0 := by
    rcases (show i = n ∨ n < i by omega) with rfl | hi'
    · rw [(heunP_add_one_eq_zero_iff α β i).2 hαβ, zero_mul]
    · rw [hlt hi', mul_zero]
  rw [hlt (by omega : n < i + 1), hlt (by omega : n < i + 2), hP]
  ring

/-- A terminating `Hl` is entire: under the hypotheses of `TauCeti.heunLocalCoeff_eq_zero_of_lt` it
is a polynomial function. -/
theorem differentiable_heunLocal_of_eval_charpoly_eq_zero {n : ℕ} (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ))
    (hαβ : α = -n ∨ β = -n) (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) :
    Differentiable ℂ (heunLocal a q α β γ δ) := by
  rw [heunLocal_eq_eval_sum hγ hαβ hq]
  exact Polynomial.differentiable _

/-- **Heun polynomials solve Heun's equation off the singular points.** If `α = -n` or `β = -n`,
`q` is an eigenvalue of `Mₙ`, `a ≠ 0` and `γ ∉ {0, -1, …, -n}`, then the polynomial
`Hl(a, q; α, β, γ, δ; ·)` solves Heun's equation on every set avoiding `0`, `1` and `a`, not only on
the punctured disc of `TauCeti.heunLocal_isHeunSolutionOn`. -/
theorem isHeunSolutionOn_heunLocal_of_eval_charpoly_eq_zero (ha : a ≠ 0) {n : ℕ}
    (hγ : ∀ j ≤ n, γ ≠ -(j : ℂ)) (hαβ : α = -n ∨ β = -n)
    (hq : (heunPolyMatrix a α β γ δ n).charpoly.eval q = 0) {U : Set ℂ} (h₀ : 0 ∉ U)
    (h₁ : 1 ∉ U) (haU : a ∉ U) : IsHeunSolutionOn a q α β γ δ (heunLocal a q α β γ δ) U := by
  rw [heunLocal_eq_eval_sum hγ hαβ hq, isHeunSolutionOn_eval_iff_forall h₀ h₁ haU,
    heunPolyOp_sum_heunLocalCoeff ha hγ hαβ hq, sub_self]
  exact fun _ _ ↦ eval_zero

/-- **The eight classes of polynomial-type solutions** (Ronveaux Part A, §3.6, (3.6.2) and the
table (3.6.9)). Let `(q', α', β', γ', δ') = TauCeti.heunFHomotopicComp a b (q, α, β, γ, δ)` be the
parameters of the F-homotopic transformation selected by `b = (b₀, b₁, b_a)`, and let `U` be a
nonempty open set avoiding `0`, `1` and `a`, on which `z` lies in the slit plane if `b₀`, `z - 1`
does if `b₁` and `z - a` does if `b_a`. Heun's equation with `(a, q; α, β, γ, δ)` has a solution on
`U` of the form `z ^ σ₀ (z - 1) ^ σ₁ (z - a) ^ σ_a p(z)` with `p` a nonzero polynomial and the
exponent `σ₀ = 1 - γ` if `b₀` and `σ₀ = 0` otherwise (likewise `σ₁ ∈ {1 - δ, 0}`,
`σ_a ∈ {1 - ε, 0}`) if and only if `α'` or `β'` is a nonpositive integer `-n` and `q'` is an
eigenvalue of `Mₙ(a; α', β', γ', δ')`: each class is the polynomial problem for the transformed
parameters. For a given `n`, the degree bound `p.natDegree ≤ n` is
`TauCeti.eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn_fHomotopicComp`. -/
theorem exists_isHeunSolutionOn_fHomotopicComp_eval_iff (b : Bool × Bool × Bool) {U : Set ℂ}
    (hU : IsOpen U) (hne : U.Nonempty) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U) (ha : a ∉ U)
    (hs₀ : b.1 → U ⊆ Complex.slitPlane) (hs₁ : b.2.1 → ∀ z ∈ U, z - 1 ∈ Complex.slitPlane)
    (hsa : b.2.2 → ∀ z ∈ U, z - a ∈ Complex.slitPlane) :
    (∃ p : ℂ[X], p ≠ 0 ∧ IsHeunSolutionOn a q α β γ δ (fun z ↦ (if b.1 then z ^ (1 - γ) else 1)
        * (if b.2.1 then (z - 1) ^ (1 - δ) else 1)
        * (if b.2.2 then (z - a) ^ (1 - heunEps α β γ δ) else 1) * p.eval z) U) ↔
      ∃ n : ℕ, ((heunFHomotopicComp a b (q, α, β, γ, δ)).2.1 = -n ∨
          (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1 = -n) ∧
        (heunPolyMatrix a (heunFHomotopicComp a b (q, α, β, γ, δ)).2.1
          (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1
          (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.1
          (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.2 n).charpoly.eval
          (heunFHomotopicComp a b (q, α, β, γ, δ)).1 = 0 := by
  simp_rw [isHeunSolutionOn_fHomotopicComp_iff (w := fun z ↦ eval z _) b hU h₀ h₁ ha hs₀ hs₁ hsa]
  exact exists_isHeunSolutionOn_eval_iff (infinite_of_mem_nhds _ (hU.mem_nhds hne.some_mem))
    h₀ h₁ ha

/-- **The eight classes, with a degree bound**: with `(q', α', β', γ', δ')`, `b` and `U` as in
`TauCeti.exists_isHeunSolutionOn_fHomotopicComp_eval_iff`, if `α' = -n` or `β' = -n`, then `q'` is
an eigenvalue of `Mₙ(a; α', β', γ', δ')` if and only if Heun's equation with
`(a, q; α, β, γ, δ)` has a solution `z ^ σ₀ (z - 1) ^ σ₁ (z - a) ^ σ_a p(z)` on `U` with `p` a
nonzero polynomial of degree at most `n`. -/
theorem eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn_fHomotopicComp
    (b : Bool × Bool × Bool) {n : ℕ} {U : Set ℂ}
    (hαβ : (heunFHomotopicComp a b (q, α, β, γ, δ)).2.1 = -n ∨
      (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1 = -n)
    (hU : IsOpen U) (hne : U.Nonempty) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U) (ha : a ∉ U)
    (hs₀ : b.1 → U ⊆ Complex.slitPlane) (hs₁ : b.2.1 → ∀ z ∈ U, z - 1 ∈ Complex.slitPlane)
    (hsa : b.2.2 → ∀ z ∈ U, z - a ∈ Complex.slitPlane) :
    (heunPolyMatrix a (heunFHomotopicComp a b (q, α, β, γ, δ)).2.1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.1
        (heunFHomotopicComp a b (q, α, β, γ, δ)).2.2.2.2 n).charpoly.eval
        (heunFHomotopicComp a b (q, α, β, γ, δ)).1 = 0 ↔
      ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧
        IsHeunSolutionOn a q α β γ δ (fun z ↦ (if b.1 then z ^ (1 - γ) else 1)
          * (if b.2.1 then (z - 1) ^ (1 - δ) else 1)
          * (if b.2.2 then (z - a) ^ (1 - heunEps α β γ δ) else 1) * p.eval z) U := by
  simp_rw [isHeunSolutionOn_fHomotopicComp_iff (w := fun z ↦ eval z _) b hU h₀ h₁ ha hs₀ hs₁ hsa]
  exact eval_charpoly_heunPolyMatrix_eq_zero_iff_exists_isHeunSolutionOn hαβ
    (infinite_of_mem_nhds _ (hU.mem_nhds hne.some_mem)) h₀ h₁ ha

/-- **The exponent at `∞` of a solution of polynomial type** (Ronveaux Part A, (3.6.2) and the
table (3.6.9)): if `z ^ σ₀ (z - 1) ^ σ₁ (z - a) ^ σ_a p(z)`, with `p` a nonzero polynomial of degree
`n` and each `σ` one of the two exponents `0` and `1 - γ`, `1 - δ`, `1 - ε` at its singular point
(`σ` is the second exponent, which may also be zero, if `b` selects that point), solves Heun's
equation on a set `U` as in `TauCeti.exists_isHeunSolutionOn_fHomotopicComp_eval_iff`, then `α` or
`β` equals `-(σ₀ + σ₁ + σ_a + n)`, the exponent of the solution at `∞`. For instance a solution
`z ^ (1 - γ) p(z)` (class II) needs `γ - α = n + 1` or `γ - β = n + 1`. -/
theorem IsHeunSolutionOn.eq_neg_or_eq_neg_of_fHomotopicComp (b : Bool × Bool × Bool)
    {p : ℂ[X]} {U : Set ℂ}
    (h : IsHeunSolutionOn a q α β γ δ (fun z ↦ (if b.1 then z ^ (1 - γ) else 1)
        * (if b.2.1 then (z - 1) ^ (1 - δ) else 1)
        * (if b.2.2 then (z - a) ^ (1 - heunEps α β γ δ) else 1) * p.eval z) U)
    (hU : IsOpen U) (hne : U.Nonempty) (h₀ : 0 ∉ U) (h₁ : 1 ∉ U) (ha : a ∉ U)
    (hs₀ : b.1 → U ⊆ Complex.slitPlane) (hs₁ : b.2.1 → ∀ z ∈ U, z - 1 ∈ Complex.slitPlane)
    (hsa : b.2.2 → ∀ z ∈ U, z - a ∈ Complex.slitPlane) (hp : p ≠ 0) :
    α = -((if b.1 then 1 - γ else 0) + (if b.2.1 then 1 - δ else 0)
        + (if b.2.2 then 1 - heunEps α β γ δ else 0) + p.natDegree) ∨
      β = -((if b.1 then 1 - γ else 0) + (if b.2.1 then 1 - δ else 0)
        + (if b.2.2 then 1 - heunEps α β γ δ else 0) + p.natDegree) := by
  have h' := ((isHeunSolutionOn_fHomotopicComp_iff (w := fun z ↦ eval z p) b hU h₀ h₁ ha hs₀ hs₁
    hsa).1 h).eq_neg_natDegree_or_eq_neg_natDegree
      (infinite_of_mem_nhds _ (hU.mem_nhds hne.some_mem)) h₀ h₁ ha hp
  rw [heunFHomotopicComp_snd_fst, heunFHomotopicComp_snd_snd_fst] at h'
  exact h'.imp (fun h ↦ by linear_combination h) fun h ↦ by linear_combination h

end TauCeti
