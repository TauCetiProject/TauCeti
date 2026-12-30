/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Combinatorics.Enumerative.HypergeometricTerm.GosperSummable
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Polynomial.Roots

/-!
# Sequences that are not hypergeometric terms

Hypergeometric terms are closed under products and quotients, but neither under sums nor under
partial sums. This file proves both failures, over every field `K` of characteristic zero, for
families of examples that include the standard ones.

* *Partial sums.* For `a ∈ K` and `m ≥ 1` the hypergeometric term `k ↦ 1 / (k + a)ᵐ` is not
  Gosper-summable. Its shift quotient has the Gosper form `((X + a)ᵐ, (X + a + 1)ᵐ, 1)`, and
  Gosper's equation `(X + a)ᵐ x(X + 1) - (X + a)ᵐ x(X) = 1` has no polynomial solution, since
  `(X + a)ᵐ` does not divide `1`. Hence the harmonic numbers `Hₙ = ∑_{k<n} 1 / (k + 1)` and those
  of higher order, also with an additive constant, are not hypergeometric terms.
* *Sums.* Let `p(k) t(k + 1) = q(k) t(k)` with `deg p ≠ deg q`, and let `t` have infinitely many
  nonzero values. Then `t + R` is not a hypergeometric term for any polynomial
  `R ≠ 0`: by the criterion `IsHypergeometricTerm.isHypergeometricTerm_add_iff`, `t` would be a
  rational function of `k`, whose shift quotient has numerator and denominator of equal degree. In
  particular `k ↦ k! + 1` is not a hypergeometric term, although `k!` and `1` are.

## Main results

* `TauCeti.isHypergeometricTerm_inv_add_pow`: `k ↦ 1 / (k + a)ᵐ` is a hypergeometric term.
* `TauCeti.not_isGosperSummable_inv_add_pow`: for `m ≥ 1` it is not Gosper-summable.
* `TauCeti.not_isHypergeometricTerm_sum_inv_add_pow_add`: its partial sums, up to any additive
  constant, are not a hypergeometric term.
* `TauCeti.not_isHypergeometricTerm_harmonic`: the harmonic numbers are not a hypergeometric term.
* `TauCeti.not_isHypergeometricTerm_add_eval`: a hypergeometric term whose shift quotient has
  numerator and denominator of different degrees, plus a nonzero polynomial, is not a
  hypergeometric term.
* `TauCeti.not_isHypergeometricTerm_factorial_add_one`: `k ↦ k! + 1` is not a hypergeometric term.

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, Chapter 5.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Section 5.2, p. 93, and
  Section 5.4.
-/

public section

open Filter Polynomial

namespace TauCeti

variable {K : Type*} [Field K]

/-! ### Partial sums -/

/-- The sequence `k ↦ 1 / (k + a)ᵐ`, with `0⁻¹ = 0`, is a hypergeometric term. -/
theorem isHypergeometricTerm_inv_add_pow (a : K) (m : ℕ) :
    IsHypergeometricTerm fun k : ℕ ↦ (((k : K) + a) ^ m)⁻¹ := by
  convert ((X + C a) ^ m).isHypergeometricTerm_eval.inv using 1
  ext k
  simp

variable [CharZero K]

/-- For `m ≥ 1` the sequence `k ↦ 1 / (k + a)ᵐ` is not Gosper-summable. -/
theorem not_isGosperSummable_inv_add_pow (a : K) {m : ℕ} (hm : m ≠ 0) :
    ¬IsGosperSummable fun k : ℕ ↦ (((k : K) + a) ^ m)⁻¹ := by
  intro h
  -- shift the sequence past a possible zero of `k + a`
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_atTop_not_isRoot_natCast (X_add_C_ne_zero a))
  have hne (k : ℕ) : (k : K) + (N + a) ≠ 0 := by
    simpa [add_assoc] using hN (k + N) (Nat.le_add_left N k)
  set b : K := N + a
  replace h : IsGosperSummable fun k : ℕ ↦ (((k : K) + b) ^ m)⁻¹ := by
    simpa [b, add_assoc] using h.comp_add N
  have hG : IsGosperForm ((X + C (b + 1)) ^ m) ((X + C b) ^ m) ((X + C b) ^ m)
      ((X + C (b + 1)) ^ m) 1 := by
    refine isGosperForm_iff.2 ⟨one_ne_zero, by simp [mul_comm], fun j ↦ ?_⟩
    have hj : IsUnit (-b - -(j + (b + 1))) := by
      refine isUnit_iff_ne_zero.2 fun hj ↦ Nat.cast_add_one_ne_zero (R := K) j ?_
      linear_combination hj
    have hcop := (isCoprime_X_sub_C_of_isUnit_sub hj).pow (m := m) (n := m)
    simp only [C_neg, sub_neg_eq_add] at hcop
    simpa only [pow_comp, add_comp, X_comp, C_comp, add_assoc, ← C_add] using hcop
  rw [hG.isGosperSummable_iff (pow_ne_zero m (X_add_C_ne_zero _)) (fun k ↦ ?_)
    (.of_forall fun k ↦ inv_ne_zero (pow_ne_zero m (hne k)))] at h
  · obtain ⟨x, hx⟩ := h
    -- both terms of Gosper's equation are multiples of `(X + b) ^ m`
    have hdvd : (X + C b) ^ m ∣ (1 : K[X]) := by
      rw [← hx, gosperOp_apply]
      refine dvd_sub (dvd_mul_right _ _) (Dvd.dvd.mul_right (dvd_of_eq ?_) _)
      simp only [pow_comp, add_comp, X_comp, C_comp, one_comp, C_add, C_1]
      ring
    exact not_isUnit_X_sub_C (-b) (by simpa using (isUnit_pow_iff hm).1 (isUnit_of_dvd_one hdvd))
  · have h1 := hne (k + 1)
    push_cast at h1 ⊢
    simp only [eval_pow, eval_add, eval_X, eval_C]
    rw [show (k : K) + (b + 1) = k + 1 + b by ring, mul_inv_cancel₀ (pow_ne_zero m h1),
      mul_inv_cancel₀ (pow_ne_zero m (hne k))]

/-- For `m ≥ 1` the partial sums `n ↦ ∑_{k<n} 1 / (k + a)ᵐ + c` are not a hypergeometric term, for
any constant `c`. For `a = 1` and `c = 0` they are the harmonic numbers of order `m`. -/
theorem not_isHypergeometricTerm_sum_inv_add_pow_add (a c : K) {m : ℕ} (hm : m ≠ 0) :
    ¬IsHypergeometricTerm fun n : ℕ ↦ ∑ k ∈ Finset.range n, (((k : K) + a) ^ m)⁻¹ + c :=
  fun h ↦ not_isGosperSummable_inv_add_pow a hm
    (isGosperSummable_iff_exists_isHypergeometricTerm_sum.2 ⟨c, h⟩)

/-- The harmonic numbers `Hₙ = ∑_{k<n} 1 / (k + 1)` are not a hypergeometric term. -/
theorem not_isHypergeometricTerm_harmonic :
    ¬IsHypergeometricTerm fun n : ℕ ↦ (harmonic n : K) := by
  simpa [harmonic] using not_isHypergeometricTerm_sum_inv_add_pow_add (1 : K) 0 one_ne_zero

/-! ### Sums -/

/-- Let `p(k) t(k + 1) = q(k) t(k)` for every `k`, where `deg p ≠ deg q` and `t` has infinitely many
nonzero values. Then `k ↦ t(k) + R(k)` is not a hypergeometric term for any polynomial `R ≠ 0`. -/
theorem not_isHypergeometricTerm_add_eval {t : ℕ → K} {p q R : K[X]}
    (h : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (ht : ∃ᶠ k : ℕ in atTop, t k ≠ 0) (hdeg : p.natDegree ≠ q.natDegree) (hR : R ≠ 0) :
    ¬IsHypergeometricTerm fun k : ℕ ↦ t k + R.eval (k : K) := by
  intro hsum
  have hp : p ≠ 0 := by
    rintro rfl
    have hq : q ≠ 0 := by
      rintro rfl
      exact hdeg rfl
    exact ht ((eventually_eq_zero_of_eventually_eval_natCast_mul_eq_zero hq
      (.of_forall fun k ↦ by simpa using (h k).symm)).mono fun _ ↦ not_not.2)
  have hth : IsHypergeometricTerm t := isHypergeometricTerm_iff.2 ⟨p, q, hp, h⟩
  have ht₀ : ∀ᶠ k : ℕ in atTop, t k ≠ 0 :=
    hth.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 ↦ ht (h0.mono fun _ ↦ by simp)
  -- `t` would be the rational function `Q R / P`
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := (hth.isHypergeometricTerm_add_iff R.isHypergeometricTerm_eval ht₀
    ((eventually_atTop_not_isRoot_natCast hR).mono fun _ ↦ mt IsRoot.def.2)).1 hsum
  set S := Q * R
  have hS : S ≠ 0 := mul_ne_zero hQ hR
  have hrel : p * P * taylor 1 S = taylor 1 P * q * S := by
    refine eq_of_eventually_eval_natCast_eq (.of_forall fun k ↦ ?_)
    have h1 := hPQ (k + 1)
    push_cast at h1
    simp only [S, eval_mul, taylor_eval]
    linear_combination -p.eval (k : K) * P.eval (k : K) * h1 +
      P.eval ((k : K) + 1) * P.eval (k : K) * h k + P.eval ((k : K) + 1) * q.eval (k : K) * hPQ k
  have hT {F : K[X]} (hF : F ≠ 0) : taylor 1 F ≠ 0 := by simpa using hF
  have hq : q ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (mul_ne_zero hp hP) (hT hS) (by simpa using hrel)
  have hd := congrArg natDegree hrel
  rw [natDegree_mul (mul_ne_zero hp hP) (hT hS), natDegree_mul hp hP,
    natDegree_mul (mul_ne_zero (hT hP) hq) hS, natDegree_mul (hT hP) hq, natDegree_taylor,
    natDegree_taylor] at hd
  lia

/-- The sequence `k ↦ k! + 1` is not a hypergeometric term, although `k!` and `1` are. -/
theorem not_isHypergeometricTerm_factorial_add_one :
    ¬IsHypergeometricTerm fun k : ℕ ↦ (k.factorial : K) + 1 := by
  simpa using not_isHypergeometricTerm_add_eval (t := fun k ↦ (k.factorial : K)) (p := 1)
    (q := X + 1) (R := 1) (fun k ↦ by simp [Nat.factorial_succ])
    (.of_forall fun k ↦ Nat.cast_ne_zero.2 k.factorial_ne_zero)
    (by simp) one_ne_zero

end TauCeti
