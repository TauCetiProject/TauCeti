/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Algebra.Polynomial.Taylor

/-!
# Linear independence of powers of translates

Let `R` be an integral domain of characteristic zero and `g ∈ R[X]` a polynomial of degree `m`.
For pairwise distinct `a₁, …, a_n ∈ R` with `n ≤ m`, the powers of the translates

`g(X + aᵢ) ^ e`, `1 ≤ i ≤ n`, `e ≥ 1`,

are linearly independent over `R` (`Polynomial.linearIndependent_taylor_pow`). Here
`g(X + a) = taylor a g`.

The key step is a statement about one power `h = g ^ e` of degree `N`: if a combination
`∑ᵢ cᵢ h(X + aᵢ)` has degree at most `N - n`, then every `cᵢ` vanishes
(`Polynomial.eq_zero_of_natDegree_sum_smul_taylor_add_card_le`). Indeed, the coefficient of
`X ^ (N - j)` in `h(X + a)` is a polynomial in `a` of degree `j` whose leading coefficient is the
nonzero number `(N choose j) * h.leadingCoeff`. The vanishing of the coefficients of
`X ^ N, …, X ^ (N - n + 1)` of the combination therefore gives, inductively, the vanishing of the
power sums `∑ᵢ cᵢ aᵢ ^ j` for `j < n`, and the Vandermonde determinant of the distinct `aᵢ` then
forces `c = 0`. In the independence statement, the powers of highest exponent dominate the degree
by at least `m ≥ n`, so their coefficients vanish first.

In characteristic `p` this fails: `(X + a) ^ p = X ^ p + a ^ p`, so `(X + 1) ^ p - X ^ p` is
constant.

In the theory of linear forms in logarithms these powers are the polynomial parts
`Δ(X + λ₋₁; L₋₁ + 1) ^ (λ₀ + 1)` of the auxiliary functions in Yu's `p`-adic method, built from
Baker's binomial polynomial `Δ(X; k)` of degree `k`, with the `L₋₁ + 1` shifts
`λ₋₁ = 0, …, L₋₁`. Their independence is what turns the vanishing of an auxiliary polynomial into
the vanishing of its coefficients.

## Main results

* `Polynomial.eq_zero_of_natDegree_sum_smul_taylor_add_card_le`: a combination of at most `deg h`
  distinct translates of `h` whose degree drops by the number of translates is trivial.
* `Polynomial.linearIndependent_taylor_pow`: the powers `g(X + aᵢ) ^ (e + 1)` are linearly
  independent when there are at most `deg g` distinct shifts `aᵢ`.

## References

* K. Yu, *Linear forms in p-adic logarithms. II*, Compositio Math. 74 (1990), 15–113, §2.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {ι : Type*} [Fintype ι]

/-- If `∑ᵢ cᵢ h(X + aᵢ)` has degree at most `deg h - n`, where `n` is the number of shifts, the
power sums `∑ᵢ cᵢ aᵢ ^ j` vanish for `j < n`: the coefficient of `X ^ (deg h - j)` of the
combination is `(deg h choose j) * h.leadingCoeff` times this power sum, plus a combination of the
lower power sums. -/
private theorem sum_mul_pow_eq_zero_of_natDegree_sum_smul_taylor_add_card_le {h : R[X]}
    {a c : ι → R} (hdeg : (∑ i, c i • taylor (a i) h).natDegree + Fintype.card ι ≤ h.natDegree)
    {j : ℕ} (hj : j < Fintype.card ι) : ∑ i, c i * a i ^ j = 0 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  set N := h.natDegree
  have hjN : j < N := by omega
  -- the coefficient of `X ^ (N - j)` of the combination, sorted by powers of the shifts
  have hcoeff : ∑ k ∈ range (N + 1), ((k + (N - j)).choose (N - j) • h.coeff (k + (N - j))) *
      ∑ i, c i * a i ^ k = 0 := by
    have h0 : (∑ i, c i • taylor (a i) h).coeff (N - j) = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [finsetSum_coeff] at h0
    simp_rw [AddMonoidAlgebra.coeff_smul_apply, coeff_taylor_eq_sum (Nat.lt_succ_self N),
      smul_eq_mul, mul_sum] at h0
    rw [sum_comm] at h0
    rw [← h0]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [nsmul_eq_mul]
    ring
  rw [sum_eq_single j (fun k _ hkj ↦ ?_) (fun hj' ↦ absurd (mem_range.2 (by omega)) hj'),
    show j + (N - j) = N by omega] at hcoeff
  · have hh : h ≠ 0 := by
      rintro rfl
      simp [N] at hjN
    refine (mul_eq_zero.1 hcoeff).resolve_left ?_
    rw [nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast (Nat.choose_pos (Nat.sub_le N j)).ne')
      (leadingCoeff_ne_zero.2 hh)
  · rcases lt_or_gt_of_ne hkj with hlt | hgt
    · rw [ih k hlt (hlt.trans hj), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (show N < k + (N - j) by omega), smul_zero, zero_mul]

/-- **Translates of a polynomial are independent modulo lower degree.** Over an integral domain of
characteristic zero, let `a₁, …, a_n` be distinct and `h` a polynomial. If the combination
`∑ᵢ cᵢ h(X + aᵢ)` of the translates `h(X + aᵢ) = taylor aᵢ h` has degree at most `deg h - n`, then
every `cᵢ` vanishes. -/
theorem eq_zero_of_natDegree_sum_smul_taylor_add_card_le {h : R[X]} {a : ι → R}
    (ha : Function.Injective a) {c : ι → R}
    (hdeg : (∑ i, c i • taylor (a i) h).natDegree + Fintype.card ι ≤ h.natDegree) : c = 0 := by
  let e := Fintype.equivFin ι
  have hv := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := a ∘ e.symm) (v := c ∘ e.symm)
    (ha.comp e.symm.injective) fun k ↦ by
      simp only [Function.comp_apply]
      rw [e.symm.sum_comp (fun i ↦ c i * a i ^ (k : ℕ))]
      exact sum_mul_pow_eq_zero_of_natDegree_sum_smul_taylor_add_card_le hdeg k.isLt
  funext i
  simpa using congrFun hv (e i)

/-- A vanishing combination of the powers `g(X + aᵢ) ^ (e + 1)`, `e < E`, with at most `deg g`
distinct shifts `aᵢ`, is trivial. -/
private theorem forall_eq_zero_of_sum_sum_smul_taylor_pow_eq_zero {g : R[X]} {a : ι → R}
    (ha : Function.Injective a) (hcard : Fintype.card ι ≤ g.natDegree) :
    ∀ (E : ℕ) (c : ι → ℕ → R),
      ∑ i, ∑ e ∈ range E, c i e • taylor (a i) g ^ (e + 1) = 0 → ∀ i, ∀ e < E, c i e = 0 := by
  intro E
  induction E with
  | zero => intro c _ i e he; omega
  | succ E ih =>
    intro c hc
    simp_rw [sum_range_succ, sum_add_distrib] at hc
    set Q := ∑ i, ∑ e ∈ range E, c i e • taylor (a i) g ^ (e + 1)
    -- the lower powers have degree at most `deg g * E`
    have hQ : Q.natDegree ≤ g.natDegree * E := by
      refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        natDegree_sum_le_of_forall_le _ _ fun e he ↦ ?_
      refine (natDegree_smul_le _ _).trans ((natDegree_pow_le).trans ?_)
      rw [natDegree_taylor]
      have := mem_range.1 he
      calc (e + 1) * g.natDegree ≤ E * g.natDegree := by gcongr; omega
        _ = g.natDegree * E := mul_comm _ _
    -- so the highest powers have coefficients zero
    have htop : (fun i ↦ c i E) = 0 := by
      refine eq_zero_of_natDegree_sum_smul_taylor_add_card_le (h := g ^ (E + 1)) ha ?_
      simp_rw [taylor_pow, eq_neg_of_add_eq_zero_right hc, natDegree_neg, natDegree_pow]
      linarith
    have hQ0 : Q = 0 := by
      simpa [show ∀ i, c i E = 0 from congrFun htop] using hc
    intro i e he
    rcases (Nat.lt_succ_iff.1 he).lt_or_eq with he | rfl
    · exact ih c hQ0 i e he
    · exact congrFun htop i

/-- **Powers of translates are linearly independent.** Over an integral domain of characteristic
zero, let `g` be a polynomial and `a₁, …, a_n` distinct with `n ≤ deg g`. Then the polynomials
`g(X + aᵢ) ^ (e + 1)`, for all `i` and all `e : ℕ`, are linearly independent. -/
theorem linearIndependent_taylor_pow {g : R[X]} {a : ι → R} (ha : Function.Injective a)
    (hcard : Fintype.card ι ≤ g.natDegree) :
    LinearIndependent R fun x : ι × ℕ ↦ taylor (a x.1) g ^ (x.2 + 1) := by
  classical
  rw [linearIndependent_iff']
  intro s c hs x hx
  set E := s.sup Prod.snd + 1
  have hsub : s ⊆ univ ×ˢ range E := fun y hy ↦
    mem_product.2 ⟨mem_univ _, mem_range.2 (Nat.lt_succ_of_le (le_sup (f := Prod.snd) hy))⟩
  have h := forall_eq_zero_of_sum_sum_smul_taylor_pow_eq_zero ha hcard E
    (fun i e ↦ if (i, e) ∈ s then c (i, e) else 0) (by
      rw [← hs, ← sum_product' (f := fun i e ↦ (if (i, e) ∈ s then c (i, e) else 0) •
        taylor (a i) g ^ (e + 1))]
      simp_rw [ite_smul, zero_smul]
      rw [sum_ite_mem, inter_eq_right.2 hsub])
    x.1 x.2 (mem_range.1 ((mem_product.1 (hsub hx)).2))
  simpa [hx] using h

end Polynomial
