/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# The `φ`-adic expansion of a polynomial and the coefficient valuation

Let `φ` be a monic polynomial of positive degree `m` over a commutative ring. Every polynomial
`f` is a finite sum `f = ∑ aᵢ * φ ^ i` with `deg aᵢ < m`, and the coefficients are unique. They
are computed by repeated division with remainder: `aᵢ = (f /ₘ φ ^ i) %ₘ φ`, which is
`phiExpansion φ f i`. Dividing by `φ ^ i` and then by `φ` is dividing by `φ ^ (i + 1)`
(`Polynomial.divByMonic_divByMonic`), so `f /ₘ φ ^ i = aᵢ + φ * (f /ₘ φ ^ (i + 1))`, and
induction gives `f = ∑_{i < n} aᵢ * φ ^ i + φ ^ n * (f /ₘ φ ^ n)` for every `n`. The quotient
`f /ₘ φ ^ n` vanishes once `n * m > deg f`, which gives the reconstruction and the vanishing of
the coefficients beyond `deg f / m`. For uniqueness, the remainder and the quotient of
`a + φ * g` by `φ` are `a` and `g` when `deg a < m`.

For `a ∈ ℤ[X]`, `coefficientValuation p a` is the least `p`-adic valuation of a nonzero
coefficient of `a`, and `⊤` for `a = 0`: the Gauss valuation. The zero coefficients are left out,
so the junk value `padicValInt p 0 = 0` never enters the minimum. For `p ≠ 1`, `p ^ N` divides
every coefficient of `a` exactly when `N ≤ coefficientValuation p a`.

## Main definitions

* `TauCeti.Computational.phiExpansion`: the `i`-th coefficient of `f` in base `φ`.
* `TauCeti.Computational.coefficientValuation`: the Gauss valuation of an integer polynomial.

## Main results

* `Polynomial.divByMonic_divByMonic`: `f /ₘ p /ₘ q = f /ₘ (p * q)` for monic `p`.
* `TauCeti.Computational.sum_phiExpansion_mul_pow`: the reconstruction
  `∑_{i ≤ deg f / deg φ} phiExpansion φ f i * φ ^ i = f`.
* `TauCeti.Computational.degree_phiExpansion_lt`,
  `TauCeti.Computational.natDegree_phiExpansion_lt`: the coefficients have degree below `deg φ`.
* `TauCeti.Computational.phiExpansion_eq_zero_of_lt`: the coefficients beyond `deg f / deg φ`
  vanish.
* `TauCeti.Computational.phiExpansion_sum_mul_pow`: uniqueness of the expansion.
* `TauCeti.Computational.phiExpansion_X`: for `φ = X` the coefficients are `C (f.coeff i)`.
* `TauCeti.Computational.le_coefficientValuation_iff`: `N ≤ coefficientValuation p a` exactly
  when `p ^ N` divides every coefficient of `a`.

The file ends with computed checks: over `ℤ`, `X ^ 2 = 1 + 2 (X - 1) + (X - 1) ^ 2`, `3 X + 9`
has `3`-adic coefficient valuation `1`, and `X ^ 2` has coefficient valuation `0`.

## References

* J. Guàrdia, J. Montes and E. Nart, *Newton polygons of higher order in algebraic number
  theory*, arXiv:0807.2620v2, §1.2, Definition 1.6, p. 7.
-/

public section

open Polynomial Finset

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- Dividing by a monic `p` and then by `q` is dividing by `p * q`. -/
theorem divByMonic_divByMonic {p : R[X]} (hp : p.Monic) (q f : R[X]) :
    f /ₘ p /ₘ q = f /ₘ (p * q) := by
  nontriviality R
  -- If `q` is not monic, neither is `p * q`, and both sides are `0`.
  rcases (em q.Monic).symm with hq | hq
  · rw [divByMonic_eq_of_not_monic _ hq,
      divByMonic_eq_of_not_monic _ fun hpq ↦ hq (hp.of_mul_monic_left hpq)]
  have hdeg : f %ₘ p + p * (f /ₘ p %ₘ q) ∈ degreeLT R (p * q).natDegree := by
    rw [hp.natDegree_mul hq]
    refine add_mem (degreeLT_mono (by omega) (modByMonic_mem_degreeLT hp f))
      (mul_mem_degreeLT_of_natDegree_le le_rfl (by omega) ?_)
    rw [Nat.add_sub_cancel_left]
    exact modByMonic_mem_degreeLT hq _
  refine (div_modByMonic_unique _ _ (hp.mul hq) ⟨?_,
    (mem_degreeLT_natDegree_iff (hp.mul hq).ne_zero).1 hdeg⟩).1.symm
  conv_rhs => rw [← modByMonic_add_div f p, ← modByMonic_add_div (f /ₘ p) q]
  ring

end Polynomial

namespace TauCeti.Computational

variable {R : Type*} [CommRing R] {φ : R[X]}

/-- The `i`-th coefficient of `f` in base `φ`: `(f /ₘ φ ^ i) %ₘ φ`. -/
noncomputable def phiExpansion (φ f : R[X]) (i : ℕ) : R[X] :=
  (f /ₘ φ ^ i) %ₘ φ

/-- The Gauss valuation of `a`: the least `p`-adic valuation of a nonzero coefficient, and `⊤`
for the zero polynomial. -/
noncomputable def coefficientValuation (p : ℕ) (a : ℤ[X]) : WithTop ℕ :=
  a.support.inf fun i => ((padicValInt p (a.coeff i) : ℕ) : WithTop ℕ)

/-- Every coefficient of the expansion of `0` is `0`. -/
@[simp]
theorem phiExpansion_zero (φ : R[X]) (i : ℕ) : phiExpansion φ 0 i = 0 := by
  simp [phiExpansion]

/-- The `(i + 1)`-st coefficient of `f` in base `φ` is the `i`-th coefficient of `f /ₘ φ`. -/
theorem phiExpansion_succ (hφ : φ.Monic) (f : R[X]) (i : ℕ) :
    phiExpansion φ f (i + 1) = phiExpansion φ (f /ₘ φ) i := by
  rw [phiExpansion, phiExpansion, divByMonic_divByMonic hφ, ← pow_succ']

/-- After `n` steps of the expansion, `f` is the partial sum of the first `n` terms plus
`φ ^ n * (f /ₘ φ ^ n)`. -/
theorem sum_phiExpansion_mul_pow_add (hφ : φ.Monic) (f : R[X]) (n : ℕ) :
    ∑ i ∈ range n, phiExpansion φ f i * φ ^ i + φ ^ n * (f /ₘ φ ^ n) = f := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rw [← ih, ← modByMonic_add_div (f /ₘ φ ^ n) φ,
      divByMonic_divByMonic (hφ.pow n), ← pow_succ]
    rw [sum_range_succ, phiExpansion]
    ring

/-- **Reconstruction.** For `φ` monic of positive degree, `f` is the sum of its coefficients in
base `φ` times the powers of `φ`, up to the index `f.natDegree / φ.natDegree`. -/
theorem sum_phiExpansion_mul_pow (hφ : φ.Monic) (hm : 0 < φ.natDegree) (f : R[X]) :
    ∑ i ∈ range (f.natDegree / φ.natDegree + 1), phiExpansion φ f i * φ ^ i = f := by
  nontriviality R
  have h := sum_phiExpansion_mul_pow_add hφ f (f.natDegree / φ.natDegree + 1)
  rwa [(divByMonic_eq_zero_iff (hφ.pow _)).2 (degree_lt_degree ?_), mul_zero, add_zero] at h
  rw [hφ.natDegree_pow]
  exact (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self _)

/-- Every coefficient in base a monic `φ` has degree below the degree of `φ`. -/
theorem degree_phiExpansion_lt [Nontrivial R] (hφ : φ.Monic) (f : R[X]) (i : ℕ) :
    (phiExpansion φ f i).degree < φ.degree :=
  degree_modByMonic_lt _ hφ

/-- For `φ` monic of positive degree, every coefficient in base `φ` has `natDegree` below
`φ.natDegree`. -/
theorem natDegree_phiExpansion_lt (hφ : φ.Monic) (hm : 0 < φ.natDegree) (f : R[X]) (i : ℕ) :
    (phiExpansion φ f i).natDegree < φ.natDegree :=
  natDegree_modByMonic_lt _ hφ fun h ↦ by simp [h] at hm

/-- The coefficients of `f` in base a monic `φ` vanish beyond the index
`f.natDegree / φ.natDegree`. -/
theorem phiExpansion_eq_zero_of_lt (hφ : φ.Monic) {f : R[X]} {i : ℕ}
    (hi : f.natDegree / φ.natDegree < i) : phiExpansion φ f i = 0 := by
  nontriviality R
  rcases Nat.eq_zero_or_pos φ.natDegree with hm | hm
  · simp [phiExpansion, eq_one_of_monic_natDegree_zero hφ hm]
  rw [phiExpansion, (divByMonic_eq_zero_iff (hφ.pow i)).2 (degree_lt_degree ?_), zero_modByMonic]
  rw [hφ.natDegree_pow]
  exact (Nat.div_lt_iff_lt_mul hm).1 hi

/-- **Uniqueness.** If every `a j` has degree below the degree of a monic `φ`, then for `i < n`
the `i`-th coefficient of `∑ j ∈ range n, a j * φ ^ j` in base `φ` is `a i`. -/
theorem phiExpansion_sum_mul_pow (hφ : φ.Monic) {a : ℕ → R[X]}
    (ha : ∀ j, (a j).degree < φ.degree) {n i : ℕ} (hi : i < n) :
    phiExpansion φ (∑ j ∈ range n, a j * φ ^ j) i = a i := by
  nontriviality R
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    have hsum : ∑ j ∈ range (n + 1), a j * φ ^ j = φ * ∑ j ∈ range n, a (j + 1) * φ ^ j + a 0 := by
      rw [sum_range_succ', mul_sum, pow_zero, mul_one]
      exact congrArg (· + a 0) (sum_congr rfl fun j _ ↦ by ring)
    rw [hsum]
    rcases i with _ | i
    · rw [phiExpansion, pow_zero, divByMonic_one, hφ.modByMonic_mul_add,
        (modByMonic_eq_self_iff hφ).2 (ha 0)]
    · rw [phiExpansion_succ hφ, hφ.divByMonic_mul_add, (divByMonic_eq_zero_iff hφ).2 (ha 0),
        add_zero]
      exact ih (a := fun j ↦ a (j + 1)) (fun j ↦ ha (j + 1)) (by omega)

/-- In base `X`, the coefficients of `f` are the constant polynomials `C (f.coeff i)`. -/
theorem phiExpansion_X (f : R[X]) (i : ℕ) : phiExpansion X f i = C (f.coeff i) := by
  nontriviality R
  have h := phiExpansion_sum_mul_pow monic_X (a := fun j ↦ C (f.coeff j))
    (fun j ↦ degree_C_le.trans_lt (by simp)) (Nat.lt_succ_of_le (Nat.le_add_left i f.natDegree))
  rwa [← as_sum_range_C_mul_X_pow' f (by omega)] at h

/-- The coefficient valuation of `0` is `⊤`. -/
@[simp]
theorem coefficientValuation_zero (p : ℕ) : coefficientValuation p 0 = ⊤ := by
  simp [coefficientValuation]

/-- The coefficient valuation of a nonzero constant `c` is the `p`-adic valuation of `c`. -/
theorem coefficientValuation_C (p : ℕ) {c : ℤ} (hc : c ≠ 0) :
    coefficientValuation p (C c) = padicValInt p c := by
  rw [coefficientValuation, support_C hc, Finset.inf_singleton, coeff_C_zero]

/-- For `p ≠ 1`, `N` is at most the coefficient valuation of `a` exactly when `p ^ N` divides
every coefficient of `a`. -/
theorem le_coefficientValuation_iff {p : ℕ} (hp : p ≠ 1) {N : ℕ} {a : ℤ[X]} :
    (N : WithTop ℕ) ≤ coefficientValuation p a ↔ ∀ i, (p : ℤ) ^ N ∣ a.coeff i := by
  simp only [coefficientValuation, Finset.le_inf_iff, mem_support_iff, Nat.cast_le]
  refine forall_congr' fun i ↦ ?_
  rw [padicValInt_dvd_iff_of_ne_one hp]
  tauto

example : phiExpansion (X - 1) (X ^ 2 : ℤ[X]) 0 = 1 ∧ phiExpansion (X - 1) (X ^ 2 : ℤ[X]) 1 = 2 ∧
    phiExpansion (X - 1) (X ^ 2 : ℤ[X]) 2 = 1 := by
  have hφ : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have hdeg : (X - 1 : ℤ[X]).degree = 1 := by simpa using degree_X_sub_C (1 : ℤ)
  have ha (j : ℕ) : (C (Nat.choose 2 j : ℤ)).degree < (X - 1 : ℤ[X]).degree :=
    degree_C_le.trans_lt (by rw [hdeg]; exact zero_lt_one)
  have hsum : ∑ j ∈ range 3, C (Nat.choose 2 j : ℤ) * (X - 1) ^ j = (X ^ 2 : ℤ[X]) := by
    simp [sum_range_succ]
    ring
  have h (i : ℕ) (hi : i < 3) := phiExpansion_sum_mul_pow hφ ha hi
  simp only [hsum] at h
  refine ⟨?_, ?_, ?_⟩
  · simpa using h 0 (by norm_num)
  · simpa using h 1 (by norm_num)
  · simpa using h 2 (by norm_num)

example : coefficientValuation 3 (C 3 * X + C 9) = 1 := by
  have h1 : ((1 : ℕ) : WithTop ℕ) ≤ coefficientValuation 3 (C 3 * X + C 9) := by
    rw [le_coefficientValuation_iff (by norm_num)]
    intro i
    rcases i with _ | _ | i <;> simp
  have h2 : ¬ ((2 : ℕ) : WithTop ℕ) ≤ coefficientValuation 3 (C 3 * X + C 9) := by
    rw [le_coefficientValuation_iff (by norm_num)]
    intro h
    have := h 1
    norm_num [coeff_C] at this
  generalize coefficientValuation 3 (C 3 * X + C 9) = v at h1 h2
  induction v using WithTop.recTopCoe with
  | top => simp at h2
  | coe v =>
    have h1' : 1 ≤ v := WithTop.coe_le_coe.1 h1
    have h2' : ¬ 2 ≤ v := fun h ↦ h2 (WithTop.coe_le_coe.2 h)
    obtain rfl : v = 1 := by omega
    rfl

example (p : ℕ) : coefficientValuation p (X ^ 2) = 0 := by
  simp [coefficientValuation, support_X_pow]

end TauCeti.Computational
