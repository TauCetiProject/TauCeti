/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.Polynomial.DegreeLT

/-!
# The expansion of a polynomial in powers of a monic polynomial

Let `h` be a monic polynomial of positive degree over a commutative ring. Every polynomial `f` is
a unique finite sum `∑ aᵢ hⁱ` with `deg aᵢ < deg h`, the analogue of the expansion of a natural
number in a base. The `i`-th digit `aᵢ` is the remainder modulo `h` of the quotient of `f` by `hⁱ`.

The digits detect composition: `f = g ∘ h` holds exactly when every digit `aᵢ` is the constant
`gᵢ`. So the digits decide whether `f` is a polynomial in `h`, and they compute the outer
polynomial `g`.

## Main definitions

* `Polynomial.adicDigit h f i`: the `i`-th digit `(f /ₘ h ^ i) %ₘ h` of `f` with respect to `h`.

## Main results

* `Polynomial.Monic.sum_adicDigit_mul_pow`: `f` is the sum of its digits times the powers
  of `h`.
* `Polynomial.Monic.degree_adicDigit_lt`, `Polynomial.Monic.natDegree_adicDigit_lt`: the digits
  have degree less than that of `h`.
* `Polynomial.Monic.adicDigit_eq_zero_of_lt`: the digits beyond `deg f / deg h` vanish.
* `Polynomial.Monic.adicDigit_sum_mul_pow`: the digits of `∑ aᵢ hⁱ` with `deg aᵢ < deg h` are
  the `aᵢ`.
* `Polynomial.Monic.eq_comp_iff_adicDigit_eq`: `f = g ∘ h` exactly when the digits of `f` are the
  coefficients of `g`.
* `Polynomial.adicDigit_X`: the digits of `f` with respect to `X` are the coefficients of `f`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University
  Press, 2013, §20.1 and Exercise 20.3, pp. 576 and 581.
* J. Guàrdia, J. Montes and E. Nart, *Newton polygons of higher order in algebraic number
  theory*, arXiv:0807.2620v2, §1.2, Definition 1.6, p. 7.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/Decomposition.lean`, is a prior formalization of the digits and of the
  criterion for `f = g ∘ h`. The proofs here are independent of it.
-/

public section

namespace Polynomial

open Finset

section Ring

variable {R : Type*} [Ring R]

/-- The `i`-th **digit** of `f` in its expansion in powers of `h`: the remainder modulo `h` of the
quotient of `f` by `h ^ i`. It is meaningful for monic `h`; the divisions are
`Polynomial.divByMonic` and `Polynomial.modByMonic`. -/
noncomputable def adicDigit (h f : R[X]) (i : ℕ) : R[X] :=
  (f /ₘ h ^ i) %ₘ h

theorem adicDigit_def (h f : R[X]) (i : ℕ) : adicDigit h f i = (f /ₘ h ^ i) %ₘ h :=
  (rfl)

/-- Every digit of `0` is `0`. -/
@[simp]
theorem adicDigit_zero_poly (h : R[X]) (i : ℕ) : adicDigit h 0 i = 0 := by
  simp [adicDigit_def]

/-- The digit of index `0` is the remainder modulo `h`. -/
@[simp]
theorem adicDigit_zero (h f : R[X]) : adicDigit h f 0 = f %ₘ h := by
  rw [adicDigit_def, pow_zero, divByMonic_one]

/-- The digits with respect to a monic `h` have degree less than that of `h`. -/
theorem Monic.degree_adicDigit_lt [Nontrivial R] {h : R[X]} (hh : h.Monic) (f : R[X]) (i : ℕ) :
    (adicDigit h f i).degree < h.degree :=
  degree_modByMonic_lt _ hh

/-- The digits with respect to a monic `h` of positive degree have `natDegree` less than that
of `h`. -/
theorem Monic.natDegree_adicDigit_lt {h : R[X]} (hh : h.Monic) (hdeg : 0 < h.natDegree) (f : R[X])
    (i : ℕ) : (adicDigit h f i).natDegree < h.natDegree :=
  natDegree_modByMonic_lt _ hh fun h1 ↦ by simp [h1] at hdeg

end Ring

section CommRing

variable {R : Type*} [CommRing R] {h : R[X]}

/-- The digits of index `i + 1` of `f` are the digits of index `i` of the quotient of `f`
by `h`. -/
theorem Monic.adicDigit_succ (hh : h.Monic) (f : R[X]) (i : ℕ) :
    adicDigit h f (i + 1) = adicDigit h (f /ₘ h) i := by
  rw [adicDigit_def, adicDigit_def, divByMonic_divByMonic hh, pow_succ']

/-- The expansion of `f` in powers of `h` up to `h ^ n`, with the quotient of `f` by `h ^ n`
as remaining term. -/
theorem Monic.sum_adicDigit_mul_pow_add (hh : h.Monic) (f : R[X]) (n : ℕ) :
    ∑ i ∈ range n, adicDigit h f i * h ^ i + h ^ n * (f /ₘ h ^ n) = f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, adicDigit_def, pow_succ, ← divByMonic_divByMonic (hh.pow n)]
    linear_combination ih + h ^ n * modByMonic_add_div (f /ₘ h ^ n) h

/-- **The expansion in powers of `h`**: a polynomial is the sum of its digits times the powers
of `h`. -/
theorem Monic.sum_adicDigit_mul_pow (hh : h.Monic) (hdeg : 0 < h.natDegree) {f : R[X]} {n : ℕ}
    (hn : f.natDegree / h.natDegree < n) : ∑ i ∈ range n, adicDigit h f i * h ^ i = f := by
  conv_rhs => rw [← hh.sum_adicDigit_mul_pow_add f n,
    hh.divByMonic_pow_eq_zero_of_div_lt hdeg hn, mul_zero, add_zero]

/-- The digits of `f` with respect to a monic `h` vanish beyond the index
`f.natDegree / h.natDegree`. -/
theorem Monic.adicDigit_eq_zero_of_lt (hh : h.Monic) {f : R[X]} {i : ℕ}
    (hi : f.natDegree / h.natDegree < i) : adicDigit h f i = 0 := by
  rcases Nat.eq_zero_or_pos h.natDegree with hdeg | hdeg
  · simp [adicDigit_def, eq_one_of_monic_natDegree_zero hh hdeg]
  · rw [adicDigit_def, hh.divByMonic_pow_eq_zero_of_div_lt hdeg hi, zero_modByMonic]

/-- **Uniqueness of the expansion in powers of `h`**: if the `aᵢ` have degree less than that
of `h`, then they are the digits of `∑ aᵢ hⁱ`. -/
theorem Monic.adicDigit_sum_mul_pow (hh : h.Monic) {a : ℕ → R[X]} {n : ℕ}
    (ha : ∀ i < n, (a i).degree < h.degree) (i : ℕ) :
    adicDigit h (∑ j ∈ range n, a j * h ^ j) i = if i < n then a i else 0 := by
  nontriviality R
  set f := ∑ j ∈ range n, a j * h ^ j with hf
  have hexp : f /ₘ h ^ n * h ^ n + ∑ j : Fin n, adicDigit h f j * h ^ (j : ℕ) =
      0 * h ^ n + ∑ j : Fin n, a j * h ^ (j : ℕ) := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ adicDigit h f j * h ^ j),
      Fin.sum_univ_eq_sum_range (fun j ↦ a j * h ^ j), ← hf]
    linear_combination hh.sum_adicDigit_mul_pow_add f n
  obtain ⟨hquo, hdigit⟩ := quo_mul_pow_add_sum_rem_mul_pow_unique hh
    (fun j ↦ hh.degree_adicDigit_lt f j) (fun j ↦ ha j j.is_lt) hexp
  split_ifs with hi
  · exact congrFun hdigit ⟨i, hi⟩
  · rw [adicDigit_def, ← Nat.add_sub_of_le (not_lt.1 hi), pow_add,
      ← divByMonic_divByMonic (hh.pow n), hquo, zero_divByMonic, zero_modByMonic]

/-- A polynomial is determined by its digits with respect to a monic `h` of positive degree. -/
theorem Monic.eq_of_adicDigit_eq (hh : h.Monic) (hdeg : 0 < h.natDegree) {f g : R[X]}
    (hfg : ∀ i, adicDigit h f i = adicDigit h g i) : f = g := by
  have hf := hh.sum_adicDigit_mul_pow hdeg
    (Nat.lt_succ_of_le (Nat.le_add_right (f.natDegree / h.natDegree) (g.natDegree / h.natDegree)))
  have hg := hh.sum_adicDigit_mul_pow hdeg
    (Nat.lt_succ_of_le (Nat.le_add_left (g.natDegree / h.natDegree) (f.natDegree / h.natDegree)))
  simp only [hfg] at hf
  exact hf.symm.trans hg

/-- The digits of the composite `g ∘ h` are the coefficients of `g`. -/
theorem Monic.adicDigit_comp (hh : h.Monic) (hdeg : 0 < h.natDegree) (g : R[X]) (i : ℕ) :
    adicDigit h (g.comp h) i = C (g.coeff i) := by
  rw [Polynomial.comp, eval₂_eq_sum_range, hh.adicDigit_sum_mul_pow
    fun j _ ↦ degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.1 hdeg)]
  split_ifs with hi
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), C_0]

/-- The digits of `f` with respect to `X` are the constant polynomials `C (f.coeff i)`. -/
@[simp]
theorem adicDigit_X (f : R[X]) (i : ℕ) : adicDigit X f i = C (f.coeff i) := by
  nontriviality R
  simpa using monic_X.adicDigit_comp (by simp) f i

/-- **Digits detect composition**: for `h` monic of positive degree, `f = g ∘ h` holds exactly when
the digits of `f` with respect to `h` are the coefficients of `g`. -/
theorem Monic.eq_comp_iff_adicDigit_eq (hh : h.Monic) (hdeg : 0 < h.natDegree) (f g : R[X]) :
    f = g.comp h ↔ ∀ i, adicDigit h f i = C (g.coeff i) := by
  refine ⟨?_, fun H ↦ hh.eq_of_adicDigit_eq hdeg fun i ↦ ?_⟩
  · rintro rfl
    exact hh.adicDigit_comp hdeg g
  · rw [H, hh.adicDigit_comp hdeg]

end CommRing

end Polynomial
