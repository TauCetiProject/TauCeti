/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# The expansion of a polynomial in powers of a monic polynomial

Let `h` be a monic polynomial of positive degree over a ring. Every polynomial `f` has a unique
expansion `f = ∑ᵢ hⁱ fᵢ` with digits `fᵢ` of degree less than `deg h`, found by repeated division by
`h`. Over a commutative ring the digits are constant exactly when `f` is a polynomial in `h`.

## Main definitions

* `Polynomial.adicDigit h f i`: the `i`-th digit `(f /ₘ h ^ i) %ₘ h`.

## Main results

* `Polynomial.divByMonic_mul`: division by a product of monic polynomials is iterated division.
* `Polynomial.sum_pow_mul_adicDigit`: the expansion `f = ∑ᵢ hⁱ fᵢ`.
* `Polynomial.adicDigit_sum_pow_mul`: uniqueness of the digits.
* `Polynomial.eq_comp_iff_adicDigit_eq`: `f = g ∘ h` exactly when the `i`-th digit of `f` is the
  constant `gᵢ` for all `i`.

## References

* J. von zur Gathen and J. Gerhard, *Modern Computer Algebra*, 3rd ed., Cambridge University Press,
  2013, Algorithm 20.4, p. 582.

Adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), file
`POLY/Composition/Decomposition.lean`.
-/

public section

namespace Polynomial

section Ring

variable {R : Type*} [Ring R] {h : R[X]}

/-- The `i`-th digit `(f /ₘ h ^ i) %ₘ h` of the expansion of `f` in powers of a monic polynomial
`h`. -/
noncomputable def adicDigit (h f : R[X]) (i : ℕ) : R[X] :=
  (f /ₘ h ^ i) %ₘ h

theorem adicDigit_def (h f : R[X]) (i : ℕ) : adicDigit h f i = (f /ₘ h ^ i) %ₘ h :=
  (rfl)

/-- The `0`-th digit of `f` is the remainder of `f` modulo `h`. -/
@[simp]
theorem adicDigit_zero_right (h f : R[X]) : adicDigit h f 0 = f %ₘ h := by
  simp [adicDigit_def]

/-- All digits of the zero polynomial are zero. -/
@[simp]
theorem adicDigit_zero_left (h : R[X]) (i : ℕ) : adicDigit h 0 i = 0 := by
  simp [adicDigit_def]

/-- The digits have degree less than the degree of `h`. -/
theorem degree_adicDigit_lt [Nontrivial R] (hh : h.Monic) (f : R[X]) (i : ℕ) :
    (adicDigit h f i).degree < h.degree :=
  degree_modByMonic_lt _ hh

/-- Division by a product of monic polynomials is iterated division. -/
theorem divByMonic_mul (f : R[X]) {p q : R[X]} (hp : p.Monic) (hq : q.Monic) :
    f /ₘ (p * q) = f /ₘ p /ₘ q := by
  nontriviality R
  refine (div_modByMonic_unique _ (f %ₘ p + p * (f /ₘ p %ₘ q)) (hp.mul hq) ⟨?_, ?_⟩).1
  · rw [add_assoc, mul_assoc, ← mul_add, modByMonic_add_div, modByMonic_add_div]
  · have hq0 : 0 ≤ q.degree := zero_le_degree_iff.mpr hq.ne_zero
    rw [hp.degree_mul_comm, hp.degree_mul]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_modByMonic_lt f hp).trans_le (le_add_of_nonneg_left hq0)
    · rw [hp.degree_mul_comm, hp.degree_mul]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hp.ne_zero) (degree_modByMonic_lt _ hq)

/-- The digits of `f` after the `0`-th are the digits of `f /ₘ h`. -/
theorem adicDigit_succ (hh : h.Monic) (f : R[X]) (i : ℕ) :
    adicDigit h f (i + 1) = adicDigit h (f /ₘ h) i := by
  rw [adicDigit_def, pow_succ', divByMonic_mul f hh (hh.pow i), adicDigit_def]

/-- **The expansion in powers of `h`**: `f = ∑_{i < N} hⁱ fᵢ` with the digits `fᵢ` of `f`, for `h`
monic of positive degree and `N > deg f`. -/
theorem sum_pow_mul_adicDigit (hh : h.Monic) (hdeg : 0 < h.natDegree) {f : R[X]} {N : ℕ}
    (hN : f.natDegree < N) : ∑ i ∈ Finset.range N, h ^ i * adicDigit h f i = f := by
  induction N generalizing f with
  | zero => omega
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ', mul_assoc, ← Finset.mul_sum, adicDigit_succ hh, pow_zero, one_mul,
      adicDigit_zero_right]
    rcases eq_or_ne f.natDegree 0 with hf | hf
    · have h0 : f /ₘ h = 0 := by
        nontriviality R
        rw [divByMonic_eq_zero_iff hh]
        exact degree_lt_degree (by omega)
      simp [h0, modByMonic_eq_sub_mul_div]
    · rw [ih (by rw [natDegree_divByMonic f hh]; omega), add_comm, modByMonic_add_div]

/-- **Uniqueness of the digits**: if `f = ∑_{i < N} hⁱ dᵢ` with `deg dᵢ < deg h` for all `i`, then
the `i`-th digit of `f` is `dᵢ` for `i < N` and `0` for `i ≥ N`. -/
theorem adicDigit_sum_pow_mul (hh : h.Monic) {d : ℕ → R[X]} (hd : ∀ i, (d i).degree < h.degree)
    (N i : ℕ) : adicDigit h (∑ j ∈ Finset.range N, h ^ j * d j) i = if i < N then d i else 0 := by
  induction N generalizing d i with
  | zero => simp
  | succ N ih =>
    obtain ⟨hdiv, hmod⟩ := div_modByMonic_unique (f := ∑ j ∈ Finset.range (N + 1), h ^ j * d j)
      (∑ j ∈ Finset.range N, h ^ j * d (j + 1)) (d 0) hh ⟨by
        simp only [Finset.sum_range_succ', pow_succ', mul_assoc, ← Finset.mul_sum, pow_zero,
          one_mul, add_comm], hd 0⟩
    cases i with
    | zero => simp [hmod]
    | succ i => rw [adicDigit_succ hh, hdiv, ih (fun j ↦ hd (j + 1))]; simp

end Ring

section CommRing

variable {R : Type*} [CommRing R] {h : R[X]}

/-- The digits of `g ∘ h` in the expansion in powers of `h` are the coefficients of `g`. -/
theorem adicDigit_comp (hh : h.Monic) (hdeg : 0 < h.natDegree) (g : R[X]) (i : ℕ) :
    adicDigit h (g.comp h) i = C (g.coeff i) := by
  have hg : g.comp h = ∑ j ∈ Finset.range (g.natDegree + 1), h ^ j * C (g.coeff j) := by
    simp only [comp, eval₂_eq_sum_range, mul_comm]
  rw [hg, adicDigit_sum_pow_mul hh
    fun j ↦ degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hdeg)]
  split_ifs with hi
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), C_0]

/-- **Reading off the left component of a composite**: for `h` monic of positive degree,
`f = g ∘ h` exactly when the `i`-th digit of `f` in the expansion in powers of `h` is the constant
`gᵢ` for all `i`. -/
theorem eq_comp_iff_adicDigit_eq (hh : h.Monic) (hdeg : 0 < h.natDegree) (f g : R[X]) :
    f = g.comp h ↔ ∀ i, adicDigit h f i = C (g.coeff i) := by
  refine ⟨fun hf i ↦ hf ▸ adicDigit_comp hh hdeg g i, fun H ↦ ?_⟩
  have hf := sum_pow_mul_adicDigit hh hdeg
    (Nat.lt_succ_of_le (le_max_left f.natDegree g.natDegree))
  rw [comp, eval₂_eq_sum_range' C (Nat.lt_succ_of_le (le_max_right f.natDegree g.natDegree))]
  simpa only [H, mul_comm] using hf.symm

end CommRing

end Polynomial
