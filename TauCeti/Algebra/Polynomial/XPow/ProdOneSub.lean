/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.XPow.Regular

/-!
# Products of the polynomials `1 - X ^ n`

For a multiset `s` of positive integers, the polynomial `∏_{a ∈ s} (1 - X ^ a)` determines `s`
over any commutative ring of characteristic zero: its first nonconstant coefficient sits in degree
`m = min s` and is `-#{a ∈ s : a = m}`, so `m` and its multiplicity can be read off, and cancelling
the factors `1 - X ^ m`, which are not zero divisors, recovers the rest of `s`. Equivalently, an
expression of a polynomial as a product of integer powers of the polynomials `1 - X ^ k`, `k ≥ 1`,
is unique, since such an equation can be cleared of denominators.

This is how the Poincaré polynomial of a finite Coxeter group, written as a product of
`q`-integers `(1 - X ^ d) / (1 - X)` in two ways, yields equalities of multisets of integers.

Characteristic zero is needed: over `ZMod p`, `(1 - X) ^ p = 1 - X ^ p`.

## Main results

* `Polynomial.coeff_prod_map_one_sub_X_pow_of_forall_le`: if every member of `s` is at least
  `m > 0`, the coefficient of `X ^ m` in `∏_{a ∈ s} (1 - X ^ a)` is `-#{a ∈ s : a = m}`.
* `Polynomial.prod_map_one_sub_X_pow_inj`: for multisets `s`, `t` of positive integers and `R` of
  characteristic zero, `∏_{a ∈ s} (1 - X ^ a) = ∏_{a ∈ t} (1 - X ^ a)` in `R[X]` if and only if
  `s = t`.

## References

* I. G. Macdonald, *The Poincaré series of a Coxeter group*, Math. Ann. **199** (1972), 161–174,
  p. 164, where the uniqueness is used to read the heights of roots off the degrees.
-/

public section

namespace Polynomial

variable {R : Type*} [CommRing R]

/-- If every member of `s` is at least `m > 0`, the coefficient of `X ^ m` in
`∏_{a ∈ s} (1 - X ^ a)` is minus the multiplicity of `m` in `s`: the factors `1 - X ^ a` with
`a > m` do not reach degree `m`. -/
theorem coeff_prod_map_one_sub_X_pow_of_forall_le {s : Multiset ℕ} {m : ℕ} (hm : 0 < m)
    (hs : ∀ a ∈ s, m ≤ a) :
    (s.map fun a ↦ (1 - X ^ a : R[X])).prod.coeff m = -(s.count m : R) := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one, hm.ne']
  | cons a s ih =>
    have hs' : ∀ b ∈ s, m ≤ b := fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
    have h0 : 0 ∉ s := fun h ↦ hm.not_ge (hs' 0 h)
    have hma : m ≤ a := hs a (Multiset.mem_cons_self a s)
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, coeff_sub, coeff_X_pow_mul',
      ih hs', Multiset.count_cons]
    rcases hma.eq_or_lt with rfl | hlt
    · have h1 : (s.map fun a ↦ (1 - X ^ a : R[X])).prod.coeff 0 = 1 := by
        rw [coeff_zero_multiset_prod, Multiset.map_map]
        exact Multiset.prod_eq_one fun x hx ↦ by
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hx
          simp [coeff_X_pow, (ne_of_mem_of_not_mem ha h0).symm]
      simp only [le_refl, ↓reduceIte, Nat.sub_self, h1, Nat.cast_add, Nat.cast_one]
      ring
    · simp [hlt.not_ge, hlt.ne]

/-- **Uniqueness of products of `1 - X ^ a`.** Over a commutative ring of characteristic zero,
multisets `s`, `t` of positive integers with `∏_{a ∈ s} (1 - X ^ a) = ∏_{a ∈ t} (1 - X ^ a)`
are equal. The positivity is needed, since `1 - X ^ 0 = 0`, and so is the characteristic: over
`ZMod p`, `(1 - X) ^ p = 1 - X ^ p`. -/
theorem prod_map_one_sub_X_pow_inj [CharZero R] {s t : Multiset ℕ} (hs : 0 ∉ s) (ht : 0 ∉ t) :
    (s.map fun a ↦ (1 - X ^ a : R[X])).prod = (t.map fun a ↦ (1 - X ^ a : R[X])).prod ↔
      s = t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  induction s using Multiset.strongInductionOn generalizing t with
  | ih s ih =>
  by_cases hst : s + t = 0
  · rw [add_eq_zero] at hst
    rw [hst.1, hst.2]
  -- The least member `m` of `s + t` occurs in `s` and `t` equally often, read off from the
  -- coefficient of `X ^ m`.
  have hex : ∃ m, m ∈ s + t := Multiset.exists_mem_of_ne_zero hst
  classical
  set m := Nat.find hex
  have hmin : ∀ a ∈ s + t, m ≤ a := fun a ha ↦ Nat.find_min' hex ha
  have hmem : m ∈ s + t := Nat.find_spec hex
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Multiset.mem_add] at hmem
    exact hmem.elim hs ht
  have hcount : s.count m = t.count m := by
    have := congrArg (fun p : R[X] ↦ p.coeff m) h
    rwa [coeff_prod_map_one_sub_X_pow_of_forall_le hm0
        (fun a ha ↦ hmin a (Multiset.mem_add.mpr (.inl ha))),
      coeff_prod_map_one_sub_X_pow_of_forall_le hm0
        (fun a ha ↦ hmin a (Multiset.mem_add.mpr (.inr ha))), neg_inj, Nat.cast_inj] at this
  have hms : m ∈ s := by
    rw [Multiset.mem_add] at hmem
    rcases hmem with hmem | hmem
    · exact hmem
    · rw [← Multiset.count_pos, hcount]
      exact Multiset.count_pos.mpr hmem
  have hmt : m ∈ t := by rw [← Multiset.count_pos, ← hcount]; exact Multiset.count_pos.mpr hms
  -- Cancel the common factor `1 - X ^ m`.
  rw [← Multiset.cons_erase hms, ← Multiset.cons_erase hmt] at h ⊢
  rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons] at h
  rw [ih (s.erase m) (Multiset.erase_lt.mpr hms) (fun h0 ↦ hs (Multiset.mem_of_mem_erase h0))
    (fun h0 ↦ ht (Multiset.mem_of_mem_erase h0)) ((isRegular_one_sub_X_pow hm0.ne').left h)]

end Polynomial
