/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Ring.GeomSum

/-!
# The order of a polynomial

The order of `f` is the least positive `e` for which `f ∣ X ^ e - 1`, or zero if none exists.
The exponents with this divisibility property are exactly the multiples of the order, so
orders commute with least common multiples.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., 1997, pp. 84–88. Here a factor of
  `X` forces order zero over nontrivial rings, whereas their definition removes factors of `X`.
-/

public section

namespace Polynomial

/-- The least positive `e` such that `f` divides `X ^ e - 1`, or zero if no such `e` exists. -/
noncomputable def order {R : Type*} [Ring R] (f : R[X]) : ℕ :=
  sInf {e : ℕ | 0 < e ∧ f ∣ X ^ e - 1}

/-- The defining least-exponent formula for polynomial order. -/
theorem order_def {R : Type*} [Ring R] (f : R[X]) :
    f.order = sInf {e : ℕ | 0 < e ∧ f ∣ X ^ e - 1} := by rw [order]

/-- The exponents `n` for which `f` divides `X ^ n - 1` are the multiples of its order.
When the order is zero, only the exponent zero satisfies this divisibility. -/
@[simp] theorem dvd_X_pow_sub_one_iff_order_dvd {R : Type*} [Ring R] (f : R[X]) (n : ℕ) :
    f ∣ X ^ n - 1 ↔ f.order ∣ n := by
  rw [order_def]
  set s := {e : ℕ | 0 < e ∧ f ∣ X ^ e - 1} with hs
  -- The set of positive exponents may be empty.
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rcases s.eq_empty_or_nonempty with h | h
  · simp only [h, Nat.sInf_empty, zero_dvd_iff, hn.ne', iff_false]
    intro hd
    have hn_mem : n ∈ s := by simpa only [hs, Set.mem_ofPred_eq] using And.intro hn hd
    exact Set.notMem_empty n (h ▸ hn_mem)
  obtain ⟨hm, hd⟩ := Nat.sInf_mem h
  refine ⟨fun hfn ↦ Nat.dvd_iff_mod_eq_zero.mpr ?_, fun d ↦ hd.trans (dvd_pow_sub_one_of_dvd d)⟩
  by_contra hr
  apply (Nat.mod_lt n hm).not_ge
  apply Nat.sInf_le (s := s)
  refine ⟨Nat.pos_of_ne_zero hr, ?_⟩
  have hd' := dvd_mul_of_dvd_left
    (hd.trans (pow_one_sub_dvd_pow_mul_sub_one X _ (n / sInf s))) (X ^ (n % sInf s))
  rw [sub_mul, ← pow_add, Nat.div_add_mod, one_mul] at hd'
  simpa only [sub_sub_sub_cancel_left] using dvd_sub hfn hd'

/-- Taking polynomial orders commutes with least common multiples. -/
theorem order_lcm {R : Type*} [CommRing R] [GCDMonoid R[X]] (f g : R[X]) :
    (lcm f g).order = Nat.lcm f.order g.order := by
  apply Nat.dvd_right_iff_eq.mp
  intro n
  rw [← dvd_X_pow_sub_one_iff_order_dvd, lcm_dvd_iff, Nat.lcm_dvd_iff,
    dvd_X_pow_sub_one_iff_order_dvd, dvd_X_pow_sub_one_iff_order_dvd]

/-- Over a nontrivial ring a polynomial with zero constant coefficient has order zero. -/
theorem order_eq_zero_of_coeff_zero {R : Type*} [Ring R] [Nontrivial R] {f : R[X]}
    (h : f.coeff 0 = 0) : f.order = 0 := by
  by_contra hn
  have hd := (dvd_X_pow_sub_one_iff_order_dvd f f.order).mpr dvd_rfl
  have hc := map_dvd (constantCoeff : R[X] →+* R) hd
  simp [constantCoeff_apply, h, Ne.symm hn] at hc

end Polynomial
