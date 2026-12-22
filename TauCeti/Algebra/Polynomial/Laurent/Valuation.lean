/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Valuation.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Valuations of Laurent polynomials at infinity

Let `w` be a valuation of `R[T;T⁻¹]` which is trivial on the nonzero constants and satisfies
`1 < w T`; for instance, the restriction of the valuation at infinity of a field of rational
functions. Then `w p = w T ^ d` for a Laurent polynomial `p ≠ 0` with largest exponent `d`. So
`w p ≤ w T ^ m` if and only if no exponent of `p` is larger than `m`. In particular the Laurent
polynomials with `w p ≤ 1` are the polynomials in `T⁻¹`, and those among them that are fixed by
`T ↦ T⁻¹` are the constants.

## Main results

* `LaurentPolynomial.valuation_le_zpow_iff`, `LaurentPolynomial.valuation_lt_zpow_iff`: the Laurent
  polynomials of valuation at most, or less than, `w T ^ m`.
* `LaurentPolynomial.eq_C_of_invert_eq_of_valuation_le_one`: a Laurent polynomial of valuation at
  most `1` fixed by inversion is constant.
-/

public section

namespace LaurentPolynomial

section Ring

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
  {w : Valuation R[T;T⁻¹] Γ₀}

/-- A valuation of Laurent polynomials sends `T n` to the `n`-th power of the value of `T`. -/
theorem valuation_T (w : Valuation R[T;T⁻¹] Γ₀) (n : ℤ) : w (T n) = w (T 1) ^ n := by
  have hnat (n : ℕ) : w (T n) = w (T 1) ^ n := by rw [← map_pow, T_pow, mul_one]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [hnat, zpow_natCast]
  · rw [zpow_neg, zpow_natCast, ← hnat]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← map_mul, ← T_add, neg_add_cancel, T_zero, map_one]

/-- If `w` is trivial on nonzero constants and `1 < w T`, then the value of a Laurent polynomial is
the largest value of its monomials. -/
private theorem valuation_eq_zpow (hC : ∀ r : R, r ≠ 0 → w (C r) = 1) (hT : 1 < w (T 1))
    {p : R[T;T⁻¹]} {d : ℤ} (hd : p.coeff d ≠ 0) (hp : ∀ n, d < n → p.coeff n = 0) :
    w p = w (T 1) ^ d := by
  classical
  have hterm (n : ℤ) (hn : p.coeff n ≠ 0) : w (C (p.coeff n) * T n) = w (T 1) ^ n := by
    rw [map_mul, hC _ hn, one_mul, valuation_T]
  have hsum : p = ∑ n ∈ p.coeff.support, C (p.coeff n) * T n := by
    simp_rw [← single_eq_C_mul_T]
    exact (AddMonoidAlgebra.sum_coeff_single p).symm
  have hds : d ∈ p.coeff.support := Finsupp.mem_support_iff.2 hd
  conv_lhs => rw [hsum]
  rw [w.map_sum_eq_of_lt hds, hterm d hd]
  intro n hn
  obtain ⟨hn, hnd⟩ := Finset.mem_sdiff.1 hn
  have hn0 := Finsupp.mem_support_iff.1 hn
  rw [hterm n hn0, hterm d hd]
  refine zpow_lt_zpow_right₀ hT (lt_of_le_of_ne ?_ (by simpa using hnd))
  by_contra h
  exact hn0 (hp n (not_le.1 h))

private theorem exists_forall_lt_coeff_eq_zero {p : R[T;T⁻¹]} (hp : p ≠ 0) :
    ∃ d, p.coeff d ≠ 0 ∧ ∀ n, d < n → p.coeff n = 0 := by
  have hne : p.coeff.support.Nonempty := by
    obtain ⟨n, hn⟩ : ∃ n, p.coeff n ≠ 0 := by
      by_contra! h
      exact hp (LaurentPolynomial.ext h)
    exact ⟨n, Finsupp.mem_support_iff.2 hn⟩
  refine ⟨p.coeff.support.max' hne, Finsupp.mem_support_iff.1 (Finset.max'_mem _ hne),
    fun n hn ↦ ?_⟩
  by_contra h
  exact hn.not_ge (Finset.le_max' _ n (Finsupp.mem_support_iff.2 h))

/-- Let `w` be trivial on nonzero constants, with `1 < w T`. Then `w p ≤ w T ^ m` if and only if no
exponent of `p` is larger than `m`. -/
theorem valuation_le_zpow_iff (hC : ∀ r : R, r ≠ 0 → w (C r) = 1) (hT : 1 < w (T 1))
    {p : R[T;T⁻¹]} {m : ℤ} : w p ≤ w (T 1) ^ m ↔ ∀ n, m < n → p.coeff n = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨d, hd, hdmax⟩ := exists_forall_lt_coeff_eq_zero hp
  rw [valuation_eq_zpow hC hT hd hdmax, zpow_le_zpow_iff_right₀ hT]
  exact ⟨fun h n hn ↦ hdmax n (h.trans_lt hn), fun h ↦ not_lt.1 fun hm ↦ hd (h d hm)⟩

/-- Let `w` be trivial on nonzero constants, with `1 < w T`. Then `w p < w T ^ m` if and only if all
exponents of `p` are smaller than `m`. -/
theorem valuation_lt_zpow_iff (hC : ∀ r : R, r ≠ 0 → w (C r) = 1) (hT : 1 < w (T 1))
    {p : R[T;T⁻¹]} {m : ℤ} : w p < w (T 1) ^ m ↔ ∀ n, m ≤ n → p.coeff n = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using zpow_pos (zero_lt_one.trans hT) m
  obtain ⟨d, hd, hdmax⟩ := exists_forall_lt_coeff_eq_zero hp
  rw [valuation_eq_zpow hC hT hd hdmax, zpow_lt_zpow_iff_right₀ hT]
  exact ⟨fun h n hn ↦ hdmax n (h.trans_le hn), fun h ↦ not_le.1 fun hm ↦ hd (h d hm)⟩

end Ring

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
  {w : Valuation R[T;T⁻¹] Γ₀}

/-- Let `w` be trivial on nonzero constants, with `1 < w T`. A Laurent polynomial `p` with `w p ≤ 1`
that is fixed by inversion is constant. -/
theorem eq_C_of_invert_eq_of_valuation_le_one (hC : ∀ r : R, r ≠ 0 → w (C r) = 1)
    (hT : 1 < w (T 1)) {p : R[T;T⁻¹]} (hp : invert p = p) (hw : w p ≤ 1) :
    p = C (p.coeff 0) := by
  have h := (valuation_le_zpow_iff hC hT (m := 0)).1 (by simpa using hw)
  ext n
  rw [C_apply]
  split_ifs with hn
  · rw [hn]
  · rcases lt_or_gt_of_ne hn with hn | hn
    · rw [← hp, invert_apply, h _ (by omega)]
    · exact h n hn

end LaurentPolynomial
