/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Zonal.Fischer
public import TauCeti.Geometry.Euclidean.SphericalCode.Basic

/-!
# The linear programming bound for spherical codes

A polynomial with nonnegative zonal coefficients, a strictly positive degree-zero
coefficient, and nonpositive values on the allowed inner products of distinct points bounds
the size of every spherical code. This is the linear programming bound of Delsarte, Goethals
and Seidel, *Spherical codes and designs* (1977).
See also Henry Cohn, *Packing, coding, and ground states*, Lecture 4, Theorem 4.1.

For a code attaining the bound, `IsSphericalCode.eval_eq_zero_of_card_eq` shows that
the inner products of distinct points are roots of the polynomial. In each positive degree
with positive coefficient in the expansion, the zonal sum over the code vanishes at every
unit vector, even one outside the code. More generally,
`eval_eq_zero_of_offDiag_nonpos_of_card_eq` only requires nonpositivity at the inner
products of distinct points of the given set of unit vectors.

For expansions of the form `(t + 1) g(t)² (t - 1 / 2)` and codes with bound at most
`1 / 2`, `IsSphericalCode.card_le_of_zonalPolynomial_factorization` and
`IsSphericalCode.eval_eq_zero_of_zonalPolynomial_factorization_of_card_eq` specialize the bound
and its equality case, respectively.
-/

public section

open Finset Polynomial
open scoped InnerProductSpace

namespace TauCeti

variable {n d : ℕ} {s : ℝ} {c : ℕ → ℝ} {h : ℝ[X]}
  {S : Finset (EuclideanSpace ℝ (Fin n))}

/-- **Delsarte–Goethals–Seidel linear programming bound.** If `h` has nonnegative
zonal coefficients with positive degree-zero coefficient and is nonpositive on `[-1, s]`,
a spherical code with bound `s` has at most `h(1) / c 0` points. -/
theorem IsSphericalCode.card_le_eval_one_div (hS : IsSphericalCode S s)
    (hh : h = ∑ k ∈ range (d + 1), C (c k) * zonalPolynomial n k)
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k) (hc0 : 0 < c 0)
    (hneg : ∀ t ∈ Set.Icc (-1 : ℝ) s, h.eval t ≤ 0) :
    (S.card : ℝ) ≤ h.eval 1 / c 0 := by
  rw [le_div_iff₀ hc0]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero, zero_mul, hh, eval_finsetSum, eval_mul, eval_C,
      zonalPolynomial_eval_one, mul_one]
    refine sum_nonneg fun k hk ↦ ?_
    rcases k.eq_zero_or_pos with rfl | hk0
    · exact hc0.le
    · exact hc k hk0 (Nat.le_of_lt_succ (mem_range.mp hk))
  have hle := (le_sum_sum_eval_of_zonalPolynomial (fun _ ↦ hS.norm_eq_one) hh
    hc).trans (hS.sum_sum_inner_le (f := fun t ↦ h.eval t) hneg)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hne.card_pos : (0 : ℝ) < S.card)
  linear_combination hle

/-- Let `S` be a finite set of unit vectors and let `h` have a zonal expansion through
degree `d` with nonnegative coefficients in positive degrees. Suppose `h` is nonpositive
at the inner products of distinct points of `S`. If `S` has `h(1) / c 0` points, then
`h` vanishes at all these inner products and the zonal sum at every unit axis vanishes
in each degree `1 ≤ k ≤ d` with `c k > 0`. -/
theorem eval_eq_zero_of_offDiag_nonpos_of_card_eq (hunit : ∀ x ∈ S, ‖x‖ = 1)
    (hh : h = ∑ k ∈ range (d + 1), C (c k) * zonalPolynomial n k)
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k)
    (hneg : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → h.eval ⟪x, y⟫_ℝ ≤ 0)
    (hcard : (S.card : ℝ) = h.eval 1 / c 0) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → h.eval ⟪x, y⟫_ℝ = 0) ∧
      ∀ k, 1 ≤ k → k ≤ d → 0 < c k → ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 →
        ∑ y ∈ S, (zonalPolynomial n k).eval ⟪z, y⟫_ℝ = 0 := by
  -- The diagonal contribution cancels the degree-zero term.
  have hdiag : ∑ p ∈ S.diag, h.eval ⟪p.1, p.2⟫_ℝ = c 0 * (S.card : ℝ) ^ 2 := by
    rw [sum_diag, sum_eq_card_nsmul (b := h.eval 1) (fun x hx ↦ by simp [hunit x hx]),
      nsmul_eq_mul]
    by_cases hc0 : c 0 = 0
    · simp [hcard, hc0]
    · rw [hcard]
      field_simp
  have heq := sum_sum_eval_eq_of_zonalPolynomial (S := S) hh
  have hsub : S.diag ⊆ S ×ˢ S := by grind
  rw [← sum_product', ← sum_sdiff hsub, product_sdiff_diag, hdiag, add_left_inj] at heq
  -- The remaining sums have opposite signs, so both vanish term by term.
  have hoff (p) (hp : p ∈ S.offDiag) : h.eval ⟪p.1, p.2⟫_ℝ ≤ 0 := by
    obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hp
    exact hneg _ hx _ hy hxy
  have hdeg := mul_sum_sum_zonalPolynomial_nonneg hunit hc
  have hzero := le_antisymm (sum_nonpos hoff) ((sum_nonneg hdeg).trans_eq heq.symm)
  constructor
  · exact fun x hx y hy hxy ↦ (sum_eq_zero_iff_of_nonpos hoff).mp hzero (x, y)
      (mem_offDiag.mpr ⟨hx, hy, hxy⟩)
  · intro k hk hkd hck z hz
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
    have hj := (sum_eq_zero_iff_of_nonneg hdeg).mp (heq.symm.trans hzero) j
      (mem_range.mpr (Nat.add_one_le_iff.mp hkd))
    exact sum_zonalPolynomial_eq_zero_of_sum_sum_eq_zero hunit
      ((mul_eq_zero_iff_left hck.ne').mp hj) hz

/-- **Equality in the linear programming bound.** Let `h` have a zonal expansion through
degree `d` with coefficients `c k` nonnegative for `1 ≤ k ≤ d`, and suppose `h ≤ 0` on
`[-1, s]`. If a spherical code with bound `s` has `h(1) / c 0` points, then `h` vanishes
at all inner products of distinct code points. In every degree `1 ≤ k ≤ d` with `c k > 0`,
the zonal sum over the code vanishes at every unit axis. The equality statement requires
no sign assumption on `c 0`. -/
theorem IsSphericalCode.eval_eq_zero_of_card_eq (hS : IsSphericalCode S s)
    (hh : h = ∑ k ∈ range (d + 1), C (c k) * zonalPolynomial n k)
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k)
    (hneg : ∀ t ∈ Set.Icc (-1 : ℝ) s, h.eval t ≤ 0)
    (hcard : (S.card : ℝ) = h.eval 1 / c 0) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → h.eval ⟪x, y⟫_ℝ = 0) ∧
      ∀ k, 1 ≤ k → k ≤ d → 0 < c k → ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 →
        ∑ y ∈ S, (zonalPolynomial n k).eval ⟪z, y⟫_ℝ = 0 :=
  eval_eq_zero_of_offDiag_nonpos_of_card_eq (fun _ ↦ hS.norm_eq_one) hh hc
    (fun _ hx _ hy hxy ↦ hneg _ (hS.inner_mem_Icc hx hy hxy)) hcard

private theorem exists_polynomial_of_zonalPolynomial_factorization {g : ℝ → ℝ}
    (hs : s ≤ 1 / 2)
    (hf : ∀ t, ∑ k ∈ range (d + 1), c k * (zonalPolynomial n k).eval t =
      (t + 1) * (g t) ^ 2 * (t - 1 / 2)) :
    ∃ h : ℝ[X], h = ∑ k ∈ range (d + 1), C (c k) * zonalPolynomial n k ∧
      (∀ t, h.eval t = (t + 1) * (g t) ^ 2 * (t - 1 / 2)) ∧
      (∀ t ∈ Set.Icc (-1 : ℝ) s, h.eval t ≤ 0) ∧ h.eval 1 = (g 1) ^ 2 := by
  let h := ∑ k ∈ range (d + 1), C (c k) * zonalPolynomial n k
  have he (t : ℝ) : h.eval t = (t + 1) * (g t) ^ 2 * (t - 1 / 2) := by
    simp [h, eval_finsetSum, hf]
  have hneg (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) s) : h.eval t ≤ 0 := by
    rw [he]
    have : 0 ≤ t + 1 := neg_le_iff_add_nonneg.mp ht.1
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (ht.2.trans hs))
  refine ⟨h, rfl, he, hneg, ?_⟩
  rw [he]
  ring

/-- For a code with bound at most `1 / 2`, a zonal expansion of
`(t + 1) g(t)² (t - 1 / 2)` with nonnegative coefficients and positive constant
zonal coefficient `c 0` bounds the size of the code by `g(1)² / c 0`. -/
theorem IsSphericalCode.card_le_of_zonalPolynomial_factorization {g : ℝ → ℝ}
    (hS : IsSphericalCode S s) (hs : s ≤ 1 / 2)
    (hf : ∀ t, ∑ k ∈ range (d + 1), c k * (zonalPolynomial n k).eval t =
      (t + 1) * (g t) ^ 2 * (t - 1 / 2))
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k) (hc0 : 0 < c 0) :
    (S.card : ℝ) ≤ (g 1) ^ 2 / c 0 := by
  obtain ⟨h, hh, -, hneg, h1⟩ := exists_polynomial_of_zonalPolynomial_factorization hs hf
  rw [← h1]
  exact hS.card_le_eval_one_div hh hc hc0 hneg

/-- Suppose `(t + 1) g(t)² (t - 1 / 2)` has a zonal expansion through degree `d` with
nonnegative coefficients in positive degrees. If a spherical code with bound at most
`1 / 2` has `g(1)² / c 0` points, this product vanishes at every inner product of distinct
points. In each degree `1 ≤ k ≤ d` with `c k > 0`, the zonal sum vanishes at every unit axis. -/
theorem IsSphericalCode.eval_eq_zero_of_zonalPolynomial_factorization_of_card_eq {g : ℝ → ℝ}
    (hS : IsSphericalCode S s) (hs : s ≤ 1 / 2)
    (hf : ∀ t, ∑ k ∈ range (d + 1), c k * (zonalPolynomial n k).eval t =
      (t + 1) * (g t) ^ 2 * (t - 1 / 2))
    (hc : ∀ k, 0 < k → k ≤ d → 0 ≤ c k)
    (hcard : (S.card : ℝ) = (g 1) ^ 2 / c 0) :
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (⟪x, y⟫_ℝ + 1) * (g ⟪x, y⟫_ℝ) ^ 2 * (⟪x, y⟫_ℝ - 1 / 2) = 0) ∧
      ∀ k, 1 ≤ k → k ≤ d → 0 < c k → ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ = 1 →
        ∑ y ∈ S, (zonalPolynomial n k).eval ⟪z, y⟫_ℝ = 0 := by
  obtain ⟨h, hh, he, hneg, h1⟩ := exists_polynomial_of_zonalPolynomial_factorization hs hf
  rw [← h1] at hcard
  simpa only [he] using hS.eval_eq_zero_of_card_eq hh hc hneg hcard

end TauCeti
