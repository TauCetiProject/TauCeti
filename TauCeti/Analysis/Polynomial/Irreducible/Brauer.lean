/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.ContinuousLog.Rouche
import TauCeti.Analysis.Polynomial.Irreducible.Complex
import TauCeti.Order.Interval.Finite

/-!
# Brauer's irreducibility criterion

Let `n ≥ 1` and let `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1` be integers. Then the polynomial
`f = xⁿ - c₁xⁿ⁻¹ - c₂xⁿ⁻² - ⋯ - cₙ` has exactly one complex root, counted with multiplicity, in
`|z| ≥ 1`, and `f` is irreducible in `ℤ[X]`.

For `n = 1` the polynomial is `x - c₁`. For `n = m + 1 ≥ 2`, write
`(x - 1) f = x^{m+2} - (1 + c₁) x^{m+1} + ∑ (cᵢ - c_{i+1}) x^{m+1-i} + c_{m+1}`. On a circle
`|z| = R` with `1 < R ≤ 3/2` the term `-(1 + c₁) x^{m+1}` dominates the others, since
`R^{m+2} + (c₁ - c_{m+1}) Rᵐ + c_{m+1} < (1 + c₁) R^{m+1}`; by Rouché's theorem `(x - 1) f` has
`m + 1` roots in `|z| < R`, so `f` has `m` of them. Choosing `R` below the norms of all roots of
`f` outside the closed unit disc, `f` has `m` roots in `|z| ≤ 1`. Finally `f` has no root on the
unit circle. At such a root `w`, let `T` be the sum of the coefficient-difference terms and the
constant. Then `‖T‖ ≤ c₁` by telescoping, and `w + T / w^{m+1} = 1 + c₁`. Taking real parts gives
`Re w ≥ 1` and hence `w = 1`, while `f(1) = 1 - c₁ - ⋯ - c_{m+1} < 0`. So exactly one root lies
in `|z| ≥ 1`, and irreducibility follows from
`Polynomial.Monic.irreducible_of_card_filter_complex_roots_one_le_norm_eq_one`, since
`f(0) = -cₙ ≠ 0`.

## Main results

* `TauCeti.card_outer_roots_brauer`: exactly one complex root of `f` lies in `|z| ≥ 1`.
* `TauCeti.irreducible_of_brauer`: Brauer's criterion.

## References

* Adapted from B. Braams, [lean-POLY](https://github.com/bjbraams/lean-POLY),
  `POLY/Irreducibility/DominantCoefficient.lean`.
* V. V. Prasolov, *Polynomials*, Springer (2004), §2.2.2, Theorem 2.2.6, p. 57 (there for
  `n ≥ 2`, with the root count obtained from an expansion in `R - 1` and without the argument on
  the unit circle).
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The value of `xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ` at `w ∈ ℂ`. -/
private theorem eval_brauer (n : ℕ) (c : ℕ → ℤ) (w : ℂ) :
    ((X ^ n - ∑ i ∈ Icc 1 n, C (c i) * X ^ (n - i) : ℤ[X]).map (Int.castRingHom ℂ)).eval w =
      w ^ n - ∑ i ∈ Icc 1 n, (c i : ℂ) * w ^ (n - i) := by
  simp [Polynomial.map_sub, Polynomial.map_sum, eval_finsetSum]

/-- The value of `x^{m+1} - c₁x^m - ⋯ - c_{m+1}` at `w`, with the sum indexed by `j = i - 1`. -/
private theorem eval_brauer_range (m : ℕ) (c : ℕ → ℤ) (w : ℂ) :
    ((X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
      (Int.castRingHom ℂ)).eval w =
      w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j) := by
  rw [eval_brauer, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [add_comm 1 j, Nat.add_sub_add_right])

/-- **Brauer's identity**: for `n = m + 1`,
`(w - 1)(wⁿ - c₁wⁿ⁻¹ - ⋯ - cₙ) = wⁿ⁺¹ - (1 + c₁)wⁿ + ∑_{i=1}^{n-1} (cᵢ - c_{i+1}) wⁿ⁻ⁱ + cₙ`,
with the sums indexed by `j = i - 1`. -/
private theorem sub_one_mul_brauer_range (c : ℕ → ℤ) (w : ℂ) (m : ℕ) :
    (w - 1) * (w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j)) =
      w ^ (m + 2) - (1 + c 1) * w ^ (m + 1) +
        (∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) + c (m + 1)) := by
  have htel := sum_range_sub' (fun j => (c (j + 1) : ℂ) * w ^ (m + 1 - j)) m
  have hsum : (w - 1) * (∑ j ∈ range m, (c (j + 1) : ℂ) * w ^ (m - j)) +
      ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) =
      (c 1 : ℂ) * w ^ (m + 1) - c (m + 1) * w := by
    rw [mul_sum, ← sum_add_distrib]
    simp only [Nat.sub_zero, Nat.add_sub_cancel_left, pow_one, Nat.zero_add] at htel
    refine Eq.trans (sum_congr rfl fun j hj => ?_) htel
    rw [Nat.add_sub_add_right, Nat.sub_add_comm (mem_range.mp hj).le, pow_succ, Int.cast_sub]
    ring
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  linear_combination -hsum

/-- For `c₁ ≥ ⋯ ≥ c_{m+1} ≥ 0` and `‖w‖ ≥ 1`,
`‖∑_{i=1}^{m} (cᵢ - c_{i+1}) w^{m+1-i} + c_{m+1}‖ ≤ (c₁ - c_{m+1}) ‖w‖ᵐ + c_{m+1}`. -/
private theorem norm_brauerTail_le {m : ℕ} {c : ℕ → ℤ} (hc : AntitoneOn c (Set.Icc 1 (m + 1)))
    (hcn : 0 ≤ c (m + 1)) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) + c (m + 1)‖ ≤
      ((c 1 - c (m + 1) : ℤ) : ℝ) * ‖w‖ ^ m + c (m + 1) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (by
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast hcn)]))
  have hnn (j : ℕ) (hj : j < m) : (0 : ℝ) ≤ ((c (j + 1) - c (j + 2) : ℤ) : ℝ) := by
    have := hc (a := j + 1) (b := j + 2) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega)
    exact_mod_cast sub_nonneg.mpr this
  have htel : ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℝ) = ((c 1 - c (m + 1) : ℤ) : ℝ) := by
    push_cast
    exact sum_range_sub' (fun j => (c (j + 1) : ℝ)) m
  rw [← htel, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [mem_range] at hj
  rw [norm_mul, norm_pow, Complex.norm_intCast, abs_of_nonneg (hnn j hj)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega)) (hnn j hj)

/-- Under Brauer's hypothesis with `n = m + 1 ≥ 2`, `xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ` has no root on the
unit circle: at such a root `w`, Brauer's identity gives `Re w ≥ 1`, so `w = 1`, while the value
at `1` is `1 - c₁ - ⋯ - cₙ < 0`. -/
private theorem brauer_ne_zero_of_norm_eq_one {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 (m + 1))) (hcn : 1 ≤ c (m + 1)) {w : ℂ} (hw : ‖w‖ = 1) :
    w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j) ≠ 0 := by
  intro h0
  have hid := sub_one_mul_brauer_range c w m
  rw [h0, mul_zero] at hid
  set T := ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) + c (m + 1)
  have hT : ‖T‖ ≤ c 1 := by
    simpa [T, hw, Int.cast_sub] using norm_brauerTail_le hc (zero_le_one.trans hcn) hw.ge
  have hwm : w ^ (m + 1) ≠ 0 := pow_ne_zero _ (by rintro rfl; simp at hw)
  -- `T / w^{m+1} = 1 + c₁ - w`, whose real part is at most `‖T‖ ≤ c₁`
  have hsplit : T / w ^ (m + 1) = 1 + c 1 - w := by
    rw [div_eq_iff hwm]
    linear_combination -hid
  have hTre : (T / w ^ (m + 1)).re ≤ c 1 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_div, norm_pow, hw, one_pow, div_one]
    exact hT
  rw [hsplit] at hTre
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.intCast_re] at hTre
  -- so `w = 1`
  have hre : w.re = 1 := le_antisymm (hw ▸ Complex.re_le_norm w) (by linarith)
  have hw1 : w = 1 := by
    exact Complex.ext hre (Complex.abs_re_eq_norm.mp (by rw [hre, hw, abs_one]))
  subst hw1
  simp only [one_pow, mul_one] at h0
  have hsum : (m + 1 : ℤ) ≤ ∑ j ∈ range (m + 1), c (j + 1) := by
    have := card_nsmul_le_sum (range (m + 1)) (fun j => c (j + 1)) 1 fun j hj => by
      rw [mem_range] at hj
      exact hcn.trans (hc ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ (by omega))
    simpa using this
  have : (1 : ℂ) = ((∑ j ∈ range (m + 1), c (j + 1) : ℤ) : ℂ) := by
    push_cast
    linear_combination h0
  have h' : (1 : ℤ) = ∑ j ∈ range (m + 1), c (j + 1) := by exact_mod_cast this
  omega

/-- The estimate behind Brauer's criterion on the circle of radius `R ∈ (1, 3/2]`: for
`a ≥ b ≥ 1` and `m ≥ 1`, `R^{m+2} + (a - b) Rᵐ + b < (1 + a) R^{m+1}`. -/
private theorem brauer_ineq {m : ℕ} (hm : 1 ≤ m) {a b R : ℝ} (hb : 1 ≤ b) (hab : b ≤ a)
    (hR : 1 < R) (hR' : R ≤ 3 / 2) :
    R ^ (m + 2) + (a - b) * R ^ m + b < (1 + a) * R ^ (m + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hQ : 1 ≤ R ^ k := one_le_pow₀ hR.le
  have hpos : 0 < (R - 1) * (a * R + b - R ^ 2) := mul_pos (by linarith) (by nlinarith)
  have : (1 + a) * R ^ (k + 1 + 1) - (R ^ (k + 1 + 2) + (a - b) * R ^ (k + 1) + b) =
      R ^ k * ((R - 1) * (a * R + b - R ^ 2)) + b * (R ^ k - 1) := by ring
  nlinarith [mul_pos (by linarith : (0 : ℝ) < R ^ k) hpos]

/-- The terms `c₁xᵐ + ⋯ + c_{m+1}` have degree at most `m`. -/
private theorem natDegree_brauerSum_lt (m : ℕ) (c : ℕ → ℤ) :
    (∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).natDegree <
      (X ^ (m + 1) : ℤ[X]).natDegree := by
  rw [natDegree_X_pow]
  apply Nat.lt_succ_of_le
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [mem_Icc] at hi
  omega

/-- The Brauer polynomial `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` is monic. -/
private theorem monic_brauer (m : ℕ) (c : ℕ → ℤ) :
    (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).Monic :=
  monic_X_pow_sub (by simpa only [degree_X_pow] using degree_lt_degree (natDegree_brauerSum_lt m c))

/-- The Brauer polynomial `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` has degree `m + 1`. -/
private theorem natDegree_brauer (m : ℕ) (c : ℕ → ℤ) :
    (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).natDegree = m + 1 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt (natDegree_brauerSum_lt m c), natDegree_X_pow]

/-- **Brauer's root count on a circle**: for `m ≥ 1`, `c₁ ≥ ⋯ ≥ c_{m+1} ≥ 1` and
`1 < R ≤ 3/2`, the polynomial `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` has exactly `m` roots in `‖z‖ < R`.
By Rouché's theorem, `(x - 1)` times it has as many roots there as `-(1 + c₁) x^{m+1}`. -/
private theorem countP_brauer_roots {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 (m + 1))) (hcn : 1 ≤ c (m + 1)) {R : ℝ} (hR : 1 < R)
    (hR' : R ≤ 3 / 2) :
    ((X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
      (Int.castRingHom ℂ)).roots.countP (fun z => ‖z‖ < R) = m := by
  set P := (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
    (Int.castRingHom ℂ)
  have hP : P ≠ 0 := ((monic_brauer m c).map _).ne_zero
  have hc1 : c (m + 1) ≤ c 1 := hc ⟨le_rfl, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)
  have ha : (1 + c 1 : ℂ) ≠ 0 := by exact_mod_cast (by omega : (0 : ℤ) < 1 + c 1).ne'
  have hF : (X - C 1) * P ≠ 0 := mul_ne_zero (X_sub_C_ne_zero 1) hP
  have hcount := ((X - C 1) * P).countP_roots_dist_lt_eq_of_norm_sub_lt_add
    (q := C (-(1 + c 1 : ℂ)) * X ^ (m + 1)) (c := 0) (r := R) fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    simp only [P, eval_mul, eval_sub, eval_X, eval_C, eval_pow, eval_brauer_range,
      sub_one_mul_brauer_range]
    have hG' : ‖-(1 + c 1 : ℂ) * w ^ (m + 1)‖ = (1 + c 1 : ℝ) * R ^ (m + 1) := by
      rw [norm_mul, norm_neg, norm_pow, hw, ← Int.cast_one (R := ℂ), ← Int.cast_add,
        Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ 1 + c 1)),
        Int.cast_add, Int.cast_one]
    have hbound := norm_brauerTail_le hc (zero_le_one.trans hcn) (w := w) (hw.symm ▸ hR.le)
    rw [hw, Int.cast_sub] at hbound
    have hineq := brauer_ineq hm (a := c 1) (b := c (m + 1)) (R := R) (by exact_mod_cast hcn)
      (by exact_mod_cast hc1) hR hR'
    set T := ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) + c (m + 1)
    have hcancel : w ^ (m + 2) - (1 + c 1 : ℂ) * w ^ (m + 1) + T -
        -(1 + c 1 : ℂ) * w ^ (m + 1) = w ^ (m + 2) + T := by ring
    rw [hcancel]
    calc _ ≤ ‖w ^ (m + 2)‖ + ‖T‖ := norm_add_le _ _
      _ ≤ R ^ (m + 2) + (c 1 - c (m + 1)) * R ^ m + c (m + 1) := by
        rw [norm_pow, hw, add_assoc]
        exact add_le_add le_rfl hbound
      _ < ‖-(1 + c 1 : ℂ) * w ^ (m + 1)‖ := hG' ▸ hineq
      _ ≤ _ := le_add_of_nonneg_left (norm_nonneg _)
  simp only [dist_zero_right] at hcount
  rw [roots_C_mul_X_pow (neg_ne_zero.mpr ha), roots_mul hF, roots_X_sub_C,
    Multiset.countP_add, Multiset.countP_nsmul] at hcount
  simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, hR,
    zero_lt_one.trans hR] at hcount ⊢
  omega

/-- The case `n = m + 1 ≥ 2` of `TauCeti.card_outer_roots_brauer`. -/
private theorem card_outer_roots_brauer_succ {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 (m + 1))) (hcn : 1 ≤ c (m + 1)) :
    (((X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
      (Int.castRingHom ℂ)).roots.filter fun z => 1 ≤ ‖z‖).card = 1 := by
  set P := (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).map
    (Int.castRingHom ℂ)
  have hP : P ≠ 0 := ((monic_brauer m c).map _).ne_zero
  have hcircle (z : ℂ) (hz : z ∈ P.roots) : ‖z‖ ≠ 1 := fun h => by
    have := (mem_roots hP).mp hz
    rw [IsRoot.def, eval_brauer_range] at this
    exact brauer_ne_zero_of_norm_eq_one hm hc hcn h this
  have hfin := P.roots.toFinset.finite_toSet.image (fun z => ‖z‖)
  obtain ⟨r, hr, hmin⟩ := exists_lt_forall_le_of_finite_inter_Ioo
    (by norm_num : (1 : ℝ) < 3 / 2) (hfin.inter_of_left _)
  let R := min r (3 / 2)
  have hR1 : 1 < R := lt_min hr (by norm_num)
  have hR2 : R ≤ 3 / 2 := min_le_right _ _
  -- no root lies in `1 ≤ ‖z‖ < R`
  have heq : P.roots.countP (fun z => ‖z‖ < R) = P.roots.countP (fun z => ‖z‖ < 1) := by
    refine Multiset.countP_congr rfl fun z hz => ?_
    simp only [eq_iff_iff]
    refine ⟨fun h => ?_, fun h => h.trans hR1⟩
    by_contra! h'
    exact h.not_ge ((min_le_left _ _).trans (hmin ‖z‖ ⟨z, Multiset.mem_toFinset.mpr hz, rfl⟩
      (lt_of_le_of_ne h' (hcircle z hz).symm)))
  have hcard : Multiset.card P.roots = m + 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, (monic_brauer m c).natDegree_map,
      natDegree_brauer]
  have := Multiset.card_eq_countP_add_countP (fun z : ℂ => ‖z‖ < 1) P.roots
  rw [← heq, countP_brauer_roots hm hc hcn hR1 hR2, hcard, Multiset.countP_eq_card_filter] at this
  simp only [not_lt] at this
  omega

/-- **Brauer's root location**: for `n ≥ 1` and integers `c₁ ≥ ⋯ ≥ cₙ ≥ 1`, the polynomial
`xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ` has exactly one complex root, counted with multiplicity, in `|z| ≥ 1`. -/
theorem card_outer_roots_brauer {n : ℕ} (hn : 0 < n) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 n)) (hcn : 1 ≤ c n) :
    (((X ^ n - ∑ i ∈ Finset.Icc 1 n, C (c i) * X ^ (n - i) : ℤ[X]).map
      (Int.castRingHom ℂ)).roots.filter fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- for `n = 1` the polynomial is `x - c₁`, with the root `c₁ ≥ 1`
    have hc1 : (1 : ℝ) ≤ ‖((c 1 : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
      exact_mod_cast hcn.trans (le_abs_self _)
    have hlinear : ((X ^ (0 + 1) - ∑ i ∈ Finset.Icc 1 (0 + 1),
        C (c i) * X ^ (0 + 1 - i) : ℤ[X]).map (Int.castRingHom ℂ)) =
        X - C ((c 1 : ℤ) : ℂ) := by simp
    rw [hlinear, roots_X_sub_C]
    simp only [Multiset.filter_singleton, ite_eq_left hc1, Multiset.card_singleton]
  · exact card_outer_roots_brauer_succ hm hc hcn

/-- **Brauer's criterion**: for `n ≥ 1` and integers `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1`, the polynomial
`xⁿ - c₁xⁿ⁻¹ - c₂xⁿ⁻² - ⋯ - cₙ` is irreducible. -/
theorem irreducible_of_brauer {n : ℕ} (hn : 0 < n) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 n)) (hcn : 1 ≤ c n) :
    Irreducible (X ^ n - ∑ i ∈ Finset.Icc 1 n, C (c i) * X ^ (n - i) : ℤ[X]) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine (monic_brauer m c).irreducible_of_card_filter_complex_roots_one_le_norm_eq_one ?_
    (card_outer_roots_brauer hn hc hcn)
  rw [coeff_sub, coeff_X_pow, finsetSum_coeff, sum_eq_single (m + 1)]
  · simp only [↓reduceIte, Nat.sub_self, coeff_C_mul_X_pow]
    omega
  · intro i hi hne
    rw [mem_Icc] at hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro h
    exact absurd (mem_Icc.mpr ⟨by omega, le_rfl⟩) h

end TauCeti
