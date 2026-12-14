/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.LinearCombination
import TauCeti.Analysis.Complex.ContinuousLog.Rouche
import TauCeti.Analysis.Polynomial.Irreducible.Complex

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
unit circle: at such a root `w` the identity gives `(1 + c₁) w^{m+1} = w^{m+2} + ⋯ + c_{m+1}`,
whose right side has norm at most `1 + c₁`; taking real parts after division by `w^{m+1}` forces
`w = 1`, while `f(1) = 1 - c₁ - ⋯ - c_{m+1} < 0`. So exactly one root lies in `|z| ≥ 1`, and
irreducibility follows from
`Polynomial.Monic.irreducible_of_card_filter_complex_roots_one_le_norm_eq_one`, since
`f(0) = -cₙ ≠ 0`.

## Main results

* `Polynomial.card_outer_roots_brauer`: exactly one complex root of `f` lies in `|z| ≥ 1`.
* `Polynomial.irreducible_of_brauer`: Brauer's criterion.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), §2.2.2, Theorem 2.2.6, p. 57 (there for
  `n ≥ 2`, with the root count obtained from an expansion in `R - 1` and without the argument on
  the unit circle).
-/

public section

open Finset

namespace Polynomial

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
  have h : Icc 1 (m + 1) = Ico 1 (m + 2) := by
    ext i
    simp only [mem_Icc, mem_Ico]
    omega
  rw [eval_brauer, h, sum_Ico_eq_sum_range, show m + 2 - 1 = m + 1 by omega]
  exact congrArg _ (sum_congr rfl fun j _ => by rw [add_comm 1 j, Nat.add_sub_add_right])

/-- **Brauer's identity**: for `n = m + 1`,
`(w - 1)(wⁿ - c₁wⁿ⁻¹ - ⋯ - cₙ) = wⁿ⁺¹ - (1 + c₁)wⁿ + ∑_{i=1}^{n-1} (cᵢ - c_{i+1}) wⁿ⁻ⁱ + cₙ`,
with the sums indexed by `j = i - 1`. -/
private theorem sub_one_mul_brauer_range (c : ℕ → ℤ) (w : ℂ) (m : ℕ) :
    (w - 1) * (w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j)) =
      w ^ (m + 2) - (1 + c 1) * w ^ (m + 1) +
        (∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) + c (m + 1)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have hS : ∑ j ∈ range (m + 2), (c (j + 1) : ℂ) * w ^ (m + 1 - j) =
        w * ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j) + c (m + 2) := by
      rw [sum_range_succ, mul_sum, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [Nat.sub_add_comm (by omega), pow_succ]
      ring
    have hT : ∑ j ∈ range (m + 1), ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m + 1 - j) =
        w * ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j) +
          ((c (m + 1) - c (m + 2) : ℤ) : ℂ) * w := by
      rw [sum_range_succ, mul_sum, Nat.add_sub_cancel_left, pow_one]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [Nat.sub_add_comm (by omega), pow_succ]
      ring
    rw [hS, hT, Int.cast_sub (c (m + 1)) (c (m + 2))]
    linear_combination w * ih

/-- For `c₁ ≥ ⋯ ≥ c_{m+1}` and `‖w‖ ≥ 1`,
`‖∑_{i=1}^{m} (cᵢ - c_{i+1}) w^{m+1-i}‖ ≤ (c₁ - c_{m+1}) ‖w‖ᵐ`. -/
private theorem norm_brauerTail_le {m : ℕ} {c : ℕ → ℤ} (hc : AntitoneOn c (Set.Icc 1 (m + 1)))
    {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j)‖ ≤
      ((c 1 - c (m + 1) : ℤ) : ℝ) * ‖w‖ ^ m := by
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
    have h1 := norm_brauerTail_le hc hw.ge
    rw [hw, one_pow, mul_one, Int.cast_sub] at h1
    have h2 := norm_add_le (∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j))
      (c (m + 1) : ℂ)
    rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (zero_le_one.trans hcn))] at h2
    linarith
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
    have hn := Complex.sq_norm w
    rw [hw, Complex.normSq_apply, hre] at hn
    exact Complex.ext hre (by simp only [Complex.one_im]; nlinarith [sq_nonneg w.im])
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
private theorem natDegree_brauerSum_le (m : ℕ) (c : ℕ → ℤ) :
    (∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).natDegree ≤ m := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans ?_
  rw [mem_Icc] at hi
  omega

/-- The Brauer polynomial `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` is monic. -/
private theorem monic_brauer (m : ℕ) (c : ℕ → ℤ) :
    (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).Monic :=
  monic_X_pow_sub ((degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
    (natDegree_brauerSum_le m c))).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)))

/-- The Brauer polynomial `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` has degree `m + 1`. -/
private theorem natDegree_brauer (m : ℕ) (c : ℕ → ℤ) :
    (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i) * X ^ (m + 1 - i) : ℤ[X]).natDegree = m + 1 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  exact (natDegree_brauerSum_le m c).trans_lt (Nat.lt_succ_self m)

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
  have hcount := countP_roots_dist_lt_eq_of_norm_sub_lt_add (p := (X - C 1) * P)
    (q := C (-(1 + c 1 : ℂ)) * X ^ (m + 1)) (c := 0) (r := R) fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    rw [eval_mul, eval_sub, eval_X, eval_C, eval_brauer_range, sub_one_mul_brauer_range,
      eval_mul, eval_C, eval_pow, eval_X]
    have hG' : ‖-(1 + c 1 : ℂ) * w ^ (m + 1)‖ = (1 + c 1 : ℝ) * R ^ (m + 1) := by
      rw [norm_mul, norm_neg, norm_pow, hw,
        show (1 + c 1 : ℂ) = ((1 + c 1 : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast,
        abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ 1 + c 1))]
      push_cast
      rfl
    have hbound := norm_brauerTail_le hc (w := w) (by rw [hw]; exact hR.le)
    rw [hw, Int.cast_sub] at hbound
    have hineq := brauer_ineq hm (a := c 1) (b := c (m + 1)) (R := R) (by exact_mod_cast hcn)
      (by exact_mod_cast hc1) hR hR'
    have hcnorm : ‖(c (m + 1) : ℂ)‖ = c (m + 1) := by
      rw [Complex.norm_intCast, abs_of_nonneg (by exact_mod_cast (zero_le_one.trans hcn))]
    set S := ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℤ) : ℂ) * w ^ (m - j)
    rw [show w ^ (m + 2) - (1 + c 1 : ℂ) * w ^ (m + 1) + (S + c (m + 1)) -
        -(1 + c 1 : ℂ) * w ^ (m + 1) = w ^ (m + 2) + S + c (m + 1) by ring]
    calc _ ≤ ‖w ^ (m + 2)‖ + ‖S‖ + ‖(c (m + 1) : ℂ)‖ := norm_add₃_le
      _ ≤ R ^ (m + 2) + (c 1 - c (m + 1)) * R ^ m + c (m + 1) := by
        rw [norm_pow, hw, hcnorm]
        linarith
      _ < ‖-(1 + c 1 : ℂ) * w ^ (m + 1)‖ := hG' ▸ hineq
      _ ≤ _ := le_add_of_nonneg_left (norm_nonneg _)
  simp only [dist_zero_right] at hcount
  rw [roots_C_mul_X_pow (neg_ne_zero.mpr ha), roots_mul hF, roots_X_sub_C,
    Multiset.countP_add, Multiset.countP_nsmul] at hcount
  have h0 : Multiset.countP (fun z : ℂ => ‖z‖ < R) {0} = 1 := by
    rw [← Multiset.cons_zero, Multiset.countP_cons_of_pos _ (by rw [norm_zero]; linarith),
      Multiset.countP_zero]
  have h1 : Multiset.countP (fun z : ℂ => ‖z‖ < R) {1} = 1 := by
    rw [← Multiset.cons_zero, Multiset.countP_cons_of_pos _ (by simpa using hR),
      Multiset.countP_zero]
  rw [h0, h1] at hcount
  omega

/-- For finitely many complex numbers there is `R ∈ (1, 3/2]` with no `z` in `1 < ‖z‖ < R`. -/
private theorem exists_radius (M : Multiset ℂ) :
    ∃ R : ℝ, 1 < R ∧ R ≤ 3 / 2 ∧ ∀ z ∈ M, 1 < ‖z‖ → R ≤ ‖z‖ := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨3 / 2, by norm_num, le_rfl, fun z hz => absurd hz (Multiset.notMem_zero z)⟩
  | cons a M ih =>
    obtain ⟨R, h1, h2, h3⟩ := ih
    by_cases ha : 1 < ‖a‖
    · refine ⟨min R ‖a‖, lt_min h1 ha, (min_le_left _ _).trans h2, fun z hz hz1 => ?_⟩
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h3 z hz hz1)
    · refine ⟨R, h1, h2, fun z hz hz1 => ?_⟩
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · exact absurd hz1 ha
      · exact h3 z hz hz1

/-- The case `n = m + 1 ≥ 2` of `Polynomial.card_outer_roots_brauer`. -/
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
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_radius P.roots
  -- no root lies in `1 ≤ ‖z‖ < R`
  have heq : P.roots.countP (fun z => ‖z‖ < R) = P.roots.countP (fun z => ‖z‖ < 1) := by
    refine Multiset.countP_congr rfl fun z hz => ?_
    simp only [eq_iff_iff]
    refine ⟨fun h => ?_, fun h => h.trans hR1⟩
    by_contra! h'
    have := hR3 z hz (lt_of_le_of_ne h' (hcircle z hz).symm)
    linarith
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
    rw [show ((X ^ (0 + 1) - ∑ i ∈ Finset.Icc 1 (0 + 1), C (c i) * X ^ (0 + 1 - i) : ℤ[X]).map
      (Int.castRingHom ℂ)) = X - C ((c 1 : ℤ) : ℂ) by simp, roots_X_sub_C,
      Multiset.filter_singleton, ite_eq_left_of_eq_true _ _ (eq_true hc1), Multiset.card_singleton]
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

end Polynomial
