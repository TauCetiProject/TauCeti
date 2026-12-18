/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import TauCeti.Analysis.Complex.ContinuousLog.Rouche
import TauCeti.Analysis.Polynomial.Irreducible.Complex
import TauCeti.Order.Interval.Finite

/-!
# Brauer's irreducibility criterion

Let `n ≥ 1` and let `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1` be integers. Then the polynomial
`f = xⁿ - c₁xⁿ⁻¹ - c₂xⁿ⁻² - ⋯ - cₙ` has exactly one complex root, counted with multiplicity, in
`|z| ≥ 1`, and `f` is irreducible in `ℤ[X]`.

The root location holds for real coefficients under the weaker hypotheses
`c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 0` and `c₁ ≥ 1`. If `cₙ = 0` then `f` is `x` times the polynomial for
`c₁, …, cₙ₋₁`, and the root `0` it gains does not count; so assume `cₙ > 0`.

For `n = 1` the polynomial is `x - c₁`. For `n = m + 1 ≥ 2`, write
`(x - 1) f = x^{m+2} - (1 + c₁) x^{m+1} + ∑ (cᵢ - c_{i+1}) x^{m+1-i} + c_{m+1}`. On a circle
`|z| = R` with `1 < R` and `R(R - 1) < c_{m+1}` the term `-(1 + c₁) x^{m+1}` dominates the
others, since `R^{m+2} + (c₁ - c_{m+1}) Rᵐ + c_{m+1} < (1 + c₁) R^{m+1}`; by Rouché's theorem
`(x - 1) f` has `m + 1` roots in `|z| < R`, so `f` has `m` of them. Choosing `R` below the norms
of all roots of `f` outside the closed unit disc, `f` has `m` roots in `|z| ≤ 1`. Finally `f` has
no root on the unit circle. At such a root `w`, let `T` be the sum of the coefficient-difference
terms and the constant. Then `‖T‖ ≤ c₁` by telescoping, and `w + T / w^{m+1} = 1 + c₁`. Taking
real parts gives `Re w ≥ 1` and hence `w = 1`, while `f(1) = 1 - c₁ - ⋯ - c_{m+1} < 0`. So
exactly one root lies in `|z| ≥ 1`, and for integer coefficients irreducibility follows from
`Polynomial.Monic.irreducible_of_card_filter_complex_roots_one_le_norm_eq_one`, since
`f(0) = -cₙ ≠ 0`.

## Main results

* `TauCeti.card_outer_roots_brauer`: for real `c₁ ≥ ⋯ ≥ cₙ ≥ 0` with `c₁ ≥ 1`, exactly one
  complex root of `f` lies in `|z| ≥ 1`.
* `TauCeti.irreducible_of_brauer`: Brauer's criterion.

## References

* A. Brauer, *On algebraic equations with all but one root in the interior of the unit circle*,
  Math. Nachr. 4 (1951), 250–257.
* Adapted from B. Braams, [lean-POLY](https://github.com/bjbraams/lean-POLY),
  `POLY/Irreducibility/DominantCoefficient.lean`.
* V. V. Prasolov, *Polynomials*, Springer (2004), §2.2.2, Theorem 2.2.6, p. 57 (there for
  `n ≥ 2`, with the root count obtained from an expansion in `R - 1` and without the argument on
  the unit circle).
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The value of `x^{m+1} - c₁x^m - ⋯ - c_{m+1}` at `w`, with the sum indexed by `j = i - 1`. -/
private theorem eval_brauer_range (m : ℕ) (c : ℕ → ℝ) (w : ℂ) :
    (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i : ℂ) * X ^ (m + 1 - i)).eval w =
      w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp [eval_finsetSum, add_comm 1]

/-- **Brauer's identity**: for `n = m + 1`,
`(w - 1)(wⁿ - c₁wⁿ⁻¹ - ⋯ - cₙ) = wⁿ⁺¹ - (1 + c₁)wⁿ + ∑_{i=1}^{n-1} (cᵢ - c_{i+1}) wⁿ⁻ⁱ + cₙ`,
with the sums indexed by `j = i - 1`. -/
private theorem sub_one_mul_brauer_range (c : ℕ → ℝ) (w : ℂ) (m : ℕ) :
    (w - 1) * (w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j)) =
      w ^ (m + 2) - (1 + c 1) * w ^ (m + 1) +
        (∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℝ) : ℂ) * w ^ (m - j) + c (m + 1)) := by
  have htel := sum_range_sub' (fun j => (c (j + 1) : ℂ) * w ^ (m + 1 - j)) m
  have hsum : (w - 1) * (∑ j ∈ range m, (c (j + 1) : ℂ) * w ^ (m - j)) +
      ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℝ) : ℂ) * w ^ (m - j) =
      (c 1 : ℂ) * w ^ (m + 1) - c (m + 1) * w := by
    rw [mul_sum, ← sum_add_distrib]
    simp only [Nat.sub_zero, Nat.add_sub_cancel_left, pow_one, Nat.zero_add] at htel
    refine Eq.trans (sum_congr rfl fun j hj => ?_) htel
    rw [Nat.add_sub_add_right, Nat.sub_add_comm (mem_range.mp hj).le, pow_succ,
      Complex.ofReal_sub]
    ring
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  linear_combination -hsum

/-- For `c₁ ≥ ⋯ ≥ c_{m+1} ≥ 0` and `‖w‖ ≥ 1`,
`‖∑_{i=1}^{m} (cᵢ - c_{i+1}) w^{m+1-i} + c_{m+1}‖ ≤ (c₁ - c_{m+1}) ‖w‖ᵐ + c_{m+1}`. -/
private theorem norm_brauerTail_le {m : ℕ} {c : ℕ → ℝ} (hc : AntitoneOn c (Set.Icc 1 (m + 1)))
    (hcn : 0 ≤ c (m + 1)) {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ‖∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℝ) : ℂ) * w ^ (m - j) + c (m + 1)‖ ≤
      (c 1 - c (m + 1)) * ‖w‖ ^ m + c (m + 1) := by
  refine (norm_add_le _ _).trans (add_le_add ?_ (Complex.norm_of_nonneg hcn).le)
  have hnn (j : ℕ) (hj : j < m) : 0 ≤ c (j + 1) - c (j + 2) :=
    sub_nonneg.mpr (hc ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by omega))
  have htel : ∑ j ∈ range m, (c (j + 1) - c (j + 2)) = c 1 - c (m + 1) :=
    sum_range_sub' (fun j => c (j + 1)) m
  rw [← htel, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [mem_range] at hj
  rw [norm_mul, norm_pow, Complex.norm_of_nonneg (hnn j hj)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (by omega)) (hnn j hj)

/-- Under Brauer's hypothesis with `n = m + 1 ≥ 2`, `c₁ ≥ 1` and `cₙ > 0`,
`xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ` has no root on the unit circle: at such a root `w`, Brauer's identity
gives `Re w ≥ 1`, so `w = 1`, while the value at `1` is `1 - c₁ - ⋯ - cₙ < 0`. -/
private theorem brauer_ne_zero_of_norm_eq_one {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℝ}
    (hc : AntitoneOn c (Set.Icc 1 (m + 1))) (hc1 : 1 ≤ c 1) (hcn : 0 < c (m + 1)) {w : ℂ}
    (hw : ‖w‖ = 1) :
    w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j) ≠ 0 := by
  intro h0
  have hid := sub_one_mul_brauer_range c w m
  rw [h0, mul_zero] at hid
  set T := ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℝ) : ℂ) * w ^ (m - j) + c (m + 1)
  have hT : ‖T‖ ≤ c 1 := by
    have := norm_brauerTail_le hc hcn.le hw.ge
    rwa [hw, one_pow, mul_one, sub_add_cancel] at this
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
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at hTre
  -- so `w = 1`
  have hre : w.re = 1 := le_antisymm (hw ▸ Complex.re_le_norm w) (by linarith)
  have hw1 : w = 1 := by
    exact Complex.ext hre (Complex.abs_re_eq_norm.mp (by rw [hre, hw, abs_one]))
  subst hw1
  simp only [one_pow, mul_one] at h0
  -- but `c₁ + ⋯ + c_{m+1} ≥ c₁ + c_{m+1} > 1`
  have hnn (j : ℕ) (hj : j ∈ range (m + 1)) : 0 ≤ c (j + 1) := by
    rw [mem_range] at hj
    exact hcn.le.trans (hc ⟨by omega, by omega⟩ ⟨by omega, le_rfl⟩ (by omega))
  have hsum : c 1 + c (m + 1) ≤ ∑ j ∈ range (m + 1), c (j + 1) :=
    add_le_sum (f := fun j => c (j + 1)) hnn (mem_range.mpr (Nat.zero_lt_succ m))
      (mem_range.mpr (Nat.lt_succ_self m)) (by omega)
  have h1 : ((∑ j ∈ range (m + 1), c (j + 1) : ℝ) : ℂ) = 1 := by
    push_cast
    linear_combination -h0
  have h1' : ∑ j ∈ range (m + 1), c (j + 1) = 1 := by exact_mod_cast h1
  linarith

/-- The estimate behind Brauer's criterion on the circle of radius `R`: for `a ≥ 1`, `m ≥ 1`,
`1 < R` and `R(R - 1) < b`, `R^{m+2} + (a - b) Rᵐ + b < (1 + a) R^{m+1}`. -/
private theorem brauer_ineq {m : ℕ} (hm : 1 ≤ m) {a b R : ℝ} (ha : 1 ≤ a) (hR : 1 < R)
    (hRb : R * (R - 1) < b) :
    R ^ (m + 2) + (a - b) * R ^ m + b < (1 + a) * R ^ (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show m ≠ 0 from Nat.ne_of_gt hm)
  have hQ : 1 ≤ R ^ k := one_le_pow₀ hR.le
  have hb : 0 ≤ b := by nlinarith
  have hq : 0 < a * R + b - R ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : (0 : ℝ) ≤ R)]
  have hpos : 0 < (R - 1) * (a * R + b - R ^ 2) := mul_pos (by linarith) hq
  have : (1 + a) * R ^ (k + 1 + 1) - (R ^ (k + 1 + 2) + (a - b) * R ^ (k + 1) + b) =
      R ^ k * ((R - 1) * (a * R + b - R ^ 2)) + b * (R ^ k - 1) := by ring
  nlinarith [mul_pos (by linarith : (0 : ℝ) < R ^ k) hpos, mul_nonneg hb (sub_nonneg.mpr hQ)]

/-- The Brauer polynomial is monic of degree `n`. -/
private theorem isMonicOfDegree_brauer {R : Type*} [Ring R] [Nontrivial R] (n : ℕ)
    (c : ℕ → R) :
    (X ^ n - ∑ i ∈ Icc 1 n, C (c i) * X ^ (n - i)).IsMonicOfDegree n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [isMonicOfDegree_zero_iff]
  apply (isMonicOfDegree_X_pow R n).sub
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans ?_) (by omega)
  rw [mem_Icc] at hi
  omega

/-- **Brauer's root count on a circle**: for `m ≥ 1`, real `c₁ ≥ ⋯ ≥ c_{m+1}` with `c₁ ≥ 1`,
and `1 < R` with `R(R - 1) < c_{m+1}`, the polynomial `x^{m+1} - c₁xᵐ - ⋯ - c_{m+1}` has exactly
`m` roots in `‖z‖ < R`. By Rouché's theorem, `(x - 1)` times it has as many roots there as
`-(1 + c₁) x^{m+1}`. -/
private theorem countP_brauer_roots {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℝ}
    (hc : AntitoneOn c (Set.Icc 1 (m + 1))) (hc1 : 1 ≤ c 1) {R : ℝ} (hR : 1 < R)
    (hRc : R * (R - 1) < c (m + 1)) :
    (X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i : ℂ) * X ^ (m + 1 - i)).roots.countP
      (fun z => ‖z‖ < R) = m := by
  set P := X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i : ℂ) * X ^ (m + 1 - i)
  have hPw (w : ℂ) : P.eval w =
      w ^ (m + 1) - ∑ j ∈ range (m + 1), (c (j + 1) : ℂ) * w ^ (m - j) :=
    eval_brauer_range m c w
  have hP : P ≠ 0 := (isMonicOfDegree_brauer (m + 1) _).ne_zero
  have hcn : 0 ≤ c (m + 1) := by nlinarith
  have ha : (1 + c 1 : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + c 1).ne'
  have hF : (X - C 1) * P ≠ 0 := mul_ne_zero (X_sub_C_ne_zero 1) hP
  have hcount := ((X - C 1) * P).countP_roots_dist_lt_eq_of_norm_sub_lt_add
    (q := C (-(1 + c 1 : ℂ)) * X ^ (m + 1)) (c := 0) (r := R) fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow, hPw, sub_one_mul_brauer_range]
    have hG' : ‖-(1 + c 1 : ℂ) * w ^ (m + 1)‖ = (1 + c 1) * R ^ (m + 1) := by
      rw [norm_mul, norm_neg, norm_pow, hw, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_of_nonneg (by linarith)]
    have hbound := norm_brauerTail_le hc hcn (w := w) (hw.symm ▸ hR.le)
    rw [hw] at hbound
    have hineq := brauer_ineq hm hc1 hR hRc
    set T := ∑ j ∈ range m, ((c (j + 1) - c (j + 2) : ℝ) : ℂ) * w ^ (m - j) + c (m + 1)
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

/-- The case `n = m + 1 ≥ 2`, `cₙ > 0` of `TauCeti.card_outer_roots_brauer`. -/
private theorem card_outer_roots_brauer_succ {m : ℕ} (hm : 1 ≤ m) {c : ℕ → ℝ}
    (hc : AntitoneOn c (Set.Icc 1 (m + 1))) (hc1 : 1 ≤ c 1) (hcn : 0 < c (m + 1)) :
    ((X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i : ℂ) * X ^ (m + 1 - i)).roots.filter
      fun z => 1 ≤ ‖z‖).card = 1 := by
  set P := X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i : ℂ) * X ^ (m + 1 - i)
  have hP : P.IsMonicOfDegree (m + 1) := isMonicOfDegree_brauer (m + 1) _
  have hcircle (z : ℂ) (hz : z ∈ P.roots) : ‖z‖ ≠ 1 := fun h => by
    have := (mem_roots hP.ne_zero).mp hz
    rw [IsRoot.def, eval_brauer_range] at this
    exact brauer_ne_zero_of_norm_eq_one hm hc hc1 hcn h this
  -- a radius `R₀ > 1` with `R₀ (R₀ - 1) < c_{m+1}`
  have ht : 0 < min (c (m + 1)) 1 := lt_min hcn one_pos
  have ht1 := min_le_left (c (m + 1)) 1
  have ht2 := min_le_right (c (m + 1)) 1
  set R₀ := 1 + min (c (m + 1)) 1 / 2 with hR₀def
  have hR₀ : 1 < R₀ := by rw [hR₀def]; linarith
  have hR₀c : R₀ * (R₀ - 1) < c (m + 1) := by rw [hR₀def]; nlinarith
  have hfin := P.roots.toFinset.finite_toSet.image (fun z => ‖z‖)
  obtain ⟨r, hr, hmin⟩ := exists_lt_forall_le_of_finite_inter_Ioo hR₀ (hfin.inter_of_left _)
  let R := min r R₀
  have hR1 : 1 < R := lt_min hr hR₀
  have hRc : R * (R - 1) < c (m + 1) :=
    (mul_le_mul (min_le_right _ _) (by linarith [min_le_right r R₀]) (by linarith)
      (by linarith)).trans_lt hR₀c
  -- no root lies in `1 ≤ ‖z‖ < R`
  have heq : P.roots.countP (fun z => ‖z‖ < R) = P.roots.countP (fun z => ‖z‖ < 1) := by
    refine Multiset.countP_congr rfl fun z hz => ?_
    simp only [eq_iff_iff]
    refine ⟨fun h => ?_, fun h => h.trans hR1⟩
    by_contra! h'
    exact h.not_ge ((min_le_left _ _).trans (hmin ‖z‖ ⟨z, Multiset.mem_toFinset.mpr hz, rfl⟩
      (lt_of_le_of_ne h' (hcircle z hz).symm)))
  have hcard : Multiset.card P.roots = m + 1 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hP.natDegree_eq]
  have := Multiset.card_eq_countP_add_countP (fun z : ℂ => ‖z‖ < 1) P.roots
  rw [← heq, countP_brauer_roots hm hc hc1 hR1 hRc, hcard, Multiset.countP_eq_card_filter] at this
  simp only [not_lt] at this
  omega

/-- **Brauer's root location** (Brauer, 1951; Prasolov, Theorem 2.2.6, p. 57): for `n ≥ 1` and
real numbers `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 0` with `c₁ ≥ 1`, the polynomial `xⁿ - c₁xⁿ⁻¹ - ⋯ - cₙ` has
exactly one complex root, counted with multiplicity, in `|z| ≥ 1`. The other `n - 1` roots lie
in the open unit disc. -/
theorem card_outer_roots_brauer {n : ℕ} (hn : 0 < n) {c : ℕ → ℝ}
    (hc : AntitoneOn c (Set.Icc 1 n)) (hc1 : 1 ≤ c 1) (hcn : 0 ≤ c n) :
    ((X ^ n - ∑ i ∈ Finset.Icc 1 n, C (c i : ℂ) * X ^ (n - i)).roots.filter
      fun z ↦ 1 ≤ ‖z‖).card = 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases hcn.lt_or_eq with hcn | hcn
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · -- for `n = 1` the polynomial is `x - c₁`, with the root `c₁ ≥ 1`
        have hlinear : (X ^ (0 + 1) - ∑ i ∈ Finset.Icc 1 (0 + 1),
            C (c i : ℂ) * X ^ (0 + 1 - i)) = X - C (c 1 : ℂ) := by simp
        rw [hlinear, roots_X_sub_C, Multiset.filter_singleton,
          ite_eq_left (by rwa [Complex.norm_of_nonneg (by linarith)]), Multiset.card_singleton]
      · exact card_outer_roots_brauer_succ hm hc hc1 hcn
    · -- for `cₙ = 0` the polynomial is `x` times the one for `c₁, …, cₙ₋₁`
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · rw [zero_add] at hcn
          linarith
        · exact hm
      have hX : X ^ (m + 1) - ∑ i ∈ Icc 1 (m + 1), C (c i : ℂ) * X ^ (m + 1 - i) =
          X * (X ^ m - ∑ i ∈ Icc 1 m, C (c i : ℂ) * X ^ (m - i)) := by
        rw [sum_Icc_succ_top (by omega), ← hcn, Complex.ofReal_zero, map_zero, zero_mul,
          add_zero, mul_sub, mul_sum, ← pow_succ']
        congr 1
        refine sum_congr rfl fun i hi => ?_
        rw [mem_Icc] at hi
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_comm hi.2]
      rw [hX, roots_mul (mul_ne_zero X_ne_zero (isMonicOfDegree_brauer m _).ne_zero), roots_X,
        Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton, ite_eq_right (by simp),
        Multiset.empty_eq_zero, Multiset.card_zero, zero_add]
      exact ih hm (hc.mono (Set.Icc_subset_Icc_right (by omega)))
        (hcn.le.trans (hc ⟨hm, by omega⟩ ⟨by omega, le_rfl⟩ (by omega)))

/-- **Brauer's criterion**: for `n ≥ 1` and integers `c₁ ≥ c₂ ≥ ⋯ ≥ cₙ ≥ 1`, the polynomial
`xⁿ - c₁xⁿ⁻¹ - c₂xⁿ⁻² - ⋯ - cₙ` is irreducible. -/
theorem irreducible_of_brauer {n : ℕ} (hn : 0 < n) {c : ℕ → ℤ}
    (hc : AntitoneOn c (Set.Icc 1 n)) (hcn : 1 ≤ c n) :
    Irreducible (X ^ n - ∑ i ∈ Finset.Icc 1 n, C (c i) * X ^ (n - i) : ℤ[X]) := by
  have hc1 : c n ≤ c 1 := hc ⟨le_rfl, hn⟩ ⟨hn, le_rfl⟩ hn
  have hcount := card_outer_roots_brauer hn (c := fun i ↦ (c i : ℝ))
    (fun i hi j hj hij ↦ Int.cast_le.2 (hc hi hj hij)) (by exact_mod_cast hcn.trans hc1)
    (by exact_mod_cast zero_le_one.trans hcn)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  have hmonic := (isMonicOfDegree_brauer (m + 1) c).monic
  refine hmonic.irreducible_of_card_filter_complex_roots_one_le_norm_eq_one ?_
    (by simpa [Polynomial.map_sub, Polynomial.map_sum] using hcount)
  rw [coeff_sub, coeff_X_pow, finsetSum_coeff, sum_eq_single (m + 1)]
  · simp only [↓reduceIte, Nat.sub_self, coeff_C_mul_X_pow]
    omega
  · intro i hi hne
    rw [mem_Icc] at hi
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  · intro h
    exact absurd (mem_Icc.mpr ⟨by omega, le_rfl⟩) h

end TauCeti
