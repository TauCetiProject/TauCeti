/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Derivative
import TauCeti.Analysis.SpecialFunctions.Appell.GaussExpansion
import TauCeti.Analysis.SpecialFunctions.Gamma.Recurrence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Contiguous relations for the Appell series

For all complex parameters, including poles of the bottom Gamma factors, we prove
contiguous relations for `𝐅₁` and `𝐅₃` on `Complex.appellBidisc` and for `𝐅₂` on
`Complex.appellSimplex`. We apply the contiguous relations for the regularized Gauss series
to each row of the expansions in `TauCeti.Analysis.SpecialFunctions.Appell.GaussExpansion`.

## Main results

* `Complex.regularizedAppellF1Series_shift_c`, `Complex.regularizedAppellF1Series_shift_a`
  and their counterparts for `𝐅₂` and `𝐅₃` shift a bottom or top parameter by one.
* `Complex.regularizedAppellF1Series_shift_c_sub_a`,
  `Complex.regularizedAppellF2Series_shift_c_sub_b` and
  `Complex.regularizedAppellF3Series_shift_c_sub_b_sub_b'` raise `γ − α`, `γ − β` and
  `γ − β − β′` respectively in every term. This allows reduction to the parameter ranges
  of the Euler integrals.
* `Complex.mul_regularizedAppellF1Series_add_one_a`,
  `Complex.mul_regularizedAppellF1Series_add_one_b` and
  `Complex.regularizedAppellF1Series_sub_one_c` express the action of the Euler operators.

Gamma normalization gives the classical forms on the same domains. For `F₁` and `F₂`, raising
`γ − α` and `γ − β` respectively requires `γ ≠ 0`, and raising `γ′ − β′` in `F₂` requires
`γ′ ≠ 0`. The operator lowering `γ` in `F₁` requires `γ ≠ 1`.

## References

* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, in T. H. Koornwinder and
  J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Thm. 3.8.1 (Euler operators for `F_D`) and
  Remark 3.8.3 (contiguous relations), pp. 91–92.
-/

public section

open Polynomial
open scoped Nat

namespace Complex

/-! ### The first Appell series -/

/-- The contiguous relation in `γ` for `𝐅₁` on the bidisc. -/
theorem regularizedAppellF1Series_shift_c (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF1Series a b b' c x y =
      (c - a) * regularizedAppellF1Series a b b' (c + 1) x y +
        a * regularizedAppellF1Series (a + 1) b b' (c + 1) x y := by
  have hs := hasSum_regularizedAppellF1Series_fiber
  have ht := ((hs a b b' (c + 1) h).mul_left (c - a)).add
    ((hs (a + 1) b b' (c + 1) h).mul_left a)
  refine (hs a b b' c h).unique (ht.congr_fun fun n => ?_)
  rw [regularizedGaussHGFun_eq_sub_mul_add_mul (a + n) b (c + n) (mem_appellBidisc.1 h).1,
    add_right_comm c 1, add_right_comm a 1]
  linear_combination -(ascPochhammer ℂ n).eval b' / n ! * y ^ n *
    regularizedGaussHGFun (a + n + 1) b (c + n + 1) x * ascPochhammer_eval_succ n a

/-- The contiguous relation raising `α` in every term of `𝐅₁` on the bidisc. -/
theorem regularizedAppellF1Series_shift_a (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF1Series a b b' c x y =
      regularizedAppellF1Series (a + 1) b b' c x y -
        b * x * regularizedAppellF1Series (a + 1) (b + 1) b' (c + 1) x y -
        b' * y * regularizedAppellF1Series (a + 1) b (b' + 1) (c + 1) x y := by
  have hs := hasSum_regularizedAppellF1Series_fiber
  -- Shift the Gauss parameter in each row, leaving the weight (α + 1)ₙ unchanged.
  have ht : HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval (a + 1) *
      (ascPochhammer ℂ n).eval b' / n ! * y ^ n * regularizedGaussHGFun (a + n) b (c + n) x)
      (regularizedAppellF1Series (a + 1) b b' c x y -
        b * x * regularizedAppellF1Series (a + 1) (b + 1) b' (c + 1) x y) := by
    refine ((hs (a + 1) b b' c h).sub
      ((hs (a + 1) (b + 1) b' (c + 1) h).mul_left (b * x))).congr_fun fun n => ?_
    rw [regularizedGaussHGFun_symm (a + n) b,
      regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul b _ _ (mem_appellBidisc.1 h).1,
      regularizedGaussHGFun_symm b _, regularizedGaussHGFun_symm (b + 1) _,
      add_right_comm a 1, add_right_comm c 1]
    ring
  -- The zeroth rows agree. In row n + 1 the weight difference
  -- (α + 1)ₙ₊₁ − (α)ₙ₊₁ = (n + 1) (α + 1)ₙ cancels the extra factorial factor.
  refine (hs a b b' c h).unique ?_
  rw [← hasSum_nat_add_iff' 1]
  convert ((hasSum_nat_add_iff' 1).2 ht).sub
    ((hs (a + 1) b (b' + 1) (c + 1) h).mul_left (b' * y)) using 1
  · ext n
    have hd := congrFun (TauCeti.bwdDiff_ascPochhammer_succ_eval n) (a + 1)
    simp only [TauCeti.bwdDiff_apply, add_sub_cancel_right] at hd
    rw [sub_eq_iff_eq_add.mp hd, TauCeti.ascPochhammer_succ_eval_left n b',
      Nat.factorial_succ, pow_succ]
    push_cast
    simp only [add_comm, add_left_comm]
    field_simp [Nat.cast_add_one_ne_zero n]
    ring
  · simp [sub_right_comm]

/-- A shift raising `γ − α` by one in every term of `𝐅₁`. -/
theorem regularizedAppellF1Series_shift_c_sub_a (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF1Series a b b' c x y =
      c * regularizedAppellF1Series a b b' (c + 1) x y +
        a * b * x * regularizedAppellF1Series (a + 1) (b + 1) b' (c + 2) x y +
        a * b' * y * regularizedAppellF1Series (a + 1) b (b' + 1) (c + 2) x y := by
  rw [← one_add_one_eq_two, ← add_assoc c 1 1]
  linear_combination regularizedAppellF1Series_shift_c a b b' c h -
    a * regularizedAppellF1Series_shift_a a b b' (c + 1) h

/-- The operator `α + x ∂ₓ + y ∂ᵧ` raises `α` in `𝐅₁` and multiplies the result by `α`. -/
theorem mul_regularizedAppellF1Series_add_one_a (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    a * regularizedAppellF1Series (a + 1) b b' c x y =
      a * regularizedAppellF1Series a b b' c x y +
        x * deriv (fun s => regularizedAppellF1Series a b b' c s y) x +
        y * deriv (fun t => regularizedAppellF1Series a b b' c x t) y := by
  rw [deriv_regularizedAppellF1Series_left _ _ _ _ h,
    deriv_regularizedAppellF1Series_right _ _ _ _ h]
  linear_combination -a * regularizedAppellF1Series_shift_a a b b' c h

/-- The operator `β + x ∂ₓ` raises `β` in `𝐅₁` and multiplies the result by `β`. -/
theorem mul_regularizedAppellF1Series_add_one_b (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    b * regularizedAppellF1Series a (b + 1) b' c x y =
      b * regularizedAppellF1Series a b b' c x y +
        x * deriv (fun s => regularizedAppellF1Series a b b' c s y) x := by
  rw [deriv_regularizedAppellF1Series_left _ _ _ _ h, ← mul_assoc x]
  have hs := hasSum_regularizedAppellF1Series_fiber
  have ht := ((hs a b b' c h).mul_left b).add
    ((hs (a + 1) (b + 1) b' (c + 1) h).mul_left (x * (a * b)))
  refine ((hs a (b + 1) b' c h).mul_left b).unique (ht.congr_fun fun n => ?_)
  rw [regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul (a + n) b (c + n)
    (mem_appellBidisc.1 h).1, add_right_comm a 1, add_right_comm c 1]
  linear_combination -b * x * (ascPochhammer ℂ n).eval b' / n ! * y ^ n *
    regularizedGaussHGFun (a + n + 1) (b + 1) (c + n + 1) x * ascPochhammer_eval_succ n a

/-- The operator `γ − 1 + x ∂ₓ + y ∂ᵧ` lowers `γ` in `𝐅₁`, even at poles of `Γ`. -/
theorem regularizedAppellF1Series_sub_one_c (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF1Series a b b' (c - 1) x y =
      (c - 1) * regularizedAppellF1Series a b b' c x y +
        x * deriv (fun s => regularizedAppellF1Series a b b' c s y) x +
        y * deriv (fun t => regularizedAppellF1Series a b b' c x t) y := by
  rw [regularizedAppellF1Series_shift_c _ _ _ _ h, sub_add_cancel,
    mul_regularizedAppellF1Series_add_one_a _ _ _ _ h]
  ring

/-! ### The second Appell series -/

/-- The contiguous relation in `γ` for `𝐅₂` on the simplex. -/
theorem regularizedAppellF2Series_shift_c (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    regularizedAppellF2Series a b b' c c' x y =
      (c - b) * regularizedAppellF2Series a b b' (c + 1) c' x y +
        b * regularizedAppellF2Series a (b + 1) b' (c + 1) c' x y := by
  have hs := hasSum_regularizedAppellF2Series_fiber
  have ht := ((hs a b b' (c + 1) c' h).mul_left (c - b)).add
    ((hs a (b + 1) b' (c + 1) c' h).mul_left b)
  refine (hs a b b' c c' h).unique (ht.congr_fun fun n => ?_)
  have hx := (mem_appellBidisc.1 (appellSimplex_subset_appellBidisc h)).1
  rw [regularizedGaussHGFun_symm (a + n) b c, regularizedGaussHGFun_eq_sub_mul_add_mul b _ c hx,
    regularizedGaussHGFun_symm b _, regularizedGaussHGFun_symm (b + 1) _]
  ring

/-- The contiguous relation raising `β` in every term of `𝐅₂`. -/
theorem regularizedAppellF2Series_shift_b (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    regularizedAppellF2Series a b b' c c' x y =
      regularizedAppellF2Series a (b + 1) b' c c' x y -
        a * x * regularizedAppellF2Series (a + 1) (b + 1) b' (c + 1) c' x y := by
  have hs := hasSum_regularizedAppellF2Series_fiber
  refine (hs a b b' c c' h).unique (((hs a (b + 1) b' c c' h).sub
    ((hs (a + 1) (b + 1) b' (c + 1) c' h).mul_left (a * x))).congr_fun fun n => ?_)
  have hx := (mem_appellBidisc.1 (appellSimplex_subset_appellBidisc h)).1
  rw [regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul (a + n) b c hx,
    add_right_comm a 1]
  linear_combination x * (ascPochhammer ℂ n).eval b' * (Gamma (c' + n))⁻¹ / n ! * y ^ n *
    regularizedGaussHGFun (a + n + 1) (b + 1) (c + 1) x * ascPochhammer_eval_succ n a

/-- A shift raising `γ − β` by one in every term of `𝐅₂`. -/
theorem regularizedAppellF2Series_shift_c_sub_b (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    regularizedAppellF2Series a b b' c c' x y =
      c * regularizedAppellF2Series a b b' (c + 1) c' x y +
        a * b * x * regularizedAppellF2Series (a + 1) (b + 1) b' (c + 2) c' x y := by
  rw [← one_add_one_eq_two, ← add_assoc c 1 1]
  linear_combination regularizedAppellF2Series_shift_c a b b' c c' h -
    b * regularizedAppellF2Series_shift_b a b b' (c + 1) c' h

/-- The contiguous relation in `γ′` for `𝐅₂` on the simplex. -/
theorem regularizedAppellF2Series_shift_c' (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    regularizedAppellF2Series a b b' c c' x y =
      (c' - b') * regularizedAppellF2Series a b b' c (c' + 1) x y +
        b' * regularizedAppellF2Series a b (b' + 1) c (c' + 1) x y := by
  simp only [regularizedAppellF2Series_swap _ _ _ _ _ x y]
  exact regularizedAppellF2Series_shift_c a b' b c' c (mem_appellSimplex_swap h)

/-- The contiguous relation raising `β′` in every term of `𝐅₂`. -/
theorem regularizedAppellF2Series_shift_b' (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    regularizedAppellF2Series a b b' c c' x y =
      regularizedAppellF2Series a b (b' + 1) c c' x y -
        a * y * regularizedAppellF2Series (a + 1) b (b' + 1) c (c' + 1) x y := by
  simp only [regularizedAppellF2Series_swap _ _ _ _ _ x y]
  exact regularizedAppellF2Series_shift_b a b' b c' c (mem_appellSimplex_swap h)

/-- A shift raising `γ′ − β′` by one in every term of `𝐅₂`. -/
theorem regularizedAppellF2Series_shift_c'_sub_b' (a b b' c c' : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellSimplex) :
    regularizedAppellF2Series a b b' c c' x y =
      c' * regularizedAppellF2Series a b b' c (c' + 1) x y +
        a * b' * y * regularizedAppellF2Series (a + 1) b (b' + 1) c (c' + 2) x y := by
  simp only [regularizedAppellF2Series_swap _ _ _ _ _ x y]
  exact regularizedAppellF2Series_shift_c_sub_b a b' b c' c (mem_appellSimplex_swap h)

/-! ### The third Appell series -/

/-- The contiguous relation in `γ` for `𝐅₃` on the bidisc. -/
theorem regularizedAppellF3Series_shift_c (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF3Series a a' b b' c x y =
      (c - b - b') * regularizedAppellF3Series a a' b b' (c + 1) x y +
        b * regularizedAppellF3Series a a' (b + 1) b' (c + 1) x y +
        b' * regularizedAppellF3Series a a' b (b' + 1) (c + 1) x y := by
  have hs := hasSum_regularizedAppellF3Series_fiber
  have ht := ((hs a a' b b' (c + 1) h).mul_left (c - b - b')).add
    ((hs a a' (b + 1) b' (c + 1) h).mul_left b)
  refine (hs a a' b b' c h).unique ((ht.add
    ((hs a a' b (b' + 1) (c + 1) h).mul_left b')).congr_fun fun n => ?_)
  rw [regularizedGaussHGFun_symm a b (c + n),
    regularizedGaussHGFun_eq_sub_mul_add_mul b a _ (mem_appellBidisc.1 h).1,
    regularizedGaussHGFun_symm b a, regularizedGaussHGFun_symm (b + 1) a,
    add_right_comm c 1]
  linear_combination -(ascPochhammer ℂ n).eval a' / n ! * y ^ n *
    regularizedGaussHGFun a b (c + n + 1) x * ascPochhammer_eval_succ n b'

/-- A shift raising `γ − β − β′` by one in every term of `𝐅₃`. -/
theorem regularizedAppellF3Series_shift_c_sub_b_sub_b' (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF3Series a a' b b' c x y =
      (c - a - a') * regularizedAppellF3Series a a' b b' (c + 1) x y +
        a * regularizedAppellF3Series (a + 1) a' b b' (c + 1) x y +
        a' * regularizedAppellF3Series a (a' + 1) b b' (c + 1) x y := by
  simp only [regularizedAppellF3Series_comm_left _ _ b _ _,
    regularizedAppellF3Series_comm_right _ _ _ b' _]
  exact regularizedAppellF3Series_shift_c b b' a a' c h

/-- The contiguous relation raising `β` in every term of `𝐅₃`. -/
theorem regularizedAppellF3Series_shift_b (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF3Series a a' b b' c x y =
      regularizedAppellF3Series a a' (b + 1) b' c x y -
        a * x * regularizedAppellF3Series (a + 1) a' (b + 1) b' (c + 1) x y := by
  have hs := hasSum_regularizedAppellF3Series_fiber
  refine (hs a a' b b' c h).unique (((hs a a' (b + 1) b' c h).sub
    ((hs (a + 1) a' (b + 1) b' (c + 1) h).mul_left (a * x))).congr_fun fun n => ?_)
  rw [regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul a b _ (mem_appellBidisc.1 h).1,
    add_right_comm c 1]
  ring

/-- The contiguous relation raising `β′` in every term of `𝐅₃`. -/
theorem regularizedAppellF3Series_shift_b' (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF3Series a a' b b' c x y =
      regularizedAppellF3Series a a' b (b' + 1) c x y -
        a' * y * regularizedAppellF3Series a (a' + 1) b (b' + 1) (c + 1) x y := by
  simp only [regularizedAppellF3Series_swap _ _ _ _ _ x y]
  exact regularizedAppellF3Series_shift_b a' a b' b c (mem_appellBidisc_swap h)

/-! ### Classical forms

With `Γ(−n) = 0` and division by zero giving zero, most classical relations also hold at
poles. The shifts raising `γ − α` for `F₁` and `γ − β` for `F₂` require `γ ≠ 0`, and the
symmetric shift raising `γ′ − β′` for `F₂` requires `γ′ ≠ 0`. The operator lowering `γ` for `F₁`
requires `γ ≠ 1`. -/

/-- The contiguous relation in `γ` for the classical series `F₁`. -/
theorem appellF1Series_shift_c (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF1Series a b b' c x y =
      (c - a) / c * appellF1Series a b b' (c + 1) x y +
        a / c * appellF1Series (a + 1) b b' (c + 1) x y := by
  simp only [appellF1Series_def]
  rw [regularizedAppellF1Series_shift_c _ _ _ _ h, ← Gamma_add_one_div_self c]
  ring

/-- The contiguous relation raising `α` in the classical series `F₁`. -/
theorem appellF1Series_shift_a (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF1Series a b b' c x y =
      appellF1Series (a + 1) b b' c x y -
        b * x / c * appellF1Series (a + 1) (b + 1) b' (c + 1) x y -
        b' * y / c * appellF1Series (a + 1) b (b' + 1) (c + 1) x y := by
  simp only [appellF1Series_def]
  rw [regularizedAppellF1Series_shift_a _ _ _ _ h, ← Gamma_add_one_div_self c]
  ring

/-- For `γ ≠ 0`, a shift raising `γ − α` in every term of the classical series `F₁`. -/
theorem appellF1Series_shift_c_sub_a (a b b' : ℂ) {c x y : ℂ} (hc : c ≠ 0)
    (h : (x, y) ∈ appellBidisc) :
    appellF1Series a b b' c x y =
      appellF1Series a b b' (c + 1) x y +
        a * b * x / (c * (c + 1)) * appellF1Series (a + 1) (b + 1) b' (c + 2) x y +
        a * b' * y / (c * (c + 1)) * appellF1Series (a + 1) b (b' + 1) (c + 2) x y := by
  simp only [appellF1Series_def]
  rw [regularizedAppellF1Series_shift_c_sub_a _ _ _ _ h, ← Gamma_add_one_div_self c,
    ← Gamma_add_one_div_self (c + 1), add_assoc c 1 1, one_add_one_eq_two]
  field_simp

/-- The Euler operator relation raising `α` for the classical series `F₁`. -/
theorem mul_appellF1Series_add_one_a (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    a * appellF1Series (a + 1) b b' c x y =
      a * appellF1Series a b b' c x y + x * deriv (fun s => appellF1Series a b b' c s y) x +
        y * deriv (fun t => appellF1Series a b b' c x t) y := by
  simp only [appellF1Series_def, deriv_const_mul_field]
  linear_combination Gamma c * mul_regularizedAppellF1Series_add_one_a a b b' c h

/-- The Euler operator relation raising `β` for the classical series `F₁`. -/
theorem mul_appellF1Series_add_one_b (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    b * appellF1Series a (b + 1) b' c x y =
      b * appellF1Series a b b' c x y + x * deriv (fun s => appellF1Series a b b' c s y) x := by
  simp only [appellF1Series_def, deriv_const_mul_field]
  linear_combination Gamma c * mul_regularizedAppellF1Series_add_one_b a b b' c h

/-- For `γ ≠ 1`, the Euler operator relation lowering `γ` for the classical series `F₁`. -/
theorem sub_one_mul_appellF1Series_sub_one_c (a b b' : ℂ) {c x y : ℂ} (hc : c ≠ 1)
    (h : (x, y) ∈ appellBidisc) :
    (c - 1) * appellF1Series a b b' (c - 1) x y =
      (c - 1) * appellF1Series a b b' c x y + x * deriv (fun s => appellF1Series a b b' c s y) x +
        y * deriv (fun t => appellF1Series a b b' c x t) y := by
  simp only [appellF1Series_def, deriv_const_mul_field]
  rw [← mul_assoc, ← Gamma_add_one _ (sub_ne_zero.mpr hc), sub_add_cancel]
  linear_combination Gamma c * regularizedAppellF1Series_sub_one_c a b b' c h

/-- The contiguous relation in `γ` for the classical series `F₂`. -/
theorem appellF2Series_shift_c (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    appellF2Series a b b' c c' x y =
      (c - b) / c * appellF2Series a b b' (c + 1) c' x y +
        b / c * appellF2Series a (b + 1) b' (c + 1) c' x y := by
  simp only [appellF2Series_def]
  rw [regularizedAppellF2Series_shift_c _ _ _ _ _ h, ← Gamma_add_one_div_self c]
  ring

/-- The contiguous relation raising `β` in the classical series `F₂`. -/
theorem appellF2Series_shift_b (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    appellF2Series a b b' c c' x y =
      appellF2Series a (b + 1) b' c c' x y -
        a * x / c * appellF2Series (a + 1) (b + 1) b' (c + 1) c' x y := by
  simp only [appellF2Series_def]
  rw [regularizedAppellF2Series_shift_b _ _ _ _ _ h, ← Gamma_add_one_div_self c]
  ring

/-- For `γ ≠ 0`, a shift raising `γ − β` in every term of the classical series `F₂`. -/
theorem appellF2Series_shift_c_sub_b (a b b' : ℂ) {c : ℂ} (c' : ℂ) {x y : ℂ} (hc : c ≠ 0)
    (h : (x, y) ∈ appellSimplex) :
    appellF2Series a b b' c c' x y =
      appellF2Series a b b' (c + 1) c' x y +
        a * b * x / (c * (c + 1)) * appellF2Series (a + 1) (b + 1) b' (c + 2) c' x y := by
  simp only [appellF2Series_def]
  rw [regularizedAppellF2Series_shift_c_sub_b _ _ _ _ _ h, ← Gamma_add_one_div_self c,
    ← Gamma_add_one_div_self (c + 1), add_assoc c 1 1, one_add_one_eq_two]
  field_simp

/-- The contiguous relation in `γ′` for the classical series `F₂`. -/
theorem appellF2Series_shift_c' (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    appellF2Series a b b' c c' x y =
      (c' - b') / c' * appellF2Series a b b' c (c' + 1) x y +
        b' / c' * appellF2Series a b (b' + 1) c (c' + 1) x y := by
  simp only [appellF2Series_swap _ _ _ _ _ x y]
  exact appellF2Series_shift_c a b' b c' c (mem_appellSimplex_swap h)

/-- The contiguous relation raising `β′` in the classical series `F₂`. -/
theorem appellF2Series_shift_b' (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    appellF2Series a b b' c c' x y =
      appellF2Series a b (b' + 1) c c' x y -
        a * y / c' * appellF2Series (a + 1) b (b' + 1) c (c' + 1) x y := by
  simp only [appellF2Series_swap _ _ _ _ _ x y]
  exact appellF2Series_shift_b a b' b c' c (mem_appellSimplex_swap h)

/-- For `γ′ ≠ 0`, a shift raising `γ′ − β′` in every term of the classical series `F₂`. -/
theorem appellF2Series_shift_c'_sub_b' (a b b' c : ℂ) {c' x y : ℂ} (hc' : c' ≠ 0)
    (h : (x, y) ∈ appellSimplex) :
    appellF2Series a b b' c c' x y =
      appellF2Series a b b' c (c' + 1) x y +
        a * b' * y / (c' * (c' + 1)) * appellF2Series (a + 1) b (b' + 1) c (c' + 2) x y := by
  simp only [appellF2Series_swap _ _ _ _ _ x y]
  exact appellF2Series_shift_c_sub_b a b' b c hc' (mem_appellSimplex_swap h)

/-- The contiguous relation in `γ` for the classical series `F₃`. -/
theorem appellF3Series_shift_c (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF3Series a a' b b' c x y =
      (c - b - b') / c * appellF3Series a a' b b' (c + 1) x y +
        b / c * appellF3Series a a' (b + 1) b' (c + 1) x y +
        b' / c * appellF3Series a a' b (b' + 1) (c + 1) x y := by
  simp only [appellF3Series_def]
  rw [regularizedAppellF3Series_shift_c _ _ _ _ _ h, ← Gamma_add_one_div_self c]
  ring

/-- A shift raising `γ − β − β′` in every term of the classical series `F₃`. -/
theorem appellF3Series_shift_c_sub_b_sub_b' (a a' b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    appellF3Series a a' b b' c x y =
      (c - a - a') / c * appellF3Series a a' b b' (c + 1) x y +
        a / c * appellF3Series (a + 1) a' b b' (c + 1) x y +
        a' / c * appellF3Series a (a' + 1) b b' (c + 1) x y := by
  simp only [appellF3Series_comm_left _ _ b _ _, appellF3Series_comm_right _ _ _ b' _]
  exact appellF3Series_shift_c b b' a a' c h

/-- The contiguous relation raising `β` in the classical series `F₃`. -/
theorem appellF3Series_shift_b (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF3Series a a' b b' c x y =
      appellF3Series a a' (b + 1) b' c x y -
        a * x / c * appellF3Series (a + 1) a' (b + 1) b' (c + 1) x y := by
  simp only [appellF3Series_def]
  rw [regularizedAppellF3Series_shift_b _ _ _ _ _ h, ← Gamma_add_one_div_self c]
  ring

/-- The contiguous relation raising `β′` in the classical series `F₃`. -/
theorem appellF3Series_shift_b' (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF3Series a a' b b' c x y =
      appellF3Series a a' b (b' + 1) c x y -
        a' * y / c * appellF3Series a (a' + 1) b (b' + 1) (c + 1) x y := by
  simp only [appellF3Series_swap _ _ _ _ _ x y]
  exact appellF3Series_shift_b a' a b' b c (mem_appellBidisc_swap h)

end Complex
