/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Shift relations of the regularized hypergeometric series

For multisets of parameters `a`, `b` and complex `a₀`, `a₁`, `b₀`, the regularized series
`𝐅(a; b; z) = Complex.regularizedHGFun a b z` satisfies the two shift relations

```text
𝐅(a₁, 𝐚; b₀, 𝐛; z) = (b₀ − a₁) 𝐅(a₁, 𝐚; b₀ + 1, 𝐛; z) + a₁ 𝐅(a₁ + 1, 𝐚; b₀ + 1, 𝐛; z)
𝐅(a₀, 𝐚; b₀, 𝐛; z) = 𝐅(a₀ + 1, 𝐚; b₀, 𝐛; z) − z (𝐚)₁ 𝐅(a₀ + 1, 𝐚 + 1; b₀ + 1, 𝐛 + 1; z)
```

where `(𝐚)₁ = a.prod`. On the right-hand side, the first relation raises `b₀` and leaves the
upper parameters `𝐚` alone; the second raises `a₀`.
Both hold coefficient by coefficient for all parameters, from `1/Γ(b + n) = (b + n)/Γ(b + n + 1)`
and `(a + 1)ₙ₊₁ − (a)ₙ₊₁ = (n + 1) (a + 1)ₙ`, and so for the sums wherever the series on the
right converge: on the unit disk when there is at most one more upper than lower parameter. No
pole-avoidance hypothesis on the lower parameters is needed, since `1/Γ` vanishes at the poles.

These are the relations by which Euler's integral, valid only for `Re b₀ > Re a₀ > 0`, is
continued to all parameters; for the Gauss function `₂F₁` they are DLMF 15.5.15 and 15.5.16_5,
`Complex.regularizedGaussHGFun_eq_sub_mul_add_mul` and
`Complex.regularizedGaussHGFun_eq_regularizedGaussHGFun_sub_mul_mul`.

The coefficient and series forms, `Complex.regularizedHGFunCoeff_shift_bottom`,
`Complex.regularizedHGFunCoeff_succ_shift_top`, `Complex.hasSum_regularizedHGFunCoeff_shift_bottom`
and `Complex.hasSum_regularizedHGFunCoeff_shift_top`, live in
`TauCeti/Analysis/SpecialFunctions/RegularizedHypergeometric/Basic.lean`; the Gauss shift
relations in `TauCeti/Analysis/SpecialFunctions/RegularizedHypergeometric/Gauss.lean` are derived
from them. This file states them for `regularizedHGFun` on the unit disk.

An upper parameter `a₀` paired with the lower parameter `a₀ + 1` multiplies the `n`-th coefficient
by `(a₀)ₙ/Γ(a₀ + 1 + n)`, which is `Γ(a₀ + 1)⁻¹ a₀/(a₀ + n)` off the poles.

For the upper parameter `1` and at most as many upper as lower parameters, raising every lower
parameter by one is a shift of the series itself, valid on the whole plane:

```text
𝐅(1; 𝐛; z) = (∏ⱼ Γ(bⱼ))⁻¹ + z 𝐅(1; 𝐛 + 1; z)
```

which is the second relation at `a₀ = 0` with no further upper parameters, since
`𝐅(0; 𝐛; z) = (∏ⱼ Γ(bⱼ))⁻¹` (`Complex.regularizedHGFun_of_zero_mem`).

## Main results

* `Complex.regularizedHGFun_shift_bottom`, `Complex.regularizedHGFun_shift_top`: the shift
  relations of `regularizedHGFun` on the unit disk, when `a.card ≤ b.card + 1`.
* `Complex.Gamma_add_one_mul_regularizedHGFunCoeff_cons_cons`: the coefficients at a pair of
  parameters `a₀`, `a₀ + 1`.
* `Complex.regularizedHGFun_one_left_eq_inv_prod_add_mul`: the shift of all lower parameters of
  `𝐅(1; 𝐛; ·)` on the whole plane.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.5.
* NIST Digital Library of Mathematical Functions, §16.3, and equations 15.5.15 and 15.5.16_5.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- The shift relation raising a lower parameter, for the regularized hypergeometric function on
the unit disk (the analogue of DLMF 15.5.15 for `ₚF_q`):
`𝐅(a₁, 𝐚; b₀, 𝐛; z) = (b₀ − a₁) 𝐅(a₁, 𝐚; b₀ + 1, 𝐛; z) + a₁ 𝐅(a₁ + 1, 𝐚; b₀ + 1, 𝐛; z)`, for all
parameters with at most one more upper than lower parameter. -/
theorem regularizedHGFun_shift_bottom {a₁ b₀ : ℂ} {a b : Multiset ℂ} (h : a.card ≤ b.card + 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedHGFun (a₁ ::ₘ a) (b₀ ::ₘ b) z =
      (b₀ - a₁) * regularizedHGFun (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) z +
        a₁ * regularizedHGFun ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) z := by
  have hc : ∀ x y : ℂ, (x ::ₘ a).card ≤ (y ::ₘ b).card + 1 := by simpa using h
  exact (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz).unique <|
    hasSum_regularizedHGFunCoeff_shift_bottom
      (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz)
      (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz)

/-- The shift relation raising an upper parameter, for the regularized hypergeometric function on
the unit disk (the analogue of DLMF 15.5.16_5 for `ₚF_q`):
`𝐅(a₀, 𝐚; b₀, 𝐛; z) = 𝐅(a₀ + 1, 𝐚; b₀, 𝐛; z) − z (𝐚)₁ 𝐅(a₀ + 1, 𝐚 + 1; b₀ + 1, 𝐛 + 1; z)`, where
`(𝐚)₁ = a.prod`, for all parameters with at most one more upper than lower parameter. -/
theorem regularizedHGFun_shift_top {a₀ b₀ : ℂ} {a b : Multiset ℂ} (h : a.card ≤ b.card + 1)
    {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedHGFun (a₀ ::ₘ a) (b₀ ::ₘ b) z =
      regularizedHGFun ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) z -
        z * a.prod *
          regularizedHGFun ((a₀ + 1) ::ₘ a.map (· + 1)) ((b₀ + 1) ::ₘ b.map (· + 1)) z := by
  have hc : ∀ x y : ℂ, (x ::ₘ a).card ≤ (y ::ₘ b).card + 1 := by simpa using h
  have hc' : ((a₀ + 1) ::ₘ a.map (· + 1)).card ≤ ((b₀ + 1) ::ₘ b.map (· + 1)).card + 1 := by
    simpa using h
  exact (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz).unique <|
    hasSum_regularizedHGFunCoeff_shift_top
      (hasSum_regularizedHGFun_of_card_le_add_one (hc _ _) hz)
      (hasSum_regularizedHGFun_of_card_le_add_one hc' hz)

/-- The shift of the lower parameters of the entire series with upper parameter `1`:
`𝐅(1; 𝐛; z) = (∏ⱼ Γ(bⱼ))⁻¹ + z 𝐅(1; 𝐛 + 1; z)`, for all lower parameters (at least one) and every
`z`. -/
theorem regularizedHGFun_one_left_eq_inv_prod_add_mul {b : Multiset ℂ} (hb : 1 ≤ b.card) (z : ℂ) :
    regularizedHGFun {1} b z =
      ((b.map Gamma).prod)⁻¹ + z * regularizedHGFun {1} (b.map (· + 1)) z := by
  obtain ⟨b₀, hb₀⟩ := Multiset.card_pos_iff_exists_mem.1 hb
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hb₀
  -- the shift raising the upper parameter `0` to `1`, where `𝐅(0; 𝐛; z) = (∏ⱼ Γ(bⱼ))⁻¹`
  have h := (hasSum_regularizedHGFun (by simp) z).unique <|
    hasSum_regularizedHGFunCoeff_shift_top (a₀ := 0) (b₀ := b₀) (a := 0) (b := b)
      (hasSum_regularizedHGFun (by simp) z) (hasSum_regularizedHGFun (by simp) z)
  rw [regularizedHGFun_of_zero_mem (Multiset.mem_cons_self 0 0)] at h
  simp only [zero_add, Multiset.cons_zero, Multiset.map_zero, Multiset.prod_zero, mul_one] at h
  rw [h, Multiset.map_cons]
  ring

/-- **A pair of parameters differing by one.** If `a₀` is not a nonpositive integer, then adding
the upper parameter `a₀` and the lower parameter `a₀ + 1` and multiplying by `Γ(a₀ + 1)` multiplies
the `n`-th coefficient of the regularized hypergeometric series by
`(a₀)ₙ/(a₀ + 1)ₙ = a₀/(a₀ + n)`. -/
theorem Gamma_add_one_mul_regularizedHGFunCoeff_cons_cons {a₀ : ℂ} (ha₀ : ∀ m : ℕ, a₀ ≠ -m)
    (a b : Multiset ℂ) (n : ℕ) :
    Gamma (a₀ + 1) * regularizedHGFunCoeff (a₀ ::ₘ a) ((a₀ + 1) ::ₘ b) n =
      a₀ / (a₀ + n) * regularizedHGFunCoeff a b n := by
  have hs : ∀ m : ℕ, a₀ + 1 ≠ -m := fun m hm => ha₀ (m + 1) (by push_cast; linear_combination hm)
  have hn : a₀ + n ≠ 0 := fun h => ha₀ n (eq_neg_of_add_eq_zero_left h)
  have hp := TauCeti.ascPochhammer_eval_ne_zero hs n
  have key := (ascPochhammer_succ_eval n a₀).symm.trans
    (TauCeti.ascPochhammer_succ_eval_left n a₀)
  rw [Gamma_mul_regularizedHGFunCoeff_cons_right hs, regularizedHGFunCoeff_cons_left]
  field_simp
  linear_combination regularizedHGFunCoeff a b n * key

end Complex
