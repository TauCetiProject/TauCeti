/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic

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

## Main results

* `Complex.regularizedHGFunCoeff_shift_bottom`, `Complex.regularizedHGFunCoeff_succ_shift_top`:
  the shift relations of the coefficients, for all parameters.
* `Complex.hasSum_regularizedHGFunCoeff_shift_bottom`,
  `Complex.hasSum_regularizedHGFunCoeff_shift_top`: the shift relations of the series, wherever
  the series on the right converge.
* `Complex.regularizedHGFun_shift_bottom`, `Complex.regularizedHGFun_shift_top`: the shift
  relations of `regularizedHGFun` on the unit disk, when `a.card ≤ b.card + 1`.

## References

* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.5.
* NIST Digital Library of Mathematical Functions, §16.3, and equations 15.5.15 and 15.5.16_5.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- The shift relation raising a lower parameter, for the coefficients of the regularized
hypergeometric series and all parameters: the `n`-th coefficient of `𝐅(a₁, 𝐚; b₀, 𝐛; ·)` is
`b₀ − a₁` times that of `𝐅(a₁, 𝐚; b₀ + 1, 𝐛; ·)` plus `a₁` times that of
`𝐅(a₁ + 1, 𝐚; b₀ + 1, 𝐛; ·)`. -/
theorem regularizedHGFunCoeff_shift_bottom (a₁ b₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₁ ::ₘ a) (b₀ ::ₘ b) n =
      (b₀ - a₁) * regularizedHGFunCoeff (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) n +
        a₁ * regularizedHGFunCoeff ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) n := by
  have hap := ascPochhammer_eval_succ n a₁
  have hΓ := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (b₀ + n)
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons, div_eq_mul_inv,
    mul_inv]
  rw [add_right_comm b₀ 1 (n : ℂ), hΓ]
  linear_combination (a.map (ascPochhammer ℂ n).eval).prod * (n ! : ℂ)⁻¹ *
    (Gamma (b₀ + n + 1))⁻¹ * (b.map (fun x => Gamma (x + n))).prod⁻¹ * (-hap)

/-- The shift relation raising an upper parameter, for the coefficients of the regularized
hypergeometric series and all parameters: the `(n + 1)`-st coefficient of `𝐅(a₀, 𝐚; b₀, 𝐛; ·)`
is that of `𝐅(a₀ + 1, 𝐚; b₀, 𝐛; ·)` minus `a.prod` times the `n`-th coefficient of
`𝐅(a₀ + 1, 𝐚 + 1; b₀ + 1, 𝐛 + 1; ·)`. The coefficients of index `0` agree, since they do not
depend on the upper parameters. -/
theorem regularizedHGFunCoeff_succ_shift_top (a₀ b₀ : ℂ) (a b : Multiset ℂ) (n : ℕ) :
    regularizedHGFunCoeff (a₀ ::ₘ a) (b₀ ::ₘ b) (n + 1) =
      regularizedHGFunCoeff ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) (n + 1) -
        a.prod * regularizedHGFunCoeff ((a₀ + 1) ::ₘ a.map (· + 1)) ((b₀ + 1) ::ₘ b.map (· + 1))
          n := by
  -- `(x)ₙ₊₁ = x (x + 1)ₙ` for every upper parameter, and the lower Gamma factors only re-index.
  have hsucc (x : ℂ) : (ascPochhammer ℂ (n + 1)).eval x = x * (ascPochhammer ℂ n).eval (x + 1) := by
    simp [ascPochhammer_succ_left]
  have hA : (a.map (ascPochhammer ℂ (n + 1)).eval).prod =
      a.prod * (a.map fun x => (ascPochhammer ℂ n).eval (x + 1)).prod := by
    rw [Multiset.map_congr rfl fun x _ => hsucc x, Multiset.prod_map_mul, Multiset.map_id']
  have hB : (b.map fun x => Gamma (x + ((n + 1 : ℕ) : ℂ))).prod =
      ((b.map (· + 1)).map fun x => Gamma (x + n)).prod := by
    rw [Multiset.map_map]
    exact congrArg Multiset.prod <| Multiset.map_congr rfl fun x _ => by
      simp only [Function.comp_apply]; congr 1; push_cast; ring
  have hΓ : Gamma (b₀ + ((n + 1 : ℕ) : ℂ)) = Gamma (b₀ + 1 + n) := by
    congr 1; push_cast; ring
  have h₀ := hsucc a₀
  have h₁ := ascPochhammer_succ_eval n (a₀ + 1)
  have hn : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  simp only [regularizedHGFunCoeff, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map,
    Function.comp_def]
  rw [hA, hB, hΓ, h₀, h₁, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  simp only [Multiset.map_map, Function.comp_def]
  field_simp
  ring

/-- The shift relation raising a lower parameter, for sums of the regularized hypergeometric
series: wherever the two series on the right converge, so does the one on the left, to
`(b₀ − a₁) s₁ + a₁ s₂`. -/
theorem hasSum_regularizedHGFunCoeff_shift_bottom {a₁ b₀ : ℂ} {a b : Multiset ℂ} {z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => regularizedHGFunCoeff (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) n * z ^ n) s₁)
    (h₂ : HasSum (fun n => regularizedHGFunCoeff ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) n * z ^ n) s₂) :
    HasSum (fun n => regularizedHGFunCoeff (a₁ ::ₘ a) (b₀ ::ₘ b) n * z ^ n)
      ((b₀ - a₁) * s₁ + a₁ * s₂) := by
  convert (h₁.mul_left (b₀ - a₁)).add (h₂.mul_left a₁) using 1
  ext n
  rw [regularizedHGFunCoeff_shift_bottom]
  ring

/-- The shift relation raising an upper parameter, for sums of the regularized hypergeometric
series: wherever the two series on the right converge, so does the one on the left, to
`s₁ − z a.prod s₂`. -/
theorem hasSum_regularizedHGFunCoeff_shift_top {a₀ b₀ : ℂ} {a b : Multiset ℂ} {z s₁ s₂ : ℂ}
    (h₁ : HasSum (fun n => regularizedHGFunCoeff ((a₀ + 1) ::ₘ a) (b₀ ::ₘ b) n * z ^ n) s₁)
    (h₂ : HasSum (fun n => regularizedHGFunCoeff ((a₀ + 1) ::ₘ a.map (· + 1))
      ((b₀ + 1) ::ₘ b.map (· + 1)) n * z ^ n) s₂) :
    HasSum (fun n => regularizedHGFunCoeff (a₀ ::ₘ a) (b₀ ::ₘ b) n * z ^ n)
      (s₁ - z * a.prod * s₂) := by
  rw [← hasSum_nat_add_iff' 1]
  have h₁' := (hasSum_nat_add_iff' 1).2 h₁
  convert h₁'.sub (h₂.mul_left (z * a.prod)) using 1
  · ext n
    rw [regularizedHGFunCoeff_succ_shift_top, pow_succ]
    ring
  · simp [regularizedHGFunCoeff, sub_right_comm]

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

end Complex
