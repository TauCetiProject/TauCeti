/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Shift

/-!
# Derivatives of `z^γ F` and two contiguous relations

Let `𝐅(𝐚; 𝐛; ·) = Complex.regularizedGeneralizedHypergeometric a b`. For every `γ` that is not a
negative integer and every `n`, on the slit plane (DLMF 16.3.2 in regularized form),

```text
dⁿ/dzⁿ (z^γ 𝐅(𝐚; 𝐛; z)) = Γ(γ + 1) z^{γ-n} 𝐅(γ + 1, 𝐚; γ + 1 - n, 𝐛; z).
```

It is the case `γ + 1` of the derivative of `z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)`
(`Complex.iteratedDeriv_cpow_mul_16_3_4`), because a common upper and lower parameter cancels.

The file also has two contiguous relations: the one of `₀F₁` in its parameter
(DLMF 16.3.6), and the one that links `₃F₂` at `a₁ + 2`, `a₁ + 1`, `a₁` and `a₁ - 1`
(DLMF 16.3.7). The second is an identity between the coefficients of the series on the unit disk,
and extends to the cut plane by the identity theorem. In regularized form it holds for all
parameters.

The operator identity `(z d/dz z)ⁿ f = zⁿ dⁿ/dzⁿ (zⁿ f)` (DLMF 16.3.5) is not specific to
hypergeometric functions and is in `TauCeti.Analysis.Calculus.IteratedDeriv.Basic`.

## Main results

* `Complex.iteratedDeriv_cpow_mul_16_3_2`: DLMF 16.3.2 in regularized form.
* `Complex.generalizedHypergeometric_zero_singleton_contiguous_16_3_6`: DLMF 16.3.6.
* `Complex.regularizedGeneralizedHypergeometric_contiguous_16_3_7`,
  `Complex.generalizedHypergeometric_contiguous_16_3_7`: DLMF 16.3.7, in regularized form and for
  the function `₃F₂`.

## References

* NIST Digital Library of Mathematical Functions, §16.3, equations 16.3.2, 16.3.6 and 16.3.7,
  <https://dlmf.nist.gov/16.3>.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/GeneralizedHypergeometric/Derivatives.lean`, for DLMF 16.3.2 and 16.3.6.
-/

public section

namespace Complex

/-- **DLMF 16.3.2** in regularized form: on the slit plane, for all parameters `𝐚`, `𝐛` and every
`γ ∉ {-1, -2, …}`,
`dⁿ/dzⁿ (z^γ 𝐅(𝐚; 𝐛; z)) = Γ(γ + 1) z^{γ-n} 𝐅(γ + 1, 𝐚; γ + 1 - n, 𝐛; z)`. (Both sides take the
junk value `0` at real `z ≥ 1` when there is one more upper than lower parameter, and at every `z`
when there are at least two more and the series does not terminate.) -/
theorem iteratedDeriv_cpow_mul_16_3_2 {γ : ℂ} (hγ : ∀ k : ℕ, γ + 1 ≠ -k) {a b : Multiset ℂ}
    (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => w ^ γ * regularizedGeneralizedHypergeometric a b w) z =
      Gamma (γ + 1) * z ^ (γ - n) *
        regularizedGeneralizedHypergeometric ((γ + 1) ::ₘ a) ((γ + 1 - n) ::ₘ b) z := by
  have hf : (fun w => w ^ γ * regularizedGeneralizedHypergeometric a b w) = fun w =>
      Gamma (γ + 1) * (w ^ (γ + 1 - 1) *
        regularizedGeneralizedHypergeometric ((γ + 1) ::ₘ a) ((γ + 1) ::ₘ b) w) := by
    funext w
    rw [TauCeti.regularizedGeneralizedHypergeometric_cons_cons_self, add_sub_cancel_right,
      mul_left_comm, mul_inv_cancel_left₀ (Gamma_ne_zero hγ)]
  rw [hf, iteratedDeriv_const_mul_field, iteratedDeriv_cpow_mul_16_3_4 n hz,
    add_sub_right_comm, add_sub_cancel_right, mul_assoc]

/-- **DLMF 16.3.6**: `z F(; b + 1; z) + b (b - 1) F(; b; z) - b (b - 1) F(; b - 1; z) = 0` for every
`z` and every `b` other than `0` and `1`. (If `b` is a negative integer, all three functions take
the junk value `0`.) -/
theorem generalizedHypergeometric_zero_singleton_contiguous_16_3_6 {b : ℂ} (hb₀ : b ≠ 0)
    (hb₁ : b ≠ 1) (z : ℂ) :
    z * generalizedHypergeometric 0 {b + 1} z + b * (b - 1) * generalizedHypergeometric 0 {b} z -
      b * (b - 1) * generalizedHypergeometric 0 {b - 1} z = 0 := by
  have hr := regularizedHGFun_zero_singleton_eq_mul_add_mul (b - 1) z
  have h₁ := Gamma_add_one b hb₀
  have h₂ := Gamma_add_one (b - 1) (sub_ne_zero.2 hb₁)
  rw [sub_add_cancel] at h₂ hr
  rw [show b - 1 + 2 = b + 1 by ring] at hr
  simp only [generalizedHypergeometric_def, Multiset.map_singleton, Multiset.prod_singleton,
    regularizedGeneralizedHypergeometric_of_card_ne (a := 0) (b := {_}) (by simp), h₁, h₂, hr]
  ring

/-- The relation between the coefficients of `z⁰` in `₃F₂` at `a + 2`, `a + 1`, `a` and `a - 1`, and
the one between the coefficients of `zⁿ⁺¹` and `zⁿ`, that give DLMF 16.3.7. -/
private theorem regularizedHGFunCoeff_contiguous_16_3_7 {a a₂ a₃ b₁ b₂ : ℂ} {u : ℂ → ℕ → ℂ}
    (hu : ∀ x n, u x n = regularizedHGFunCoeff {x, a₂, a₃} {b₁, b₂} n) :
    (a * (a + 1) * u (a + 2) 0 + a * (b₁ + b₂ - 3 * a - 2) * u (a + 1) 0 +
        ((2 * a - b₁) * (2 * a - b₂) + a - a ^ 2) * u a 0 - (a - b₁) * (a - b₂) * u (a - 1) 0 = 0) ∧
    ∀ n, (a * (a + 1) * u (a + 2) (n + 1) + a * (b₁ + b₂ - 3 * a - 2) * u (a + 1) (n + 1) +
        ((2 * a - b₁) * (2 * a - b₂) + a - a ^ 2) * u a (n + 1) -
          (a - b₁) * (a - b₂) * u (a - 1) (n + 1)) +
        (-(a * (a + 1)) * u (a + 2) n + a * (2 * a - a₂ - a₃ + 1) * u (a + 1) n -
          (a - a₂) * (a - a₃) * u a n) = 0 := by
  have hu' (x : ℂ) (n : ℕ) : u x n =
      regularizedHGFunCoeff {a₂, a₃} {b₁, b₂} n * (ascPochhammer ℂ n).eval x := by
    rw [hu, ← regularizedHGFunCoeff_cons_left, Multiset.insert_eq_cons x]
  refine ⟨by simp only [hu', ascPochhammer_zero, Polynomial.eval_one]; ring, fun n => ?_⟩
  -- all rising factorials are multiples of `(a)ₙ`
  have h₁ := ascPochhammer_eval_succ n a
  have h₂ := ascPochhammer_eval_succ n (a + 1)
  have h₃ := ascPochhammer_eval_succ n (a - 1)
  rw [add_assoc, one_add_one_eq_two] at h₂
  rw [sub_add_cancel] at h₃
  have hr := add_one_mul_prod_map_add_mul_regularizedHGFunCoeff_add_one {a₂, a₃} {b₁, b₂} n
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hr
  simp only [hu', ascPochhammer_succ_eval]
  set P := (ascPochhammer ℂ n).eval a
  set t := regularizedHGFunCoeff {a₂, a₃} {b₁, b₂} n
  set t' := regularizedHGFunCoeff {a₂, a₃} {b₁, b₂} (n + 1)
  linear_combination P * hr +
    ((a + 2 + n) * t' - t) * (a * h₂ + (a + 1 + n) * h₁) +
    ((b₁ + b₂ - 3 * a - 2) * (a + 1 + n) * t' + (2 * a - a₂ - a₃ + 1) * t) * h₁ +
    (a - b₁) * (a - b₂) * t' * h₃

/-- **DLMF 16.3.7** in regularized form, for all parameters: a linear relation between the functions
`₃F₂` with first upper parameter `a₁ + 2`, `a₁ + 1`, `a₁` and `a₁ - 1`. (At real `z ≥ 1` all four
functions take the junk value `0`.) -/
theorem regularizedGeneralizedHypergeometric_contiguous_16_3_7 (a₁ a₂ a₃ b₁ b₂ z : ℂ) :
    regularizedGeneralizedHypergeometric {a₁ + 2, a₂, a₃} {b₁, b₂} z *
          (a₁ * (a₁ + 1) * (1 - z)) +
        regularizedGeneralizedHypergeometric {a₁ + 1, a₂, a₃} {b₁, b₂} z *
          (a₁ * (b₁ + b₂ - 3 * a₁ - 2 + z * (2 * a₁ - a₂ - a₃ + 1))) +
        regularizedGeneralizedHypergeometric {a₁, a₂, a₃} {b₁, b₂} z *
          ((2 * a₁ - b₁) * (2 * a₁ - b₂) + a₁ - a₁ ^ 2 - z * (a₁ - a₂) * (a₁ - a₃)) -
        regularizedGeneralizedHypergeometric {a₁ - 1, a₂, a₃} {b₁, b₂} z *
          ((a₁ - b₁) * (a₁ - b₂)) = 0 := by
  by_cases hz : 1 - z ∈ slitPlane
  swap
  · have h₀ (x : ℂ) : regularizedGeneralizedHypergeometric {x, a₂, a₃} {b₁, b₂} z = 0 :=
      regularizedGeneralizedHypergeometric_of_one_sub_notMem_slitPlane (by simp) hz
    simp only [h₀, zero_mul, add_zero, sub_zero]
  have hA (x : ℂ) : AnalyticOnNhd ℂ (regularizedGeneralizedHypergeometric {x, a₂, a₃} {b₁, b₂})
      (hgDomain {a₁, a₂, a₃} {b₁, b₂}) := by
    rw [hgDomain_congr_card (a := {x, a₂, a₃}) (b := {b₁, b₂}) (by simp) rfl]
    exact analyticOnNhd_regularizedGeneralizedHypergeometric (by simp)
  have hz' : z ∈ hgDomain {a₁, a₂, a₃} {b₁, b₂} := mem_hgDomain.2 fun _ => hz
  -- as a statement about all `z`, the claim is an instance of `Set.EqOn` with right side `0`
  clear hz
  revert z
  apply eqOn_hgDomain_of_eqOn_ball (fun x hx => ?_) analyticOnNhd_const (fun w hw => ?_)
  · have h₁ := hA (a₁ + 2) x hx
    have h₂ := hA (a₁ + 1) x hx
    have h₃ := hA a₁ x hx
    have h₄ := hA (a₁ - 1) x hx
    fun_prop
  rw [mem_ball_zero_iff] at hw
  let u (x : ℂ) (n : ℕ) : ℂ := regularizedHGFunCoeff {x, a₂, a₃} {b₁, b₂} n
  have hS (x : ℂ) : HasSum (fun n => u x n * w ^ n)
      (regularizedGeneralizedHypergeometric {x, a₂, a₃} {b₁, b₂} w) := by
    rw [(regularizedGeneralizedHypergeometric_eventuallyEq hw).eq_of_nhds]
    exact hasSum_regularizedHGFun_of_card_le_add_one (by simp) hw
  obtain ⟨h₀, hn⟩ := regularizedHGFunCoeff_contiguous_16_3_7 (a := a₁) (u := u) fun _ _ => rfl
  -- the terms without the factor `z`, from degree `1` on, and the terms with the factor `z`
  have hS₁ := (hasSum_nat_add_iff' 1).2 <|
    ((((hS (a₁ + 2)).mul_left (a₁ * (a₁ + 1))).add
      ((hS (a₁ + 1)).mul_left (a₁ * (b₁ + b₂ - 3 * a₁ - 2)))).add
      ((hS a₁).mul_left ((2 * a₁ - b₁) * (2 * a₁ - b₂) + a₁ - a₁ ^ 2))).sub
      ((hS (a₁ - 1)).mul_left ((a₁ - b₁) * (a₁ - b₂)))
  have hS₂ := ((((hS (a₁ + 2)).mul_left (-(a₁ * (a₁ + 1)))).add
      ((hS (a₁ + 1)).mul_left (a₁ * (2 * a₁ - a₂ - a₃ + 1)))).sub
      ((hS a₁).mul_left ((a₁ - a₂) * (a₁ - a₃)))).mul_left w
  have h := (hS₁.add hS₂).unique (hasSum_zero.congr_fun fun n => by
    linear_combination w ^ (n + 1) * hn n)
  rw [Finset.sum_range_one] at h
  linear_combination h + h₀

/-- **DLMF 16.3.7**: a linear relation between the functions `₃F₂` with first upper parameter
`a₁ + 2`, `a₁ + 1`, `a₁` and `a₁ - 1`. (At real `z ≥ 1`, and if `b₁` or `b₂` lies in
`{0, -1, -2, …}`, all four functions take the junk value `0`.) -/
theorem generalizedHypergeometric_contiguous_16_3_7 (a₁ a₂ a₃ b₁ b₂ z : ℂ) :
    generalizedHypergeometric {a₁ + 2, a₂, a₃} {b₁, b₂} z * (a₁ * (a₁ + 1) * (1 - z)) +
        generalizedHypergeometric {a₁ + 1, a₂, a₃} {b₁, b₂} z *
          (a₁ * (b₁ + b₂ - 3 * a₁ - 2 + z * (2 * a₁ - a₂ - a₃ + 1))) +
        generalizedHypergeometric {a₁, a₂, a₃} {b₁, b₂} z *
          ((2 * a₁ - b₁) * (2 * a₁ - b₂) + a₁ - a₁ ^ 2 - z * (a₁ - a₂) * (a₁ - a₃)) -
        generalizedHypergeometric {a₁ - 1, a₂, a₃} {b₁, b₂} z * ((a₁ - b₁) * (a₁ - b₂)) = 0 := by
  simp only [generalizedHypergeometric_def]
  linear_combination (Multiset.map Gamma {b₁, b₂}).prod *
    regularizedGeneralizedHypergeometric_contiguous_16_3_7 a₁ a₂ a₃ b₁ b₂ z

end Complex
