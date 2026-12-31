/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.Calculus.IteratedDeriv.Weighted
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Shift
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Derivatives of `z^γ F`

Let `𝐅(𝐚; 𝐛; ·) = Complex.regularizedGeneralizedHypergeometric a b`. For every `γ` that is not a
negative integer and every `n`, on the slit plane (DLMF 16.3.2 in regularized form),

```text
dⁿ/dzⁿ (z^γ 𝐅(𝐚; 𝐛; z)) = Γ(γ + 1) z^{γ-n} 𝐅(γ + 1, 𝐚; γ + 1 - n, 𝐛; z).
```

It is the case `γ + 1` of the derivative of `z^{γ-1} 𝐅(𝐚; γ, 𝐛; z)`
(`Complex.iteratedDeriv_cpow_mul_16_3_4`), because a common upper and lower parameter cancels.

The operator identity `(z d/dz z)ⁿ f = zⁿ dⁿ/dzⁿ (zⁿ f)` (DLMF 16.3.5) is not specific to
hypergeometric functions and is in `TauCeti.Analysis.Calculus.IteratedDeriv.Basic`.

## Main results

* `Complex.iteratedDeriv_cpow_mul_16_3_2`: DLMF 16.3.2 in regularized form.
* `Complex.iteratedDeriv_cpow_mul_generalizedHypergeometric_16_3_2`,
  `Complex.iterate_cpow_mul_generalizedHypergeometric_16_3_3` and
  `Complex.iteratedDeriv_cpow_mul_generalizedHypergeometric_16_3_4`: the ordinary formulas
  with rising factorials.

## References

* NIST Digital Library of Mathematical Functions, §16.3, equations 16.3.2–16.3.4,
  <https://dlmf.nist.gov/16.3>.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/GeneralizedHypergeometric/Derivatives.lean`, for DLMF 16.3.2.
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

/-- **DLMF 16.3.2** for the ordinary function when the shifted lower parameter
`γ + 1 - n` avoids the poles of Gamma. -/
theorem iteratedDeriv_cpow_mul_generalizedHypergeometric_16_3_2 {γ : ℂ} {a b : Multiset ℂ}
    (n : ℕ) (hγ : ∀ k : ℕ, γ + 1 - n ≠ -k) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => w ^ γ * generalizedHypergeometric a b w) z =
      (ascPochhammer ℂ n).eval (γ + 1 - n) * (z ^ (γ - n) *
        generalizedHypergeometric ((γ + 1) ::ₘ a) ((γ + 1 - n) ::ₘ b) z) := by
  have h : ∀ k : ℕ, γ + 1 ≠ -k := by
    simpa using TauCeti.add_natCast_ne_neg_natCast hγ n
  simp only [generalizedHypergeometric_def, Multiset.map_cons, Multiset.prod_cons]
  simp_rw [mul_left_comm (_ ^ γ) (b.map Gamma).prod]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow_mul_16_3_2 h n hz,
    Gamma_eq_ascPochhammer_mul_Gamma_sub (TauCeti.ascPochhammer_eval_ne_zero hγ n)]
  ring

/-- **DLMF 16.3.3** for the ordinary function. Iterating `z d/dz z` shifts the
upper parameter `γ` to `γ + n` and contributes the rising factorial `(γ)ₙ`. -/
theorem iterate_cpow_mul_generalizedHypergeometric_16_3_3 {γ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) (n : ℕ) {z : ℂ} (hz : z ∈ slitPlane)
    (hz' : z ∈ hgDomain (γ ::ₘ a) b) :
    (fun g : ℂ → ℂ => fun w => w * deriv (fun v => v * g v) w)^[n]
        (fun w => w ^ (γ - 1) * generalizedHypergeometric (γ ::ₘ a) b w) z =
      (ascPochhammer ℂ n).eval γ * z ^ (γ + n - 1) *
        generalizedHypergeometric ((γ + n) ::ₘ a) b z := by
  simp only [generalizedHypergeometric_def]
  simp_rw [mul_left_comm (_ ^ (γ - 1)) (b.map Gamma).prod]
  rw [TauCeti.iterate_weight_mul_deriv_mul_const_mul (fun t => t),
    iterate_cpow_mul_16_3_3 h n hz hz']
  ring

/-- **DLMF 16.3.4** for the ordinary function when the rising factorial `(γ - n)ₙ`
is nonzero, including when Gamma has a pole at `γ`. -/
theorem iteratedDeriv_cpow_mul_generalizedHypergeometric_16_3_4 {γ : ℂ} {a b : Multiset ℂ}
    (n : ℕ) (hγ : (ascPochhammer ℂ n).eval (γ - n) ≠ 0) {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => w ^ (γ - 1) * generalizedHypergeometric a (γ ::ₘ b) w) z =
      (ascPochhammer ℂ n).eval (γ - n) *
        (z ^ (γ - n - 1) * generalizedHypergeometric a ((γ - n) ::ₘ b) z) := by
  simp only [generalizedHypergeometric_def, Multiset.map_cons, Multiset.prod_cons]
  simp_rw [mul_left_comm (_ ^ (γ - 1)) (Gamma γ * (b.map Gamma).prod)]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow_mul_16_3_4 n hz,
    Gamma_eq_ascPochhammer_mul_Gamma_sub hγ]
  ring

end Complex
