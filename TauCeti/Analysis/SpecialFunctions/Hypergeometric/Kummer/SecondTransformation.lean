/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.Complex.IteratedDeriv
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.LowerParameterPole

/-!
# Kummer's second transformation of the regularized Kummer function

Write `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z = ∑ (a)ₙ zⁿ / (n! Γ(b + n))` for Olver's
regularized Kummer function and `𝐅(c, z) = Complex.regularizedHGFun 0 {c} z = ∑ zⁿ / (n! Γ(c + n))`
for the regularized `₀F₁`. Kummer's second transformation (DLMF 13.6.9 with 10.39.5, in
regularized form) states

`e^{−x} 𝐌(a, 2a, 2x) = Γ(a + ½) Γ(2a)⁻¹ 𝐅(a + ½, x²/4)`

for all complex `x`, whenever `a + ½` is not a nonpositive integer, with Mathlib's convention
`Γ(−n) = 0`, so that both sides vanish when `2a` is a nonpositive even integer. When `a + ½` is a
nonpositive integer the right side is `0` while the left side is not identically zero.

Both sides are entire and solve `x f'' + 2a f' − x f = 0`, the left side by Kummer's equation for
`𝐌` and the right side by the contiguous relation of `₀F₁`, and they agree at `0`. Hence they are
equal, by the uniqueness of entire solutions with a given value at `0`
(`Complex.eq_zero_of_hasDerivAt_of_mul_add_mul_add_mul`), since `2a` is not a nonpositive integer
in the remaining case.

## Main results

* `Complex.exp_neg_mul_kummer_two_mul`: Kummer's second transformation.

## References

* A. B. Olde Daalhuis, Chapter 13 of the NIST Digital Library of Mathematical Functions,
  Release 1.2.8 of 2026-09-15, 13.2.4 and 13.6.9, <https://dlmf.nist.gov/13.6.E9>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.1.12).

Adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/Bessel/RegularizedSeries.lean` (`kummerM_eq_exp_mul_regularized0F1`), which proves the
transformation, in the unregularized form, through Kummer's differential equation.
-/

public section

noncomputable section

open scoped Nat

namespace Complex

/-- Kummer's equation in the variable `2x`: `x ↦ e^{−x} 𝐌(a, b, 2x)` satisfies
`x f'' + b f' + (b − 2a − x) f = 0`, written with explicit derivatives. -/
private theorem exp_neg_mul_kummer_two_mul_ode (a b : ℂ) :
    ∃ F' F'' : ℂ → ℂ, (∀ x, HasDerivAt (fun x => cexp (-x) * regularizedHGFun {a} {b} (2 * x))
      (F' x) x) ∧ (∀ x, HasDerivAt F' (F'' x) x) ∧
      ∀ x, x * F'' x + b * F' x + (b - 2 * a - x) * (cexp (-x) * regularizedHGFun {a} {b} (2 * x))
        = 0 := by
  set M := regularizedHGFun {a} {b}
  have hM (y : ℂ) : HasDerivAt M (deriv M y) y :=
    (hasDerivAt_regularizedHGFun_singleton a b y).differentiableAt.hasDerivAt
  have hM' (y : ℂ) : HasDerivAt (deriv M) (deriv (deriv M) y) y := by
    rw [deriv_regularizedHGFun_singleton]
    exact ((hasDerivAt_regularizedHGFun_singleton _ _ y).const_mul a).differentiableAt.hasDerivAt
  have hG (y : ℂ) : HasDerivAt (fun u => 2 * deriv M u - M u)
      (2 * deriv (deriv M) y - deriv M y) y := ((hM' y).const_mul 2).sub (hM y)
  refine ⟨_, _, fun x => (hM (2 * x)).cexp_neg_mul_comp_const_mul,
    fun x => (hG (2 * x)).cexp_neg_mul_comp_const_mul, fun x => ?_⟩
  have hode := regularizedHGFun_singleton_ode a b (2 * x)
  rw [Function.iterate_succ_apply', Function.iterate_one] at hode
  linear_combination (2 * cexp (-x)) * hode

/-- **Kummer's second transformation** (DLMF 13.6.9 with 10.39.5, in regularized form):
`e^{−x} 𝐌(a, 2a, 2x) = Γ(a + ½) Γ(2a)⁻¹ 𝐅(a + ½, x²/4)` for all complex `x`, whenever `a + ½` is
not a nonpositive integer. When `2a` is a nonpositive even integer both sides are `0`, the right
side through Mathlib's convention `Γ(2a) = 0`. -/
theorem exp_neg_mul_kummer_two_mul {a : ℂ} (ha : ∀ k : ℕ, a + 1 / 2 ≠ -k) (x : ℂ) :
    cexp (-x) * regularizedHGFun {a} {2 * a} (2 * x) =
      Gamma (a + 1 / 2) / Gamma (2 * a) * regularizedHGFun 0 {a + 1 / 2} (x ^ 2 / 4) := by
  by_cases hpole : ∃ n : ℕ, 2 * a = -n
  · -- `2a = −n`: then `n = 2m` is even, `a = −m`, and both sides vanish.
    obtain ⟨n, hn⟩ := hpole
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · have ham : a = -(m : ℂ) := by push_cast at hn; linear_combination hn / 2
      have hm : m ≤ 2 * m := by omega
      simp only [hn, Gamma_neg_nat_eq_zero, regularizedHGFun_singleton_neg_natCast_right]
      simp [ham, hm]
    · exact (ha m (by push_cast at hn ⊢; linear_combination hn / 2)).elim
  simp only [not_exists] at hpole
  have hb (n : ℕ) : 2 * a + n ≠ 0 := fun h => hpole n (by linear_combination h)
  have hΓ : Gamma (a + 1 / 2) ≠ 0 := Gamma_ne_zero ha
  obtain ⟨F', F'', hF, hF', hFode⟩ := exp_neg_mul_kummer_two_mul_ode a (2 * a)
  let G' := fun x => 2⁻¹ * x * regularizedHGFun 0 {a + 1 / 2 + 1} (4⁻¹ * x ^ 2)
  have hG (x : ℂ) : HasDerivAt
      (fun x => regularizedHGFun 0 {a + 1 / 2} (4⁻¹ * x ^ 2)) (G' x) x :=
    (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq _ _ x).congr_deriv (by ring)
  have hG' (x : ℂ) : HasDerivAt G' (deriv G' x) x := by
    apply DifferentiableAt.hasDerivAt
    dsimp [G']
    fun_prop
  have hd : deriv (fun x => regularizedHGFun 0 {a + 1 / 2} (4⁻¹ * x ^ 2)) = G' :=
    funext fun x => (hG x).deriv
  have hGode (x : ℂ) : x * deriv G' x + (2 * (a + 1 / 2) - 1) * G' x -
      x * regularizedHGFun 0 {a + 1 / 2} (4⁻¹ * x ^ 2) = 0 := by
    have h := regularizedHGFun_zero_singleton_inv_mul_sq_ode (a + 1 / 2) x
    rwa [Function.iterate_succ_apply', Function.iterate_one, hd] at h
  set K := Gamma (a + 1 / 2) / Gamma (2 * a) with hK
  have hM0 : regularizedHGFun {a} {2 * a} (2 * 0) = (Gamma (2 * a))⁻¹ := by simp
  have hF0 : regularizedHGFun 0 {a + 1 / 2} (4⁻¹ * 0 ^ 2) = (Gamma (a + 1 / 2))⁻¹ := by
    simp [regularizedHGFunCoeff_zero_singleton]
  have h := eq_zero_of_hasDerivAt_of_mul_add_mul_add_mul (c := -1)
    (w := fun x => cexp (-x) * regularizedHGFun {a} {2 * a} (2 * x) -
      K * regularizedHGFun 0 {a + 1 / 2} (4⁻¹ * x ^ 2))
    (w' := fun x => F' x - K * G' x) (w'' := fun x => F'' x - K * deriv G' x) hb
    (fun x => (hF x).sub ((hG x).const_mul K)) (fun x => (hF' x).sub ((hG' x).const_mul K))
    (fun x => by linear_combination hFode x - K * hGode x) (by
      simp only [neg_zero, Complex.exp_zero, one_mul, hM0, hF0, hK, div_mul_eq_mul_div]
      rw [mul_inv_cancel₀ hΓ]
      simp)
  have hx := congrFun h x
  simp only [Pi.zero_apply, sub_eq_zero] at hx
  rw [div_eq_inv_mul (x ^ 2)]
  exact hx

end Complex
