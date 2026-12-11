/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import Mathlib.Analysis.Complex.TaylorSeries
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
`𝐌` and the right side by the contiguous relation of `₀F₁`, and they agree at `0`. An entire
solution of `z w'' + b w' + c z w = 0` vanishing at `0` vanishes identically when `b` is not a
nonpositive integer: differentiating the equation `n` times and setting `z = 0` gives
`(b + n) w⁽ⁿ⁺¹⁾(0) + c n w⁽ⁿ⁻¹⁾(0) = 0`, so every Taylor coefficient of `w` at `0` vanishes.

## Main results

* `Complex.eq_zero_of_hasDerivAt_of_mul_add_mul_add_mul`: an entire solution of
  `z w'' + b w' + c z w = 0` with `w(0) = 0` is zero, for `b ∉ {0, −1, −2, …}`.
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

/-- An entire solution of `z w'' + b w' + c z w = 0` that vanishes at `0` vanishes identically,
when `b` is not a nonpositive integer. The derivatives are given as `w'` and `w''`. -/
theorem eq_zero_of_hasDerivAt_of_mul_add_mul_add_mul {w w' w'' : ℂ → ℂ} {b c : ℂ}
    (hb : ∀ n : ℕ, b + n ≠ 0) (hw : ∀ z, HasDerivAt w (w' z) z)
    (hw' : ∀ z, HasDerivAt w' (w'' z) z) (hode : ∀ z, z * w'' z + b * w' z + c * z * w z = 0)
    (h0 : w 0 = 0) : w = 0 := by
  have hd : Differentiable ℂ w := fun z => (hw z).differentiableAt
  have hD (n : ℕ) (z : ℂ) :
      HasDerivAt (iteratedDeriv n w) (iteratedDeriv (n + 1) w z) z := by
    rw [iteratedDeriv_succ]
    exact ((hd.contDiff (n := ⊤)).differentiable_iteratedDeriv n
      (by simp)).differentiableAt.hasDerivAt
  have hD1 : iteratedDeriv 1 w = w' := by
    rw [iteratedDeriv_one]
    exact funext fun z => (hw z).deriv
  have hD2 : iteratedDeriv 2 w = w'' := by
    rw [iteratedDeriv_succ, hD1]
    exact funext fun z => (hw' z).deriv
  -- The equation differentiated `n` times.
  have hE (n : ℕ) (z : ℂ) : z * iteratedDeriv (n + 2) w z + (b + n) * iteratedDeriv (n + 1) w z +
      c * z * iteratedDeriv n w z + c * n * iteratedDeriv (n - 1) w z = 0 := by
    induction n generalizing z with
    | zero => simpa [hD1, hD2] using hode z
    | succ n ih =>
      have h := ((((hasDerivAt_id' z).mul (hD (n + 2) z)).add
        ((hD (n + 1) z).const_mul (b + n))).add
          (((hasDerivAt_id' z).const_mul c).mul (hD n z))).add ((hD (n - 1) z).const_mul (c * n))
      have h0 := h.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall ih))
      have hn : (n : ℂ) * iteratedDeriv (n - 1 + 1) w z = n * iteratedDeriv n w z := by
        rcases n with _ | n <;> simp
      rw [show n + 1 + 2 = n + 2 + 1 by omega, Nat.add_sub_cancel]
      push_cast
      linear_combination h0 - c * hn
  have hzero (n : ℕ) : iteratedDeriv n w 0 = 0 ∧ iteratedDeriv (n + 1) w 0 = 0 := by
    induction n with
    | zero =>
      refine ⟨by simpa using h0, ?_⟩
      have h := hE 0 0
      simp only [zero_mul, Nat.cast_zero, add_zero, mul_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (by simpa using hb 0)
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := hE (n + 1) 0
      simp only [zero_mul, Nat.add_sub_cancel, ih.1, mul_zero, add_zero, zero_add] at h
      exact (mul_eq_zero.mp h).resolve_left (hb (n + 1))
  funext z
  rw [Pi.zero_apply, ← taylorSeries_eq_of_entire' 0 z hd]
  simp [fun n => (hzero n).1]

/-- The chain rule for `x ↦ e^{−x} g(2x)`. -/
private theorem hasDerivAt_exp_neg_mul_comp_two_mul {g g' : ℂ → ℂ}
    (hg : ∀ y, HasDerivAt g (g' y) y) (x : ℂ) :
    HasDerivAt (fun x => cexp (-x) * g (2 * x)) (cexp (-x) * (2 * g' (2 * x) - g (2 * x))) x := by
  have h2 : HasDerivAt (fun x : ℂ => 2 * x) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  exact ((hasDerivAt_neg x).cexp.mul ((hg (2 * x)).comp x h2)).congr_deriv
    (by simp only [Function.comp_apply]; ring)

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
  refine ⟨_, _, hasDerivAt_exp_neg_mul_comp_two_mul hM, hasDerivAt_exp_neg_mul_comp_two_mul hG,
    fun x => ?_⟩
  have hode := regularizedHGFun_singleton_ode a b (2 * x)
  rw [Function.iterate_succ_apply', Function.iterate_one] at hode
  linear_combination (2 * cexp (-x)) * hode

/-- The equation of `₀F₁` in the variable `x²/4`: `x ↦ 𝐅(c, x²/4)` satisfies
`x f'' + (2c − 1) f' − x f = 0`, written with explicit derivatives. -/
private theorem regularizedHGFun_sq_div_four_ode (c : ℂ) :
    ∃ G' G'' : ℂ → ℂ, (∀ x, HasDerivAt (fun x => regularizedHGFun 0 {c} (4⁻¹ * x ^ 2)) (G' x) x) ∧
      (∀ x, HasDerivAt G' (G'' x) x) ∧
      ∀ x, x * G'' x + (2 * c - 1) * G' x - x * regularizedHGFun 0 {c} (4⁻¹ * x ^ 2) = 0 := by
  have h1 (x : ℂ) : HasDerivAt (fun x => 2⁻¹ * x * regularizedHGFun 0 {c + 1} (4⁻¹ * x ^ 2))
      (2⁻¹ * regularizedHGFun 0 {c + 1} (4⁻¹ * x ^ 2) +
        2⁻¹ * x * (2 * 4⁻¹ * x * regularizedHGFun 0 {c + 1 + 1} (4⁻¹ * x ^ 2))) x :=
    (((hasDerivAt_id x).const_mul 2⁻¹).mul
      (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq (c + 1) 4⁻¹ x)).congr_deriv
        (by simp only [id]; ring)
  refine ⟨fun x => 2⁻¹ * x * regularizedHGFun 0 {c + 1} (4⁻¹ * x ^ 2), _,
    fun x => (hasDerivAt_regularizedHGFun_zero_singleton_mul_sq c 4⁻¹ x).congr_deriv (by ring),
    h1, fun x => ?_⟩
  have h := regularizedHGFun_zero_singleton_eq_mul_add_mul c (4⁻¹ * x ^ 2)
  rw [show c + 2 = c + 1 + 1 by ring] at h
  linear_combination (-x) * h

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
      rw [hn, Gamma_neg_nat_eq_zero, div_zero, zero_mul,
        regularizedHGFun_singleton_neg_natCast_right, ham,
        ascPochhammer_eval_neg_natCast_of_lt (by omega)]
      simp
    · exact (ha m (by push_cast at hn ⊢; linear_combination hn / 2)).elim
  simp only [not_exists] at hpole
  have hb (n : ℕ) : 2 * a + n ≠ 0 := fun h => hpole n (by linear_combination h)
  have hΓ : Gamma (a + 1 / 2) ≠ 0 := Gamma_ne_zero ha
  obtain ⟨F', F'', hF, hF', hFode⟩ := exp_neg_mul_kummer_two_mul_ode a (2 * a)
  obtain ⟨G', G'', hG, hG', hGode⟩ := regularizedHGFun_sq_div_four_ode (a + 1 / 2)
  set K := Gamma (a + 1 / 2) / Gamma (2 * a) with hK
  have hM0 : regularizedHGFun {a} {2 * a} (2 * 0) = (Gamma (2 * a))⁻¹ := by simp
  have hF0 : regularizedHGFun 0 {a + 1 / 2} (4⁻¹ * 0 ^ 2) = (Gamma (a + 1 / 2))⁻¹ := by
    simp [regularizedHGFunCoeff_zero_singleton]
  have h := eq_zero_of_hasDerivAt_of_mul_add_mul_add_mul (c := -1)
    (w := fun x => cexp (-x) * regularizedHGFun {a} {2 * a} (2 * x) -
      K * regularizedHGFun 0 {a + 1 / 2} (4⁻¹ * x ^ 2))
    (w' := fun x => F' x - K * G' x) (w'' := fun x => F'' x - K * G'' x) hb
    (fun x => (hF x).sub ((hG x).const_mul K)) (fun x => (hF' x).sub ((hG' x).const_mul K))
    (fun x => by linear_combination hFode x - K * hGode x) (by
      rw [neg_zero, Complex.exp_zero, one_mul, hM0, hF0, hK, div_mul_eq_mul_div,
        mul_inv_cancel₀ hΓ, one_div, sub_self])
  have hx := congrFun h x
  simp only [Pi.zero_apply, sub_eq_zero] at hx
  rw [div_eq_inv_mul (x ^ 2)]
  exact hx

end Complex
