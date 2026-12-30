/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Continuation
public import TauCeti.Analysis.SpecialFunctions.Appell.Series
import TauCeti.Analysis.SpecialFunctions.Appell.Contiguous
import TauCeti.Analysis.SpecialFunctions.Appell.F3.EulerIntegral

/-!
# Principal continuation of the regularized Appell series `𝐅₃`

For all complex parameters, the regularized series `𝐅₃(α, α′; β, β′; γ; x, y)` extends
analytically from the bidisc `max(‖x‖, ‖y‖) < 1` to `Complex.appellDomain1`, where both variables
avoid the real ray `[1, ∞)` (`Complex.exists_analyticOnNhd_eqOn_regularizedAppellF3Series`).
Restricting the agreement to the simplex `‖x‖ + ‖y‖ < 1` gives
`Complex.exists_isAppellContinuation_F3`. By `Complex.IsAppellContinuation.eqOn_appellDomain1` any
two such continuations agree on the principal domain, also when `γ` is a pole of `Γ`.

For `0 < re β < re γ` the continuation is the single integral `Complex.appellF3GaussIntegral`,
which needs no condition on `β′`. The contiguous relations
`Complex.regularizedAppellF3Series_shift_b` and
`Complex.regularizedAppellF3Series_shift_c_sub_b_sub_b'` reduce the general case to this region:
the first raises `β`, and the second raises `γ` while `β` and `β′` stay fixed. Their coefficients
are polynomials in `x`, so no parameter is excluded. `Complex.appellF3_shift_induction_on` is the
corresponding induction principle for properties of the five parameters.

## References

* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Thm. 3.4.1 (Euler's integral) and Remark 3.8.3
  (contiguous relations).
-/

public section

open Set

namespace Complex

/-- Induction on the parameters of Appell's `F₃` using the shifts in `b` and `c - b - b'`. It
suffices to prove the property for `0 < re b < re c`, to reduce `re b ≤ 0` by raising `b`, and to
reduce `0 < re b` with `re c ≤ re b` by raising `c` with `b` and `b'` fixed. -/
theorem appellF3_shift_induction_on {P : ℂ → ℂ → ℂ → ℂ → ℂ → Prop} (a a' b b' c : ℂ)
    (strip : ∀ a a' b b' c : ℂ, 0 < b.re → b.re < c.re → P a a' b b' c)
    (shift_b : ∀ a a' b b' c : ℂ, b.re ≤ 0 →
      P a a' (b + 1) b' c → P (a + 1) a' (b + 1) b' (c + 1) → P a a' b b' c)
    (shift_c : ∀ a a' b b' c : ℂ, 0 < b.re → c.re ≤ b.re →
      P a a' b b' (c + 1) → P (a + 1) a' b b' (c + 1) → P a (a' + 1) b b' (c + 1) →
      P a a' b b' c) :
    P a a' b b' c := by
  -- first raise `re b`; only then choose how many shifts of `c` are needed
  suffices pos : ∀ a a' b b' c : ℂ, 0 < b.re → P a a' b b' c by
    obtain ⟨m, hm⟩ := exists_nat_gt (-b.re)
    induction m generalizing a a' b b' c with
    | zero => exact pos a a' b b' c (by simpa using hm)
    | succ m ih =>
      rcases lt_or_ge 0 b.re with hb | hb
      · exact pos a a' b b' c hb
      have hb₁ : -(b + 1).re < m := by
        rw [Nat.cast_succ] at hm
        simp only [add_re, one_re]
        linarith
      exact shift_b a a' b b' c hb (ih _ _ _ _ _ hb₁) (ih _ _ _ _ _ hb₁)
  intro a a' b b' c hb
  obtain ⟨n, hn⟩ := exists_nat_gt (b.re - c.re)
  induction n generalizing a a' b b' c with
  | zero => exact strip a a' b b' c hb (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge b.re c.re with hbc | hbc
    · exact strip a a' b b' c hb hbc
    have hbc₁ : b.re - (c + 1).re < n := by
      rw [Nat.cast_succ] at hn
      simp only [add_re, one_re]
      linarith
    exact shift_c a a' b b' c hb hbc (ih _ _ _ _ _ hb hbc₁) (ih _ _ _ _ _ hb hbc₁)
      (ih _ _ _ _ _ hb hbc₁)

/-- For all complex parameters, the regularized Appell `F₃` series agrees throughout
`appellBidisc` with a function analytic on the principal domain `appellDomain1`. -/
theorem exists_analyticOnNhd_eqOn_regularizedAppellF3Series (a a' b b' c : ℂ) :
    ∃ f, AnalyticOnNhd ℂ f appellDomain1 ∧
      EqOn f (fun p => regularizedAppellF3Series a a' b b' c p.1 p.2) appellBidisc := by
  induction a, a', b, b', c using appellF3_shift_induction_on with
  | strip a a' b b' c hb hbc =>
    exact ⟨_, (isAppellContinuation_appellF3GaussIntegral a a' b' hb hbc).analyticOnNhd,
      fun _ hp => appellF3GaussIntegral_eq_series a a' b' hb hbc hp⟩
  | shift_b a a' b b' c _ h₀ h₁ =>
    -- a relation with two terms: the third has coefficient `0`
    refine exists_analyticOnNhd_eqOn_of_three_terms (u := fun _ => 1) (v := fun p => -(a * p.1))
      (w := fun _ => 0) analyticOnNhd_const (analyticOnNhd_const.mul analyticOnNhd_fst).neg
      analyticOnNhd_const h₀ h₁ h₁ fun p hp => ?_
    dsimp only
    rw [regularizedAppellF3Series_shift_b a a' b b' c hp]
    ring
  | shift_c a a' b b' c _ _ h₀ h₁ h₂ =>
    exact exists_analyticOnNhd_eqOn_of_three_terms (u := fun _ => c - a - a') (v := fun _ => a)
      (w := fun _ => a') analyticOnNhd_const analyticOnNhd_const analyticOnNhd_const h₀ h₁ h₂
      fun _ hp => regularizedAppellF3Series_shift_c_sub_b_sub_b' a a' b b' c hp

/-- For all complex parameters, the regularized Appell `F₃` series admits an analytic
continuation from `appellSimplex` to `appellDomain1`. -/
theorem exists_isAppellContinuation_F3 (a a' b b' c : ℂ) :
    ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF3Series a a' b b' c p.1 p.2) f := by
  obtain ⟨f, hf, heq⟩ := exists_analyticOnNhd_eqOn_regularizedAppellF3Series a a' b b' c
  exact ⟨f, hf, heq.mono appellSimplex_subset_appellBidisc⟩

end Complex
