/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Continuation
public import TauCeti.Analysis.SpecialFunctions.Appell.Series
import TauCeti.Analysis.SpecialFunctions.Appell.Contiguous
import TauCeti.Analysis.SpecialFunctions.Appell.F1.EulerIntegral

/-!
# Principal continuation of the regularized Appell series `𝐅₁`

For all complex parameters, the regularized series admits an analytic extension from the
full bidisc `max(‖x‖, ‖y‖) < 1` to `Complex.appellDomain1`, where both variables avoid the
real ray `[1, ∞)` (`Complex.exists_analyticOnNhd_eqOn_regularizedAppellF1Series`).
Restricting the agreement to the simplex `‖x‖ + ‖y‖ < 1` gives
`Complex.exists_isAppellContinuation_F1`. By `Complex.IsAppellContinuation.eqOn_appellDomain1`
any two such continuations agree on the principal domain, even at poles of `Γ(c)`.

For `0 < Re a < Re c`, Euler's integral supplies the continuation by
`Complex.analyticOnNhd_appellF1EulerIntegral` and `Complex.hasSum_appellF1EulerIntegral`.
The contiguous relations `Complex.regularizedAppellF1Series_shift_a` and
`Complex.regularizedAppellF1Series_shift_c_sub_a` reduce the general case to this region
using polynomial coefficients in `x` and `y`, without division by any parameter.
`Complex.appellF1_shift_induction_on` gives the corresponding induction principle for
properties of the four parameters.

## References

* NIST *Digital Library of Mathematical Functions*, [16.15.1](https://dlmf.nist.gov/16.15.E1)
  (Euler integral for the classical function).
* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Theorem 3.4.1 (Euler integral) and
  Remark 3.8.3 (contiguous relations).
-/

public section

namespace Complex

attribute [local fun_prop] analyticOnNhd_fst analyticOnNhd_snd

-- Both F₁ shifts have coefficients u, v x and w y, with signs absorbed into v and w.
private theorem exists_analyticOnNhd_eqOn_appellBidisc_of_three_terms (u v w : ℂ)
    {s s₀ s₁ s₂ : ℂ × ℂ → ℂ}
    (h₀ : ∃ f, AnalyticOnNhd ℂ f appellDomain1 ∧ Set.EqOn f s₀ appellBidisc)
    (h₁ : ∃ f, AnalyticOnNhd ℂ f appellDomain1 ∧ Set.EqOn f s₁ appellBidisc)
    (h₂ : ∃ f, AnalyticOnNhd ℂ f appellDomain1 ∧ Set.EqOn f s₂ appellBidisc)
    (hs : Set.EqOn s (fun p => u * s₀ p + v * p.1 * s₁ p + w * p.2 * s₂ p) appellBidisc) :
    ∃ f, AnalyticOnNhd ℂ f appellDomain1 ∧ Set.EqOn f s appellBidisc := by
  obtain ⟨f, hf, ef⟩ := h₀
  obtain ⟨g, hg, eg⟩ := h₁
  obtain ⟨k, hk, ek⟩ := h₂
  refine ⟨fun p => u * f p + v * p.1 * g p + w * p.2 * k p, by fun_prop, ?_⟩
  intro p hp
  simpa only [ef hp, eg hp, ek hp] using (hs hp).symm

/-- Induction on the parameters of Appell's `F₁` using the shifts in `a` and `c - a`.
It suffices to prove the property in Euler's strip `0 < Re a < Re c`, to reduce
`Re a ≤ 0` by raising `a`, and to reduce `0 < Re a` with `Re c ≤ Re a` by raising `c - a`. -/
theorem appellF1_shift_induction_on {P : ℂ → ℂ → ℂ → ℂ → Prop} (a b b' c : ℂ)
    (strip : ∀ a b b' c : ℂ, 0 < a.re → a.re < c.re → P a b b' c)
    (shift_a : ∀ a b b' c : ℂ, a.re ≤ 0 →
      P (a + 1) b b' c → P (a + 1) (b + 1) b' (c + 1) →
      P (a + 1) b (b' + 1) (c + 1) → P a b b' c)
    (shift_c_sub_a : ∀ a b b' c : ℂ, 0 < a.re → c.re ≤ a.re →
      P a b b' (c + 1) → P (a + 1) (b + 1) b' (c + 2) →
      P (a + 1) b (b' + 1) (c + 2) → P a b b' c) :
    P a b b' c := by
  -- First raise Re a. Only then choose how many shifts of c - a are needed.
  suffices pos : ∀ a b b' c : ℂ, 0 < a.re → P a b b' c by
    obtain ⟨m, hm⟩ := exists_nat_gt (-a.re)
    induction m generalizing a b b' c with
    | zero => exact pos a b b' c (by simpa using hm)
    | succ m ih =>
      rcases lt_or_ge 0 a.re with ha | ha
      · exact pos a b b' c ha
      rw [Nat.cast_succ] at hm
      have ha₁ : -(a + 1).re < m := by
        simp only [add_re, one_re]
        linarith
      apply shift_a a b b' c ha <;> exact ih _ _ _ _ ha₁
  intro a b b' c ha
  obtain ⟨n, hn⟩ := exists_nat_gt (a.re - c.re)
  induction n generalizing a b b' c with
  | zero => exact strip a b b' c ha (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge a.re c.re with hac | hac
    · exact strip a b b' c ha hac
    rw [Nat.cast_succ] at hn
    have ha₁ : 0 < (a + 1).re := by simpa using add_pos ha zero_lt_one
    have hac₁ : (a + 1).re - (c + 2).re < n := by
      simp only [add_re, one_re, re_ofNat]
      linarith
    refine shift_c_sub_a a b b' c ha hac (ih _ _ _ _ ha ?_)
      (ih _ _ _ _ ha₁ hac₁) (ih _ _ _ _ ha₁ hac₁)
    simp only [add_re, one_re]
    linarith

/-- For all complex parameters, the regularized Appell `F₁` series agrees throughout
`appellBidisc` with a function analytic on the principal domain `appellDomain1`. -/
theorem exists_analyticOnNhd_eqOn_regularizedAppellF1Series (a b b' c : ℂ) :
    ∃ f, AnalyticOnNhd ℂ f appellDomain1 ∧
      Set.EqOn f (fun p => regularizedAppellF1Series a b b' c p.1 p.2) appellBidisc := by
  induction a, b, b', c using appellF1_shift_induction_on with
  | strip a b b' c ha hac =>
    refine ⟨_, analyticOnNhd_appellF1EulerIntegral b b' ha hac, ?_⟩
    intro p hp
    simpa only [regularizedAppellF1Series_def] using
      (hasSum_appellF1EulerIntegral b b' ha hac hp).tsum_eq.symm
  | shift_a a b b' c _ h₀ h₁ h₂ =>
    exact exists_analyticOnNhd_eqOn_appellBidisc_of_three_terms 1 (-b) (-b') h₀ h₁ h₂
      (fun _ hp => by
        simpa only [one_mul, neg_mul, sub_eq_add_neg] using
          regularizedAppellF1Series_shift_a a b b' c hp)
  | shift_c_sub_a a b b' c _ _ h₀ h₁ h₂ =>
    exact exists_analyticOnNhd_eqOn_appellBidisc_of_three_terms c (a * b) (a * b') h₀ h₁ h₂
      (fun _ hp => regularizedAppellF1Series_shift_c_sub_a a b b' c hp)

/-- For all complex parameters, the regularized Appell `F₁` series admits an analytic
continuation from `appellSimplex` to `appellDomain1`. -/
theorem exists_isAppellContinuation_F1 (a b b' c : ℂ) :
    ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f := by
  obtain ⟨f, hf, heq⟩ := exists_analyticOnNhd_eqOn_regularizedAppellF1Series a b b' c
  exact ⟨f, hf, heq.mono appellSimplex_subset_appellBidisc⟩

end Complex
