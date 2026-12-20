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

/-- For all complex parameters, the regularized Appell `F₁` series agrees throughout
`appellBidisc` with a function analytic on the principal domain `appellDomain1`. -/
theorem exists_analyticOnNhd_eqOn_regularizedAppellF1Series (a b b' c : ℂ) :
    ∃ f, AnalyticOnNhd ℂ f appellDomain1 ∧
      Set.EqOn f (fun p => regularizedAppellF1Series a b b' c p.1 p.2) appellBidisc := by
  -- First raise Re a. Only then choose how many shifts of c - a are needed.
  obtain ⟨m, hm⟩ := exists_nat_gt (-a.re)
  induction m generalizing a b b' c with
  | zero =>
    rw [Nat.cast_zero, neg_lt_zero] at hm
    obtain ⟨n, hn⟩ := exists_nat_gt (a.re - c.re)
    induction n generalizing a b b' c with
    | zero =>
      rw [Nat.cast_zero, sub_lt_zero] at hn
      refine ⟨_, analyticOnNhd_appellF1EulerIntegral b b' hm hn, ?_⟩
      intro p hp
      simpa only [regularizedAppellF1Series_def] using
        (hasSum_appellF1EulerIntegral b b' hm hn hp).tsum_eq.symm
    | succ n ih =>
      -- Every term raises Re (c - a) by one and preserves positivity of Re a.
      rw [Nat.cast_succ] at hn
      have ha : 0 < (a + 1).re := by simpa using add_pos hm zero_lt_one
      have hac : (a + 1).re - (c + 2).re < n := by simp; linarith
      exact exists_analyticOnNhd_eqOn_appellBidisc_of_three_terms c (a * b) (a * b')
        (ih a b b' (c + 1) hm (by simp; linarith))
        (ih (a + 1) (b + 1) b' (c + 2) ha hac)
        (ih (a + 1) b (b' + 1) (c + 2) ha hac)
        (fun _ hp => regularizedAppellF1Series_shift_c_sub_a a b b' c hp)
  | succ m ih =>
    rw [Nat.cast_succ] at hm
    have ha : -(a + 1).re < m := by simp; linarith
    exact exists_analyticOnNhd_eqOn_appellBidisc_of_three_terms 1 (-b) (-b')
      (ih (a + 1) b b' c ha)
      (ih (a + 1) (b + 1) b' (c + 1) ha)
      (ih (a + 1) b (b' + 1) (c + 1) ha)
      (fun _ hp => by
        simpa only [one_mul, neg_mul, sub_eq_add_neg] using
          regularizedAppellF1Series_shift_a a b b' c hp)

/-- For all complex parameters, the regularized Appell `F₁` series admits an analytic
continuation from `appellSimplex` to `appellDomain1`. -/
theorem exists_isAppellContinuation_F1 (a b b' c : ℂ) :
    ∃ f, IsAppellContinuation appellDomain1
      (fun p => regularizedAppellF1Series a b b' c p.1 p.2) f := by
  obtain ⟨f, hf, heq⟩ := exists_analyticOnNhd_eqOn_regularizedAppellF1Series a b b' c
  exact ⟨f, hf, heq.mono appellSimplex_subset_appellBidisc⟩

end Complex
