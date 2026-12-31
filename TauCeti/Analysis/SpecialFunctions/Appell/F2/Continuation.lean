/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Continuation
public import TauCeti.Analysis.SpecialFunctions.Appell.Series
import TauCeti.Analysis.SpecialFunctions.Appell.Contiguous
import TauCeti.Analysis.SpecialFunctions.Appell.F2.EulerIntegral

/-!
# Principal continuation of the regularized Appell series `𝐅₂`

For all complex parameters, the regularized series `𝐅₂(α; β, β′; γ, γ′; x, y)` extends
analytically from the simplex `‖x‖ + ‖y‖ < 1` to `Complex.appellDomain2`, the set of `(x, y)` with
`1 - u x - v y` off `(-∞, 0]` for all `u, v ∈ [0, 1]` (`Complex.exists_isAppellContinuation_F2`). By
`Complex.IsAppellContinuation.eqOn_appellDomain2` any two such continuations agree on the principal
domain, also when `γ` or `γ′` is a pole of `Γ`.

For `0 < re β < re γ` the continuation is the single integral `Complex.appellF2GaussIntegral`,
which needs no condition on `β′` and `γ′`. The contiguous relations
`Complex.regularizedAppellF2Series_shift_b` and `Complex.regularizedAppellF2Series_shift_c_sub_b`
reduce the general case to this region: the first raises `β`, and the second raises `γ - β` and
does not lower `β`. Their coefficients are polynomials in `x`, so no parameter is excluded.
`Complex.appellF2_shift_induction_on` is the corresponding induction principle for properties of
the five parameters.

## References

* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Thm. 3.4.1 (Euler's integral) and Remark 3.8.3
  (contiguous relations).
-/

public section

open Set

namespace Complex

/-- Induction on the parameters of Appell's `F₂` using the shifts in `b` and `c - b`. It suffices
to prove the property for `0 < re b < re c`, to reduce `re b ≤ 0` by raising `b`, and to reduce
`0 < re b` with `re c ≤ re b` by raising `c - b`. The parameters `b'` and `c'` stay fixed. -/
theorem appellF2_shift_induction_on {P : ℂ → ℂ → ℂ → ℂ → ℂ → Prop} (a b b' c c' : ℂ)
    (strip : ∀ a b c : ℂ, 0 < b.re → b.re < c.re → P a b b' c c')
    (shift_b : ∀ a b c : ℂ, b.re ≤ 0 →
      P a (b + 1) b' c c' → P (a + 1) (b + 1) b' (c + 1) c' → P a b b' c c')
    (shift_c_sub_b : ∀ a b c : ℂ, 0 < b.re → c.re ≤ b.re →
      P a b b' (c + 1) c' → P (a + 1) (b + 1) b' (c + 2) c' → P a b b' c c') :
    P a b b' c c' := by
  -- first raise `re b`; only then choose how many shifts of `c - b` are needed
  suffices pos : ∀ a b c : ℂ, 0 < b.re → P a b b' c c' by
    obtain ⟨m, hm⟩ := exists_nat_gt (-b.re)
    induction m generalizing a b c with
    | zero => exact pos a b c (by simpa using hm)
    | succ m ih =>
      rcases lt_or_ge 0 b.re with hb | hb
      · exact pos a b c hb
      have hb₁ : -(b + 1).re < m := by
        rw [Nat.cast_succ] at hm
        simp only [add_re, one_re]
        linarith
      exact shift_b a b c hb (ih _ _ _ hb₁) (ih _ _ _ hb₁)
  intro a b c hb
  obtain ⟨n, hn⟩ := exists_nat_gt (b.re - c.re)
  induction n generalizing a b c with
  | zero => exact strip a b c hb (by simpa using hn)
  | succ n ih =>
    rcases lt_or_ge b.re c.re with hbc | hbc
    · exact strip a b c hb hbc
    rw [Nat.cast_succ] at hn
    refine shift_c_sub_b a b c hb hbc (ih _ _ _ hb ?_) (ih _ _ _ ?_ ?_) <;>
      simp only [add_re, one_re, re_ofNat] <;> linarith

/-- The property that a function on `appellSimplex` extends analytically to `appellDomain2` passes
through a linear relation with two terms and coefficients analytic on `appellDomain2`. -/
private theorem exists_isAppellContinuation_of_two_terms {s s₀ s₁ u v : ℂ × ℂ → ℂ}
    (hu : AnalyticOnNhd ℂ u appellDomain2) (hv : AnalyticOnNhd ℂ v appellDomain2)
    (h₀ : ∃ f, IsAppellContinuation appellDomain2 s₀ f)
    (h₁ : ∃ f, IsAppellContinuation appellDomain2 s₁ f)
    (hs : EqOn s (fun p => u p * s₀ p + v p * s₁ p) appellSimplex) :
    ∃ f, IsAppellContinuation appellDomain2 s f := by
  obtain ⟨f, hf⟩ := h₀
  obtain ⟨g, hg⟩ := h₁
  refine ⟨fun p => u p * f p + v p * g p,
    (hu.mul hf.analyticOnNhd).add (hv.mul hg.analyticOnNhd), fun p hp => ?_⟩
  simpa only [hf.eqOn_appellSimplex hp, hg.eqOn_appellSimplex hp] using (hs hp).symm

/-- For all complex parameters, the regularized Appell `F₂` series admits an analytic
continuation from `appellSimplex` to `appellDomain2`. -/
theorem exists_isAppellContinuation_F2 (a b b' c c' : ℂ) :
    ∃ f, IsAppellContinuation appellDomain2
      (fun p => regularizedAppellF2Series a b b' c c' p.1 p.2) f := by
  induction a, b, b', c, c' using appellF2_shift_induction_on with
  | strip a b c hb hbc => exact ⟨_, isAppellContinuation_appellF2GaussIntegral a b' c' hb hbc⟩
  | shift_b a b c _ h₀ h₁ =>
    refine exists_isAppellContinuation_of_two_terms (u := fun _ => 1) (v := fun p => -(a * p.1))
      analyticOnNhd_const (analyticOnNhd_const.mul analyticOnNhd_fst).neg h₀ h₁ fun p hp => ?_
    dsimp only
    rw [regularizedAppellF2Series_shift_b a b b' c c' hp]
    ring
  | shift_c_sub_b a b c _ _ h₀ h₁ =>
    exact exists_isAppellContinuation_of_two_terms (u := fun _ => c) (v := fun p => a * b * p.1)
      analyticOnNhd_const (analyticOnNhd_const.mul analyticOnNhd_fst) h₀ h₁
      fun _ hp => regularizedAppellF2Series_shift_c_sub_b a b b' c c' hp

end Complex
