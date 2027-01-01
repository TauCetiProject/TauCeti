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
`Complex.appell_shift_induction_on` applies to the pair `(β, γ)` with `α` universally quantified.

## References

* K. Matsumoto, *Appell and Lauricella hypergeometric functions*, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), *Encyclopedia of Special Functions: The Askey–Bateman Project*,
  Vol. II, Cambridge University Press, 2020, Thm. 3.4.1 (Euler's integral) and Remark 3.8.3
  (contiguous relations).
-/

public section

namespace Complex

/-- For all complex parameters, the regularized Appell `F₂` series admits an analytic
continuation from `appellSimplex` to `appellDomain2`. -/
theorem exists_isAppellContinuation_F2 (a b b' c c' : ℂ) :
    ∃ f, IsAppellContinuation appellDomain2
      (fun p => regularizedAppellF2Series a b b' c c' p.1 p.2) f := by
  induction b, c using appell_shift_induction_on generalizing a with
  | strip b c hb hbc => exact ⟨_, isAppellContinuation_appellF2GaussIntegral a b' c' hb hbc⟩
  | shift_b b c _ h₀ h₁ =>
    obtain ⟨f, hf⟩ := h₀ a
    obtain ⟨g, hg⟩ := h₁ (a + 1)
    refine ⟨_, hf.linearCombination hg (u := fun _ => 1) (v := fun p => -(a * p.1))
      analyticOnNhd_const (analyticOnNhd_const.mul analyticOnNhd_fst).neg fun p hp => ?_⟩
    dsimp only
    rw [regularizedAppellF2Series_shift_b a b b' c c' hp]
    ring
  | shift_c_sub_b b c _ _ h₀ h₁ =>
    obtain ⟨f, hf⟩ := h₀ a
    obtain ⟨g, hg⟩ := h₁ (a + 1)
    exact ⟨_, hf.linearCombination hg (u := fun _ => c) (v := fun p => a * b * p.1)
      analyticOnNhd_const (analyticOnNhd_const.mul analyticOnNhd_fst)
      fun _ hp => regularizedAppellF2Series_shift_c_sub_b a b b' c c' hp⟩

end Complex
