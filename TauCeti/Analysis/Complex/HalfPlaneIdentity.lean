/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex

/-!
# Identity theorem and gluing on half-planes

Functions holomorphic on the right half-plane `Re s > a` that agree on some right half-plane
`Re s > b` agree throughout `Re s > a`; functions holomorphic on the left half-plane `Re s < a`
that agree on a strip `b < Re s < a` agree throughout `Re s < a`. The codomain is any complete
complex normed space.

Conversely, a function analytic on a vertical strip and a function analytic on a right half-plane
that agree where both are defined glue to one function analytic on the union
(`TauCeti.exists_analyticOnNhd_glue`).
-/

public section

open Set

/-- **Identity theorem on a right half-plane.** Two functions holomorphic on `Re s > a` that
agree on some right half-plane `Re s > b` agree throughout `Re s > a`. -/
theorem DifferentiableOn.eqOn_of_eqOn_re_gt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f g : ℂ → E} {a b : ℝ}
    (hf : DifferentiableOn ℂ f {s | a < s.re}) (hg : DifferentiableOn ℂ g {s | a < s.re})
    (hfg : EqOn f g {s | b < s.re}) : EqOn f g {s | a < s.re} := by
  have hopen (c : ℝ) : IsOpen {s : ℂ | c < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (hf.analyticOnNhd (hopen a)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (hopen a)) (convex_halfSpace_re_gt a).isPreconnected
    (z₀ := ((max a b + 1 : ℝ) : ℂ)) ?_ (hfg.eventuallyEq_of_mem ((hopen b).mem_nhds ?_)) <;>
    simp <;> grind

/-- **Identity theorem on a left half-plane.** Two functions holomorphic on `Re s < a` that agree
on a strip `b < Re s < a` agree throughout `Re s < a`. -/
theorem DifferentiableOn.eqOn_of_eqOn_re_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f g : ℂ → E} {a b : ℝ} (hab : b < a)
    (hf : DifferentiableOn ℂ f {s | s.re < a}) (hg : DifferentiableOn ℂ g {s | s.re < a})
    (hfg : EqOn f g {s | b < s.re ∧ s.re < a}) : EqOn f g {s | s.re < a} := by
  have hopen (c : ℝ) : IsOpen {s : ℂ | s.re < c} := isOpen_lt Complex.continuous_re continuous_const
  have hstrip : IsOpen {s : ℂ | b < s.re ∧ s.re < a} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (hopen a)
  refine (hf.analyticOnNhd (hopen a)).eqOn_of_preconnected_of_eventuallyEq
    (hg.analyticOnNhd (hopen a)) (convex_halfSpace_re_lt a).isPreconnected
    (z₀ := (((a + b) / 2 : ℝ) : ℂ)) ?_ (hfg.eventuallyEq_of_mem (hstrip.mem_nhds ?_)) <;>
    simp <;> grind

namespace TauCeti

/-- Gluing two analytic functions along a vertical strip where they agree: if `Q` is analytic on
`θ < re s < σ₂`, `G` is analytic on `α < re s`, and they agree on `max α θ < re s < σ₂` with
`max α θ < σ₂`, then there is a function analytic on `θ < re s` that agrees with `G` on
`max α θ < re s`. -/
theorem exists_analyticOnNhd_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Q G : ℂ → E} {α θ σ₂ : ℝ} (hασ : max α θ < σ₂)
    (hQ : ∀ s : ℂ, θ < s.re → s.re < σ₂ → AnalyticAt ℂ Q s)
    (hG : ∀ s : ℂ, α < s.re → AnalyticAt ℂ G s)
    (hQG : ∀ s : ℂ, max α θ < s.re → s.re < σ₂ → Q s = G s) :
    ∃ P : ℂ → E, AnalyticOnNhd ℂ P {s | θ < s.re} ∧ EqOn G P {s | max α θ < s.re} := by
  classical
  refine ⟨fun s ↦ if s.re < σ₂ then Q s else G s, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases lt_or_ge s.re σ₂ with h2 | h2
    · refine (hQ s hs h2).congr ?_
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h2] with z hz
      simp [hz]
    · have hlt : max α θ < s.re := hασ.trans_le h2
      refine (hG s ((le_max_left _ _).trans_lt hlt)).congr ?_
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hlt] with z hz
      split_ifs with hz2
      · exact (hQG z hz hz2).symm
      · rfl
  · dsimp only
    split_ifs with h2
    · exact (hQG s hs h2).symm
    · rfl

end TauCeti
