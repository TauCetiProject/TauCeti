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
# Identity theorem on a right half-plane

Functions holomorphic on the right half-plane `Re s > a` that agree on some right half-plane
`Re s > b` agree throughout `Re s > a` (`DifferentiableOn.eqOn_of_eqOn_re_gt`). Two functions
`f g : ℂ → ℂ → E` that are entire in each variable separately and agree on the wedge
`b₀ < b.re` and `b.re + r < c.re` are equal everywhere
(`TauCeti.eq_of_differentiable₂_of_eqOn_wedge`). The codomain is any complete complex normed space.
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

namespace TauCeti

/-- **Two-variable half-plane identity theorem.** Two functions `ℂ → ℂ → E` that are entire in
each variable separately and agree on the wedge `b₀ < b.re` and `b.re + r < c.re` are equal
everywhere. -/
theorem eq_of_differentiable₂_of_eqOn_wedge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f g : ℂ → ℂ → E} (b₀ r : ℝ)
    (hf₁ : ∀ c, Differentiable ℂ fun b => f b c)
    (hg₁ : ∀ c, Differentiable ℂ fun b => g b c)
    (hf₂ : ∀ b, Differentiable ℂ fun c => f b c)
    (hg₂ : ∀ b, Differentiable ℂ fun c => g b c)
    (hfg : ∀ {b c : ℂ}, b₀ < b.re → b.re + r < c.re → f b c = g b c) :
    f = g := by
  funext b c
  have step_c {b' : ℂ} (hb' : b₀ < b'.re) (c' : ℂ) : f b' c' = g b' c' :=
    (hf₂ b').differentiableOn.eqOn_of_eqOn_re_gt (hg₂ b').differentiableOn
      (a := c'.re - 1) (b := b'.re + r) (fun _ hw => hfg hb' hw)
      (by simp only [mem_ofPred_eq]; grind)
  exact (hf₁ c).differentiableOn.eqOn_of_eqOn_re_gt (hg₁ c).differentiableOn
    (a := b.re - 1) (b := b₀) (fun _ hw => step_c hw c)
    (by simp only [mem_ofPred_eq]; grind)

end TauCeti
