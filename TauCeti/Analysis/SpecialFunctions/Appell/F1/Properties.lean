/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.PrincipalBranch
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Conjugation and values on the axes for the principal branch of `F₁`

The series identities `Complex.regularizedAppellF1Series_conj` and
`Complex.regularizedAppellF1Series_zero` extend from the bidisc to the principal branch
`Complex.regularizedAppellF1` on `Complex.appellDomain1` by uniqueness of analytic continuation,
and hold for all parameters and all `(x, y)`, since both sides vanish off the domain:

* conjugation: `𝐅₁` at conjugate parameters and variables is the conjugate of `𝐅₁`;
* the values on the axes, `𝐅₁(α; β, β′; γ; x, 0) = 𝐅(α, β; γ; x)` and
  `𝐅₁(α; β, β′; γ; 0, y) = 𝐅(α, β′; γ; y)`, with the principal Gauss function `𝐅`; both sides
  vanish on the cut.

Multiplying by `Γ(γ)` gives the same identities for `F₁ = Γ(γ) 𝐅₁`.

## Main results

* `Complex.regularizedAppellF1_conj`, `Complex.appellF1_conj`: conjugation.
* `Complex.regularizedAppellF1_zero`, `Complex.regularizedAppellF1_zero_left`,
  `Complex.appellF1_zero`, `Complex.appellF1_zero_left`: the values on the axes.

## References

* K. Matsumoto, Appell and Lauricella hypergeometric functions, Chapter 3 of
  *Encyclopedia of Special Functions: The Askey–Bateman Project*, Vol. II, 2020, §3.3.
-/

public section

open ComplexConjugate

namespace Complex

/-- **Conjugation**: `𝐅₁` at conjugate parameters and variables is the conjugate of `𝐅₁`, for all
parameters and all `(x, y)`. -/
theorem regularizedAppellF1_conj (a b b' c x y : ℂ) :
    regularizedAppellF1 (conj a) (conj b) (conj b') (conj c) (conj x) (conj y) =
      conj (regularizedAppellF1 a b b' c x y) := by
  have hc (w : ℂ) : 1 - conj w ∈ slitPlane ↔ 1 - w ∈ slitPlane := by
    simpa using conj_mem_slitPlane (z := 1 - w)
  have hmem {p : ℂ × ℂ} : (conj p.1, conj p.2) ∈ appellDomain1 ↔ p ∈ appellDomain1 := by
    simp only [mem_appellDomain1, hc]
  -- `p ↦ conj 𝐅₁(α; β, β′; γ; conj p)` continues the series at the conjugate parameters
  set F : ℂ × ℂ → ℂ := fun p ↦ regularizedAppellF1 a b b' c p.1 p.2
  have hg : IsAppellContinuation appellDomain1
      (fun p ↦ regularizedAppellF1Series (conj a) (conj b) (conj b') (conj c) p.1 p.2)
      (star ∘ F ∘ star) := by
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have h := ((isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd (star p)
        (by simpa [star_def] using hmem.2 hp)).star_star
      rwa [star_star] at h
    · have hb : (conj p.1, conj p.2) ∈ appellBidisc := by
        simpa using appellSimplex_subset_appellBidisc hp
      simp only [Function.comp_apply, F, Prod.fst_star, Prod.snd_star, star_def]
      rw [regularizedAppellF1_eq_series _ _ _ _ hb, ← regularizedAppellF1Series_conj, conj_conj,
        conj_conj]
  have h := hg.regularizedAppellF1_eq_of_eq_zero (fun p hp ↦ by
    simp [F, regularizedAppellF1_of_notMem_appellDomain1 (mt hmem.1 hp)])
    (conj x, conj y)
  simpa [F, star_def] using h

/-- **Conjugation** for the classical principal branch: `F₁` at conjugate parameters and
variables is the conjugate of `F₁`. -/
theorem appellF1_conj (a b b' c x y : ℂ) :
    appellF1 (conj a) (conj b) (conj b') (conj c) (conj x) (conj y) =
      conj (appellF1 a b b' c x y) := by
  simp only [appellF1_def, map_mul, regularizedAppellF1_conj, Gamma_conj]

/-- **The value on the axis `y = 0`**: `𝐅₁(α; β, β′; γ; x, 0) = 𝐅(α, β; γ; x)` for every `x`. Both
sides are `0` on the cut `x ∈ [1, ∞)`. -/
theorem regularizedAppellF1_zero (a b b' c x : ℂ) :
    regularizedAppellF1 a b b' c x 0 = regularizedGaussHypergeometric a b c x := by
  by_cases hx : 1 - x ∈ slitPlane
  · have h0 : (1 : ℂ) - 0 ∈ slitPlane := by simp [one_mem_slitPlane]
    refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
      (f := fun w ↦ regularizedAppellF1 a b b' c w 0) (fun w hw ↦ ?_)
      (analyticOnNhd_regularizedGaussHypergeometric a b c) (fun w hw ↦ ?_) hx
    · exact AnalyticAt.comp (g := fun p : ℂ × ℂ ↦ regularizedAppellF1 a b b' c p.1 p.2)
        (f := fun w ↦ (w, (0 : ℂ)))
        ((isAppellContinuation_regularizedAppellF1 a b b' c).analyticOnNhd (w, 0)
          (mem_appellDomain1.2 ⟨hw, h0⟩)) (analyticAt_id.prod analyticAt_const)
    · have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      dsimp only
      rw [regularizedAppellF1_eq_series _ _ _ _ (mem_appellBidisc.2 ⟨hw', by simp⟩),
        regularizedAppellF1Series_zero,
        regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw']
  · rw [regularizedAppellF1_of_notMem_appellDomain1 (by simp [hx]),
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hx]

/-- **The value on the axis `x = 0`**: `𝐅₁(α; β, β′; γ; 0, y) = 𝐅(α, β′; γ; y)` for every `y`. -/
theorem regularizedAppellF1_zero_left (a b b' c y : ℂ) :
    regularizedAppellF1 a b b' c 0 y = regularizedGaussHypergeometric a b' c y := by
  rw [regularizedAppellF1_swap, regularizedAppellF1_zero]

/-- **The value on the axis `y = 0`** for the classical principal branch:
`F₁(α; β, β′; γ; x, 0) = F(α, β; γ; x)` for every `x`. -/
theorem appellF1_zero (a b b' c x : ℂ) :
    appellF1 a b b' c x 0 = gaussHypergeometric a b c x := by
  rw [appellF1_def, regularizedAppellF1_zero, gaussHypergeometric_def]

/-- **The value on the axis `x = 0`** for the classical principal branch:
`F₁(α; β, β′; γ; 0, y) = F(α, β′; γ; y)` for every `y`. -/
theorem appellF1_zero_left (a b b' c y : ℂ) :
    appellF1 a b b' c 0 y = gaussHypergeometric a b' c y := by
  rw [appellF1_def, regularizedAppellF1_zero_left, gaussHypergeometric_def]

end Complex
