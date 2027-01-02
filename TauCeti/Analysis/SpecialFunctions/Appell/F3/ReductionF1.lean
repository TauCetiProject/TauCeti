/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.F1.PrincipalBranch
import TauCeti.Analysis.SpecialFunctions.Appell.Analytic
import TauCeti.Analysis.SpecialFunctions.Appell.F1.Joint
import TauCeti.Analysis.SpecialFunctions.Appell.GaussExpansion
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations

/-!
# The reduction of Appell's `F₃` series to `F₁`

For `α′ = γ - α` Appell's `F₃` reduces to `F₁` (DLMF 16.16.4):

```text
𝐅₃(α, γ - α; β, β′; γ; x, y) = (1 - y)^(-β′) 𝐅₁(α; β, β′; γ; x, y / (y - 1)).
```

It is proved here for the series of `𝐅₃` on the whole bidisc `‖x‖ < 1`, `‖y‖ < 1`, for all complex
parameters, with the principal branch of `𝐅₁` on the right: for `‖y‖ < 1` the point `y / (y - 1)`
may have any norm, but its real part is less than `1/2`. Where `‖y‖ < 1/3` also `𝐅₁` is given by
its series; both sides are then expanded in powers of `x`, with Gauss functions of `y` as
coefficients, and Pfaff's transformation identifies the terms. Both sides are analytic on the
bidisc, so the identity theorem gives the rest.

## Main results

* `Complex.regularizedAppellF3Series_reduction_16_16_4`: the reduction of `𝐅₃`.
* `Complex.appellF3Series_reduction_16_16_4`: the reduction of `F₃`.

## References

* NIST *Digital Library of Mathematical Functions*, 16.16.4, <https://dlmf.nist.gov/16.16.E4>.

The expansions in Gauss functions and the use of Pfaff's transformation follow B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), file
`DLMF/GeneralizedHypergeometric/Appell/EulerIntegrals.lean` (`appellF3_reduction_appellF1`), there
near the origin and for `γ` not a nonpositive integer.
-/

public section

open Filter Set
open scoped Topology

namespace Complex

/-- The reduction of `𝐅₃` to `𝐅₁` where the series of `𝐅₁` converges as well. -/
private theorem regularizedAppellF3Series_eq_of_norm_div_lt_one (a b b' c : ℂ) {x y : ℂ}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hy' : ‖y / (y - 1)‖ < 1) :
    regularizedAppellF3Series a (c - a) b b' c x y =
      (1 - y) ^ (-b') * regularizedAppellF1 a b b' c x (y / (y - 1)) := by
  rw [regularizedAppellF1_eq_series a b b' c (mem_appellBidisc.2 ⟨hx, hy'⟩),
    regularizedAppellF1Series_swap, regularizedAppellF3Series_swap]
  -- expand both sides in powers of `x`
  refine (hasSum_regularizedAppellF3Series_fiber (c - a) a b' b c
    (mem_appellBidisc.2 ⟨hy, hx⟩)).unique ?_
  refine ((hasSum_regularizedAppellF1Series_fiber a b' b c
    (mem_appellBidisc.2 ⟨hy', hx⟩)).mul_left ((1 - y) ^ (-b'))).congr_fun fun n ↦ ?_
  rw [← regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hy,
    ← regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hy',
    regularizedGaussHypergeometric_comm (c - a),
    regularizedGaussHypergeometric_pfaff _ _ _ (one_sub_mem_slitPlane_of_norm_lt_one hy),
    show c + n - (c - a) = a + n by ring, regularizedGaussHypergeometric_comm b']
  ring

/-- **Reduction of `𝐅₃` to `𝐅₁`** (DLMF 16.16.4): on the bidisc `‖x‖ < 1`, `‖y‖ < 1` and for all
parameters, the series `𝐅₃(α, γ - α; β, β′; γ; x, y)` is
`(1 - y)^(-β′) 𝐅₁(α; β, β′; γ; x, y / (y - 1))`, with the principal branches of the power and of
`𝐅₁`. -/
theorem regularizedAppellF3Series_reduction_16_16_4 (a b b' c : ℂ) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    regularizedAppellF3Series a (c - a) b b' c x y =
      (1 - y) ^ (-b') * regularizedAppellF1 a b b' c x (y / (y - 1)) := by
  have hg : AnalyticOnNhd ℂ (fun p : ℂ × ℂ ↦
      (1 - p.2) ^ (-b') * regularizedAppellF1 a b b' c p.1 (p.2 / (p.2 - 1))) appellBidisc := by
    intro p hp
    have hp1 := mem_appellDomain1.1 (appellBidisc_subset_appellDomain1 hp)
    have hp2 : p.2 - 1 ≠ 0 := by
      rw [← neg_sub, neg_ne_zero]
      exact slitPlane_ne_zero hp1.2
    refine ((analyticAt_const.sub analyticAt_snd).cpow analyticAt_const hp1.2).mul
      (AnalyticAt.regularizedAppellF1 analyticAt_const analyticAt_const analyticAt_const
        analyticAt_const analyticAt_fst
        (analyticAt_snd.div (analyticAt_snd.sub analyticAt_const) hp2) ?_)
    exact mem_appellDomain1.2 ⟨hp1.1, one_sub_div_sub_one_mem_slitPlane hp1.2⟩
  have hconv : Convex ℝ appellBidisc := by
    have : appellBidisc = Metric.ball (0 : ℂ) 1 ×ˢ Metric.ball (0 : ℂ) 1 := by ext p; simp
    rw [this]
    exact (convex_ball _ _).prod (convex_ball _ _)
  have hf := analyticOnNhd_regularizedAppellF3Series a (c - a) b b' c
  refine hf.eqOn_of_preconnected_of_eventuallyEq hg hconv.isPreconnected (z₀ := (0, 0)) (by simp)
    ?_ h
  -- near the origin both series converge
  have hlim : ContinuousAt (fun p : ℂ × ℂ ↦ ‖p.2 / (p.2 - 1)‖) (0, 0) :=
    (continuousAt_snd.div (continuousAt_snd.sub continuousAt_const) (by simp)).norm
  filter_upwards [isOpen_appellBidisc.mem_nhds (x := ((0, 0) : ℂ × ℂ)) (by simp),
    hlim.eventually_lt_const (u := 1) (by simp)] with p hp hp'
  rw [mem_appellBidisc] at hp
  exact regularizedAppellF3Series_eq_of_norm_div_lt_one a b b' c hp.1 hp.2 hp'

/-- **Reduction of `F₃` to `F₁`** (DLMF 16.16.4) on the bidisc `‖x‖ < 1`, `‖y‖ < 1`:
`F₃(α, γ - α; β, β′; γ; x, y) = (1 - y)^(-β′) F₁(α; β, β′; γ; x, y / (y - 1))`. If `γ` is a
nonpositive integer, both sides are `0` by convention. -/
theorem appellF3Series_reduction_16_16_4 (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    appellF3Series a (c - a) b b' c x y =
      (1 - y) ^ (-b') * appellF1 a b b' c x (y / (y - 1)) := by
  rw [appellF3Series_def, appellF1_def, regularizedAppellF3Series_reduction_16_16_4 a b b' c h]
  ring

end Complex
