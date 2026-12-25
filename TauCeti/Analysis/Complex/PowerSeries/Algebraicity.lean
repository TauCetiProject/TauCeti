/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.Analysis.Analytic.Uniformizes
public import TauCeti.RingTheory.PowerSeries.ScaledIntegral
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.FieldTheory.RatFunc.Degree
import TauCeti.Analysis.Complex.PowerSeries.RankBound
import TauCeti.RingTheory.Algebraic.LinearIndependent
import TauCeti.RingTheory.LaurentSeries.RatFunc

/-!
# Arithmetic criteria for the algebraicity of power series

A power series with rational coefficients is algebraic over `ℚ(X)` as soon as it satisfies an
integrality condition and is uniformized, together with a rational function, along an analytic map
`φ` whose derivative at `0` exceeds, in absolute value, the reciprocal of the radius of the disc of
uniformization.

* `TauCeti.isAlgebraic_adjoin_of_uniformizes`: let `p ∈ ℚ(X)` be nonconstant and regular at `0`, and
  let `χ = X + O(X²)` be such that `p(χ)` and `f(χ)` are integral. If `p` and `f` are uniformized
  along `φ` by functions holomorphic on the open disc of radius `R`, where `φ` is analytic at `0`,
  `φ 0 = 0` and `1 < R |φ'(0)|`, then `f` is algebraic over `ℚ(p)`. Consequently `f` is algebraic
  over `ℚ(X)` (`TauCeti.isAlgebraic_ratFunc_of_uniformizes`).
* `TauCeti.isAlgebraic_ratFunc_of_integralSeries_of_uniformizes`: **André's criterion**, the case
  `p = χ = X`. A series `f ∈ ℤ⟦X⟧` is algebraic over `ℚ(X)` if `φ` and `f ∘ φ` are holomorphic on a
  disc of radius `R`, with `φ 0 = 0` and `1 < R |φ'(0)|`.

The proof applies the arithmetic rank bound `TauCeti.card_le_exp_one_mul_proximity_div_log` to the
powers `1, f, …, f ^ (m - 1)`. They have integral pullbacks and are uniformized by the powers of the
uniformization of `f`, while the bound depends only on `p` and `φ`. So only boundedly many of them
are linearly independent over `ℚ(p)`.

The conclusion is not that `f` is rational: `√(1 - 4X)` has integral coefficients and is uniformized
by `exp (4 z)` along `φ z = (1 - exp (8 z)) / 4`, with `|φ'(0)| = 2`. The strict inequality
`1 < R |φ'(0)|` cannot be weakened to `1 ≤ R |φ'(0)|`: for `φ z = z` and `R = 1`, the series
`∑ k, X ^ 2 ^ k` has integer coefficients and converges on the unit disc, but is transcendental.

## References

* F. Calegari, V. Dimitrov, Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math. Soc.
  38 (2025), Theorem 2.0.1, p. 635, and the end of §2.2, p. 639; §1.1.1, pp. 630–631, for André's
  criterion.
-/

public section

open Metric PowerSeries
open scoped IntermediateField LaurentSeries RatFunc

namespace TauCeti

/-- **Arithmetic algebraicity over `ℚ(p)`** (Calegari–Dimitrov–Tang, Theorem 2.0.1). Let `p ∈ ℚ(X)`
be nonconstant and regular at `0`, with expansion `pSeries`, and let `χ = X + O(X²)` be such that
`p(χ)` and `f(χ)` are integral. Let `φ` be analytic at `0` with `φ 0 = 0`. If `p` and `f` are
uniformized along `φ` by functions `g` and `u` holomorphic on the open disc of radius `R`, and
`1 < R |φ'(0)|`, then `f` is algebraic over `ℚ(p)`. -/
theorem isAlgebraic_adjoin_of_uniformizes {p : RatFunc ℚ} (hp : ¬∃ c, p = RatFunc.C c)
    {pSeries : ℚ⟦X⟧} (hreg : (pSeries : ℚ⸨X⸩) = p) {χ : ℚ⟦X⟧} (hχ₀ : coeff 0 χ = 0)
    (hχ₁ : coeff 1 χ = 1) (hpχ : IntegralSeries ℤ (pSeries.subst χ)) {f : ℚ⟦X⟧}
    (hfχ : IntegralSeries ℤ (f.subst χ)) {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    {R : ℝ} (hRφ : 1 < R * ‖deriv φ 0‖) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 R))
    (hpg : Uniformizes φ pSeries g) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 R))
    (hfu : Uniformizes φ f u) :
    IsAlgebraic ℚ⟮(p : ℚ⸨X⸩)⟯ (f : ℚ⸨X⸩) := by
  have hχs : HasSubst χ := .of_constantCoeff_zero' (by rwa [← coeff_zero_eq_constantCoeff_apply])
  -- shrink the disc, so that `g` is continuous up to the boundary
  have hφ' : 0 < ‖deriv φ 0‖ := (norm_nonneg _).lt_of_ne fun h0 ↦ by norm_num [← h0] at hRφ
  obtain ⟨r, hr, hrR⟩ := exists_between ((div_lt_iff₀ hφ').2 hRφ)
  have hrφ : 1 < r * ‖deriv φ 0‖ := (div_lt_iff₀ hφ').1 hr
  by_contra hf
  obtain ⟨m, hm⟩ := exists_nat_gt
    (Real.exp 1 * ValueDistribution.proximity g ⊤ r / Real.log (r * ‖deriv φ 0‖))
  refine hm.not_ge ?_
  simpa using card_le_exp_one_mul_proximity_div_log hp hreg hχ₀ hχ₁ hpχ
    (f := fun i : Fin m ↦ f ^ (i : ℕ)) (u := fun i ↦ u ^ (i : ℕ))
    (fun i ↦ by
      rw [subst_pow hχs, ← mem_scaledIntegralSeries_one (A := ℤ)]
      exact pow_mem (mem_scaledIntegralSeries_one.2 hfχ) _)
    (by
      simp only [PowerSeries.coe_pow]
      exact (Transcendental.linearIndependent_pow hf).comp _ Fin.val_injective)
    hφ hφ0 hrφ (hg.diffContOnCl_ball (closedBall_subset_ball hrR)) hpg
    (fun i ↦ (hu.pow _).mono (ball_subset_ball hrR.le)) fun i ↦ hfu.pow _

/-- **Arithmetic algebraicity over `ℚ(X)`** (Calegari–Dimitrov–Tang, Theorem 2.0.1): under the
hypotheses of `TauCeti.isAlgebraic_adjoin_of_uniformizes`, the series `f` is algebraic over
`ℚ(X)`. -/
theorem isAlgebraic_ratFunc_of_uniformizes {p : RatFunc ℚ} (hp : ¬∃ c, p = RatFunc.C c)
    {pSeries : ℚ⟦X⟧} (hreg : (pSeries : ℚ⸨X⸩) = p) {χ : ℚ⟦X⟧} (hχ₀ : coeff 0 χ = 0)
    (hχ₁ : coeff 1 χ = 1) (hpχ : IntegralSeries ℤ (pSeries.subst χ)) {f : ℚ⟦X⟧}
    (hfχ : IntegralSeries ℤ (f.subst χ)) {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (hφ0 : φ 0 = 0)
    {R : ℝ} (hRφ : 1 < R * ‖deriv φ 0‖) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 R))
    (hpg : Uniformizes φ pSeries g) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 R))
    (hfu : Uniformizes φ f u) :
    IsAlgebraic (RatFunc ℚ) (f : ℚ⸨X⸩) :=
  RatFunc.isAlgebraic_of_isAlgebraic_adjoin_coe <|
    isAlgebraic_adjoin_of_uniformizes hp hreg hχ₀ hχ₁ hpχ hfχ hφ hφ0 hRφ hg hpg hu hfu

/-- **André's algebraicity criterion** (Calegari–Dimitrov–Tang, §1.1.1). Let `f` be a power series
with integer coefficients and let `φ` be holomorphic on the open disc of radius `R`, with `φ 0 = 0`
and `1 < R |φ'(0)|`. If the germ of `f ∘ φ` at `0` extends to a holomorphic function `u` on that
disc, then `f` is algebraic over `ℚ(X)`. -/
theorem isAlgebraic_ratFunc_of_integralSeries_of_uniformizes {f : ℚ⟦X⟧} (hf : IntegralSeries ℤ f)
    {R : ℝ} {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 R)) (hφ0 : φ 0 = 0)
    (hRφ : 1 < R * ‖deriv φ 0‖) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u (ball 0 R))
    (hfu : Uniformizes φ f u) :
    IsAlgebraic (RatFunc ℚ) (f : ℚ⸨X⸩) := by
  have hφa : AnalyticAt ℂ φ 0 := hφ.analyticAt <| ball_mem_nhds 0 <|
    pos_of_mul_pos_left (zero_lt_one.trans hRφ) (norm_nonneg _)
  refine isAlgebraic_ratFunc_of_uniformizes (p := RatFunc.X) (pSeries := X) (χ := X) ?_
    (by simp) (by simp) (by simp) ?_ ?_ hφa hφ0 hRφ hφ (uniformizes_X φ) hu hfu
  · rintro ⟨c, hc⟩
    have := congrArg RatFunc.intDegree hc
    rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
    exact one_ne_zero this
  · rw [X_subst, ← mem_scaledIntegralSeries_one (A := ℤ)]
    exact (tangentIntegralSeries_X (A := ℤ) (1 : ℚ)).mem_scaledIntegralSeries (one_mem _)
  · rwa [X_subst]

end TauCeti
