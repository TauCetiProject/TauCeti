/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Derivatives and the differential equation of the principal Gauss function

On the cut plane `1 - z ∈ slitPlane`, the principal branches `𝐅(a, b; c; z)`
(`Complex.regularizedGaussHypergeometric`) and `F(a, b; c; z) = Γ(c) 𝐅(a, b; c; z)`
(`Complex.gaussHypergeometric`) satisfy, for all complex parameters,

```text
(dⁿ/dzⁿ) 𝐅(a, b; c; z) = (a)ₙ (b)ₙ 𝐅(a + n, b + n; c + n; z),                  (DLMF 15.5.1–15.5.2)
(dⁿ/dzⁿ) F(a, b; c; z) = ((a)ₙ (b)ₙ / (c)ₙ) F(a + n, b + n; c + n; z),
z (1 − z) w'' + (c − (a + b + 1) z) w' − a b w = 0    for w = 𝐅(a, b; c; ·), F(a, b; c; ·).
                                                                                   (DLMF 15.10.1)
```

The derivative formulas also hold on the ray `[1, ∞)`, where both sides vanish because
the functions are zero along the ray and it has no isolated points.

The formulas for `F` need no hypothesis on `c`: at `c ∈ {0, -1, -2, …}` both sides are `0`,
through Mathlib's value `Γ(-k) = 0` and the convention `x / 0 = 0`. The equation makes
`𝐅(a, b; c; ·)` a solution on the whole cut plane, so the results on solutions of 15.10.1 on open
sets (Abel's identity, the span criterion) apply to it on every open subset of the cut plane, not
only inside the unit disk.

The formulas for `𝐅` are the identities for Mathlib's series `Complex.regularizedGaussHGFun` on the
unit disk (`Complex.deriv_regularizedGaussHGFun`, `Complex.regularizedGaussHGFun_ode`), continued
to the cut plane, where `𝐅` and its derivatives are holomorphic; those for `F` follow from
`F = Γ(c) 𝐅` and `1 / Γ(c) = (c)ₙ / Γ(c + n)`, which holds at the poles of `Γ` too.

## Main results

* `Complex.hasDerivAt_regularizedGaussHypergeometric`,
  `Complex.deriv_regularizedGaussHypergeometric`: the regularized DLMF 15.5.1.
* `Complex.iteratedDeriv_regularizedGaussHypergeometric`: the regularized DLMF 15.5.2.
* `Complex.hasDerivAt_gaussHypergeometric`, `Complex.deriv_gaussHypergeometric`: DLMF 15.5.1.
* `Complex.iteratedDeriv_gaussHypergeometric`: DLMF 15.5.2.
* `Complex.regularizedGaussHypergeometric_hypergeometricEquation`,
  `Complex.gaussHypergeometric_hypergeometricEquation`: DLMF 15.10.1 on the cut plane.

## References

* NIST *Digital Library of Mathematical Functions*, 15.5.1, 15.5.2 and 15.10.1,
  <https://dlmf.nist.gov/15.5.E1>, <https://dlmf.nist.gov/15.5.E2>,
  <https://dlmf.nist.gov/15.10.E1>.
* N. N. Lebedev, *Special Functions and Their Applications*, (9.2.2)–(9.2.3), p. 241, and
  (9.2.16), p. 243.
-/

public section

open Filter Topology

namespace Complex

/-- **DLMF 15.5.1**, regularized: at every `z`, the derivative of `𝐅(a, b; c; ·)` is
`a b 𝐅(a + 1, b + 1; c + 1; ·)`, for all complex parameters. -/
theorem deriv_regularizedGaussHypergeometric (a b c : ℂ) (z : ℂ) :
    deriv (regularizedGaussHypergeometric a b c) z =
      a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z := by
  by_cases hz : 1 - z ∈ slitPlane
  swap
  · rw [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz, mul_zero]
    exact deriv_zero_of_frequently_const <| (frequently_one_sub_notMem_slitPlane hz).mono
      fun _ hw => regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hw
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (g := fun w => a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) w)
    ((analyticOnNhd_regularizedGaussHypergeometric a b c).deriv)
    (fun w hw => analyticAt_const.mul
      (analyticOnNhd_regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) w hw))
    (fun w hw => ?_) hz
  dsimp only
  rw [(regularizedGaussHypergeometric_eventuallyEq_regularizedGaussHGFun a b c hw).deriv_eq,
    deriv_regularizedGaussHGFun a b c (mem_ball_zero_iff.mp hw),
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ (mem_ball_zero_iff.mp hw)]

/-- **DLMF 15.5.1**, regularized, in `HasDerivAt` form: on the cut plane, `𝐅(a, b; c; ·)` has
derivative `a b 𝐅(a + 1, b + 1; c + 1; z)` at `z`, for all complex parameters. -/
theorem hasDerivAt_regularizedGaussHypergeometric (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (regularizedGaussHypergeometric a b c)
      (a * b * regularizedGaussHypergeometric (a + 1) (b + 1) (c + 1) z) z := by
  rw [← deriv_regularizedGaussHypergeometric a b c z]
  exact (analyticOnNhd_regularizedGaussHypergeometric a b c z hz).differentiableAt.hasDerivAt

/-- **DLMF 15.5.2**, regularized: at every `z`, the `n`-th derivative of `𝐅(a, b; c; ·)` is
`(a)ₙ (b)ₙ 𝐅(a + n, b + n; c + n; ·)`, for all complex parameters. -/
theorem iteratedDeriv_regularizedGaussHypergeometric (a b c : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (regularizedGaussHypergeometric a b c) z =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
        regularizedGaussHypergeometric (a + n) (b + n) (c + n) z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih, deriv_const_mul_field,
      deriv_regularizedGaussHypergeometric, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    rw [Nat.cast_succ, ← add_assoc, ← add_assoc, ← add_assoc]
    ring

/-- **DLMF 15.5.2**: at every `z`, the `n`-th derivative of `F(a, b; c; ·)` is
`((a)ₙ (b)ₙ / (c)ₙ) F(a + n, b + n; c + n; ·)`. This holds for all complex parameters: at
`c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem iteratedDeriv_gaussHypergeometric (a b c : ℂ) (n : ℕ) (z : ℂ) :
    iteratedDeriv n (gaussHypergeometric a b c) z =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b / (ascPochhammer ℂ n).eval c *
        gaussHypergeometric (a + n) (b + n) (c + n) z := by
  simp only [funext (gaussHypergeometric_def a b c), iteratedDeriv_const_mul_field,
    iteratedDeriv_regularizedGaussHypergeometric a b c n z, gaussHypergeometric_def,
    Gamma_eq_Gamma_add_div_ascPochhammer n c]
  ring

/-- **DLMF 15.5.1**: at every `z`, the derivative of `F(a, b; c; ·)` is
`(a b / c) F(a + 1, b + 1; c + 1; ·)`. This holds for all complex parameters: at
`c ∈ {0, -1, -2, …}` both sides are `0`. -/
theorem deriv_gaussHypergeometric (a b c : ℂ) (z : ℂ) :
    deriv (gaussHypergeometric a b c) z =
      a * b / c * gaussHypergeometric (a + 1) (b + 1) (c + 1) z := by
  simpa using iteratedDeriv_gaussHypergeometric a b c 1 z

/-- **DLMF 15.5.1** in `HasDerivAt` form: on the cut plane, `F(a, b; c; ·)` has derivative
`(a b / c) F(a + 1, b + 1; c + 1; z)` at `z`, for all complex parameters. -/
theorem hasDerivAt_gaussHypergeometric (a b c : ℂ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    HasDerivAt (gaussHypergeometric a b c)
      (a * b / c * gaussHypergeometric (a + 1) (b + 1) (c + 1) z) z := by
  rw [← deriv_gaussHypergeometric a b c z]
  exact (analyticOnNhd_gaussHypergeometric a b c z hz).differentiableAt.hasDerivAt

/-- Where `1 - z` is off the slit plane, a function that vanishes at all such points satisfies the
hypergeometric equation, because the values of `deriv` are `0`. -/
theorem hypergeometricEquation_of_one_sub_notMem_slitPlane {a b c z : ℂ} {f : ℂ → ℂ}
    (hf : ∀ w, 1 - w ∉ slitPlane → f w = 0) (hz : 1 - z ∉ slitPlane) :
    z * (1 - z) * deriv^[2] f z + (c - (a + b + 1) * z) * deriv f z - a * b * f z = 0 := by
  have hray {w : ℂ} (hw : 1 - w ∉ slitPlane) (t : ℝ) (ht : 0 ≤ t) : 1 - (w + t) ∉ slitPlane :=
    fun h => hw (by
      simpa only [sub_add_eq_sub_sub, sub_add_cancel] using TauCeti.add_ofReal_mem_slitPlane h ht)
  have hd {w : ℂ} (hw : 1 - w ∉ slitPlane) : deriv f w = 0 :=
    deriv_eq_zero_of_forall_add_ofReal fun t ht => hf _ (hray hw t ht)
  rw [Function.iterate_succ_apply, Function.iterate_one,
    deriv_eq_zero_of_forall_add_ofReal fun t ht => hd (hray hz t ht), hd hz, hf z hz]
  ring

/-- **Gauss's hypergeometric equation** (DLMF 15.10.1) on the cut plane: `w = 𝐅(a, b; c; ·)`
satisfies `z (1 - z) w''(z) + (c - (a + b + 1) z) w'(z) - a b w(z) = 0` at every `z` with
`1 - z ∈ slitPlane`, for all complex parameters. -/
theorem regularizedGaussHypergeometric_hypergeometricEquation (a b c : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    z * (1 - z) * deriv^[2] (regularizedGaussHypergeometric a b c) z +
      (c - (a + b + 1) * z) * deriv (regularizedGaussHypergeometric a b c) z -
      a * b * regularizedGaussHypergeometric a b c z = 0 := by
  have hF := analyticOnNhd_regularizedGaussHypergeometric a b c
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball (g := fun _ => (0 : ℂ))
    (f := fun w => w * (1 - w) * deriv^[2] (regularizedGaussHypergeometric a b c) w +
      (c - (a + b + 1) * w) * deriv (regularizedGaussHypergeometric a b c) w -
      a * b * regularizedGaussHypergeometric a b c w)
    (fun w hw => ?_) (fun _ _ => analyticAt_const) (fun w hw => ?_) hz
  · have := hF w hw
    have := hF.deriv w hw
    have := hF.iterated_deriv 2 w hw
    fun_prop
  · have hev := regularizedGaussHypergeometric_eventuallyEq_regularizedGaussHGFun a b c hw
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [hev.deriv.deriv_eq, hev.deriv_eq, hev.eq_of_nhds]
    simpa using regularizedGaussHGFun_ode a b c (mem_ball_zero_iff.mp hw)

/-- **Gauss's hypergeometric equation** (DLMF 15.10.1) on the cut plane: `w = F(a, b; c; ·)`
satisfies `z (1 - z) w''(z) + (c - (a + b + 1) z) w'(z) - a b w(z) = 0` at every `z` with
`1 - z ∈ slitPlane`, for all complex parameters (at `c ∈ {0, -1, -2, …}`, `w = 0`). -/
theorem gaussHypergeometric_hypergeometricEquation (a b c : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    z * (1 - z) * deriv^[2] (gaussHypergeometric a b c) z +
      (c - (a + b + 1) * z) * deriv (gaussHypergeometric a b c) z -
      a * b * gaussHypergeometric a b c z = 0 := by
  have h := regularizedGaussHypergeometric_hypergeometricEquation a b c hz
  rw [← iteratedDeriv_eq_iterate] at h ⊢
  simp only [funext (gaussHypergeometric_def a b c), iteratedDeriv_const_mul_field,
    deriv_const_mul_field']
  linear_combination Gamma c * h

end Complex
