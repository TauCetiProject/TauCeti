/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.AbelIdentity
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Infinity

/-!
# Solution pairs of the hypergeometric equation for the principal branch

The hypergeometric equation (DLMF 15.10.1)

`z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0`

has the regular singular points `0`, `1` and `∞`. This file gives its solution pairs there in terms
of the principal branches `𝐅 = Complex.regularizedGaussHypergeometric` and
`F = Complex.gaussHypergeometric`, on the whole cut planes. All powers are principal.

* At `0` (DLMF 15.10.2): `𝐅(a, b; c; z)` and `z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)`, on the
  plane cut along `(−∞, 0]` and `[1, ∞)`, that is `slitPlane ∩ {z | 1 - z ∈ slitPlane}`. The
  Wronskian is `(sin πc / π) z^{−c} (1 − z)^{c−a−b−1}`.
* At `1` (DLMF 15.10.4): `𝐅(a, b; a + b − c + 1; 1 − z)` and
  `(1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)`, on the same set. The Wronskian is
  `(sin π(a + b − c) / π) z^{−c} (1 − z)^{c−a−b−1}`.
* At `∞` (DLMF 15.10.6): `z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z)` and
  `z^{−b} 𝐅(b, b − c + 1; b − a + 1; 1/z)`, on `ℂ \ (−∞, 1] = {z | z - 1 ∈ slitPlane}`. The
  Wronskian is `(sin π(a − b) / π) z^{−c} (z − 1)^{c−a−b−1}`.

These hold for all complex `a`, `b`, `c`. The pairs are fundamental exactly when `c`, `c − a − b`,
respectively `a − b`, is not an integer. For `F` in place of `𝐅` the equation still holds for all
parameters, but a function whose third parameter is a nonpositive integer is the junk value `0`;
if neither third parameter of the pair is one, the Wronskians are those of DLMF 15.10.3, 15.10.5 and
15.10.7, with `1 − c`, `a + b − c`, respectively `a − b`, in place of the quotient `sin (π ·) / π`.

The pair at `∞` is stated on `ℂ \ (−∞, 1]` because the principal power `z^{−a}` jumps across the
negative real axis.

## Main results

* `Complex.cpow_mul_regularizedGaussHypergeometric_hypergeometricEquation`,
  `Complex.regularizedGaussHypergeometric_one_sub_hypergeometricEquation`,
  `Complex.one_sub_cpow_mul_regularizedGaussHypergeometric_one_sub_hypergeometricEquation`,
  `Complex.cpow_neg_mul_regularizedGaussHypergeometric_inv_hypergeometricEquation`: the functions of
  the pairs solve the equation (for `𝐅(a, b; c; z)` itself this is
  `Complex.regularizedGaussHypergeometric_hypergeometricEquation`). The same names with
  `gaussHypergeometric` are the statements for `F`.
* `Complex.wronskian_regularizedGaussHypergeometric_zero`,
  `Complex.wronskian_regularizedGaussHypergeometric_one`,
  `Complex.wronskian_regularizedGaussHypergeometric_infty`: the Wronskians for `𝐅`. The same names
  with the suffix `_ne_zero_iff` say when they are nonzero.
* `Complex.wronskian_gaussHypergeometric_zero`, `Complex.wronskian_gaussHypergeometric_one`,
  `Complex.wronskian_gaussHypergeometric_infty`: DLMF 15.10.3, 15.10.5 and 15.10.7.
* `IsOpen.exists_eq_mul_add_mul_regularizedGaussHypergeometric_zero`,
  `IsOpen.exists_eq_mul_add_mul_regularizedGaussHypergeometric_one`,
  `IsOpen.exists_eq_mul_add_mul_regularizedGaussHypergeometric_infty`: a fundamental pair spans the
  holomorphic solutions on a connected open set.

## Implementation notes

In the disks of convergence these are the results for the series in
`TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Basic` and
`TauCeti.Analysis.SpecialFunctions.Hypergeometric.SolutionPairs.Infinity`. The identity theorem
extends the pair at `0` and the Wronskian at `∞`. The pair at `1` is the pair at `0` for the
parameters `(a, b, a + b − c + 1)`, composed with `z ↦ 1 − z`.

## References

* NIST *Digital Library of Mathematical Functions*, 15.10.1–15.10.7,
  <https://dlmf.nist.gov/15.10.i>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999, §2.3,
  p. 77.
* R. Beals and R. Wong, *Special Functions: A Graduate Text*, Cambridge University Press, 2010,
  (8.2.6)–(8.2.8), pp. 268–269.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §5.4, p. 115.
-/

public section

open Filter Set Topology
open scoped Real

namespace Complex

/-- The hypergeometric equation is linear: constant multiples of solutions are solutions. -/
private theorem hypergeometricEquation_const_mul {a b c z : ℂ} {f : ℂ → ℂ} (k : ℂ)
    (h : z * (1 - z) * deriv^[2] f z + (c - (a + b + 1) * z) * deriv f z - a * b * f z = 0) :
    z * (1 - z) * deriv^[2] (fun w => k * f w) z +
      (c - (a + b + 1) * z) * deriv (fun w => k * f w) z - a * b * (k * f z) = 0 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, deriv_const_mul_field']
    at h ⊢
  linear_combination k * h

/-- A function that vanishes on a horizontal ray to the right of `z` has derivative `0` at `z`.
Where it is not differentiable, this is the junk value of `deriv`. -/
private theorem deriv_eq_zero_of_forall_add_ofReal {f : ℂ → ℂ} {z : ℂ}
    (h : ∀ t : ℝ, 0 ≤ t → f (z + t) = 0) : deriv f z = 0 := by
  by_cases hf : DifferentiableAt ℂ f z
  · have h₁ : HasDerivAt (fun t : ℝ => f (z + t)) (deriv f z) 0 :=
      (HasDerivAt.comp_const_add z ((0 : ℝ) : ℂ) (by simpa using hf.hasDerivAt)).comp_ofReal
    have h₂ : HasDerivWithinAt (fun t : ℝ => f (z + t)) 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℂ)).congr (fun t ht => h t ht) (h 0 le_rfl)
    exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h₁.hasDerivWithinAt h₂
  · exact deriv_zero_of_not_differentiableAt hf

/-- Where `1 - z` is off the slit plane, a function that vanishes at all such points satisfies the
hypergeometric equation, because the values of `deriv` are `0`. -/
private theorem hypergeometricEquation_of_one_sub_notMem_slitPlane {a b c z : ℂ} {f : ℂ → ℂ}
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

/-- A product with `F` is `Γ` of the third parameter times the product with `𝐅`. -/
private theorem mul_gaussHypergeometric_eq (p q : ℂ → ℂ) (a b c : ℂ) :
    (fun w => p w * gaussHypergeometric a b c (q w)) =
      fun w => Gamma c * (p w * regularizedGaussHypergeometric a b c (q w)) :=
  funext fun w => by rw [gaussHypergeometric_def, mul_left_comm]

private theorem mem_slitPlane_of_mem_ball_one {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) 1) :
    z ∈ slitPlane := by
  simpa using one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_iff_norm'.1 hz)

/-- The factor between the Wronskians of the regularized pairs and those of the pairs of `F`. -/
private theorem Gamma_mul_Gamma_mul_sin_pi_mul_div_pi {s : ℂ} (hs : ∀ k : ℕ, s + 1 ≠ -k)
    (hs' : ∀ k : ℕ, -s + 1 ≠ -k) :
    Gamma (s + 1) * Gamma (-s + 1) * (sin (π * s) / π) = s := by
  have h := one_sub_mul_inv_Gamma_mul_inv_Gamma_two_sub (-s + 1)
  rw [show (2 : ℂ) - (-s + 1) = s + 1 by ring, mul_add, mul_one, sin_add_pi, mul_neg, sin_neg,
    neg_neg] at h
  have := Gamma_ne_zero hs
  have := Gamma_ne_zero hs'
  rw [← h]
  field_simp
  ring

/-! ### The pair at `0` -/

/-- The second solution at `0`, `z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)`, is holomorphic on the
plane cut along `(−∞, 0]` and `[1, ∞)`. -/
theorem analyticOnNhd_cpow_mul_regularizedGaussHypergeometric (a b c : ℂ) :
    AnalyticOnNhd ℂ
      (fun w => w ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w)
      (slitPlane ∩ {w | 1 - w ∈ slitPlane}) := fun w hw =>
  (analyticAt_id.cpow analyticAt_const hw.1).mul
    (analyticOnNhd_regularizedGaussHypergeometric _ _ _ w hw.2)

/-- In the unit disk the second solution at `0` is given by the series. -/
private theorem cpow_mul_regularizedGaussHypergeometric_eventuallyEq (a b c : ℂ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (fun w => w ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w)
      =ᶠ[𝓝 z] fun w => w ^ (1 - c) * regularizedGaussHGFun (a - c + 1) (b - c + 1) (2 - c) w :=
  (regularizedGaussHypergeometric_eventuallyEq_regularizedGaussHGFun _ _ _ hz).mono
    fun w hw => congrArg (w ^ (1 - c) * ·) hw

/-- **The second solution at `0`** (DLMF 15.10.2, regularized):
`w = z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)` satisfies the hypergeometric equation
`z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0` for `z ∈ slitPlane`, for all complex `a`, `b`,
`c`. On the cut `[1, ∞)` this holds with the junk values `0` of `𝐅` and `deriv`. -/
theorem cpow_mul_regularizedGaussHypergeometric_hypergeometricEquation (a b c : ℂ) {z : ℂ}
    (hz₀ : z ∈ slitPlane) :
    z * (1 - z) * deriv^[2] (fun w => w ^ (1 - c) *
          regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z +
        (c - (a + b + 1) * z) * deriv (fun w => w ^ (1 - c) *
          regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z -
      a * b * (z ^ (1 - c) *
        regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) = 0 := by
  by_cases hz₁ : 1 - z ∈ slitPlane
  swap
  · exact hypergeometricEquation_of_one_sub_notMem_slitPlane (fun w hw => by
      rw [regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hw, mul_zero]) hz₁
  have hG := analyticOnNhd_cpow_mul_regularizedGaussHypergeometric a b c
  refine eqOn_slitPlane_inter_setOf_one_sub_mem_slitPlane_of_eqOn_ball_inter_ball
    (g := fun _ => (0 : ℂ))
    (f := fun z => z * (1 - z) * deriv^[2] (fun w => w ^ (1 - c) *
          regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z +
        (c - (a + b + 1) * z) * deriv (fun w => w ^ (1 - c) *
          regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z -
      a * b * (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z))
    (fun w hw => ?_) (fun _ _ => analyticAt_const) (fun w hw => ?_) ⟨hz₀, hz₁⟩
  · exact (((analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).mul
      (hG.iterated_deriv 2 w hw)).add ((analyticAt_const.sub (analyticAt_const.mul
        analyticAt_id)).mul (hG.deriv w hw))).sub (analyticAt_const.mul (hG w hw))
  · have hev := cpow_mul_regularizedGaussHypergeometric_eventuallyEq a b c hw.1
    have h := cpow_mul_regularizedGaussHGFun_ode a b c (mem_slitPlane_of_mem_ball_one hw.2)
      (mem_ball_zero_iff.1 hw.1)
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at h ⊢
    rwa [hev.deriv.deriv_eq, hev.deriv_eq,
      regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ (mem_ball_zero_iff.1 hw.1)]

/-- **The Wronskian of the regularized pair at `0`** (DLMF 15.10.3, regularized): on the plane cut
along `(−∞, 0]` and `[1, ∞)`, for all complex `a`, `b`, `c`,
`𝒲{𝐅(a, b; c; z), z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)}`
`= (sin πc / π) z^{−c} (1 − z)^{c−a−b−1}`. -/
theorem wronskian_regularizedGaussHypergeometric_zero (a b c : ℂ) {z : ℂ}
    (hz₀ : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z * deriv (fun w => w ^ (1 - c) *
          regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z -
        deriv (regularizedGaussHypergeometric a b c) z *
          (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) =
      sin (π * c) / π * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  have hF := analyticOnNhd_regularizedGaussHypergeometric a b c
  have hG := analyticOnNhd_cpow_mul_regularizedGaussHypergeometric a b c
  refine eqOn_slitPlane_inter_setOf_one_sub_mem_slitPlane_of_eqOn_ball_inter_ball
    (g := fun z => sin (π * c) / π * z ^ (-c) * (1 - z) ^ (c - a - b - 1))
    (f := fun z => regularizedGaussHypergeometric a b c z * deriv (fun w => w ^ (1 - c) *
          regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z -
        deriv (regularizedGaussHypergeometric a b c) z *
          (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z))
    (fun w hw => ((hF w hw.2).mul (hG.deriv w hw)).sub ((hF.deriv w hw.2).mul (hG w hw)))
    (fun w hw => (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const hw.1)).mul
      ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw.2))
    (fun w hw => ?_) ⟨hz₀, hz₁⟩
  have hw₁ := mem_ball_zero_iff.1 hw.1
  dsimp only
  rw [(cpow_mul_regularizedGaussHypergeometric_eventuallyEq a b c hw.1).deriv_eq,
    (regularizedGaussHypergeometric_eventuallyEq_regularizedGaussHGFun a b c hw.1).deriv_eq,
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw₁,
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hw₁]
  exact wronskian_regularizedGaussHGFun_cpow_mul a b c (mem_slitPlane_of_mem_ball_one hw.2) hw₁

/-- For nonzero `p` and `q`, `(sin πc / π) p q ≠ 0` exactly when `c ∉ ℤ`. -/
private theorem sin_pi_mul_div_pi_mul_ne_zero_iff {c p q : ℂ} (hp : p ≠ 0) (hq : q ≠ 0) :
    sin (π * c) / π * p * q ≠ 0 ↔ ∀ n : ℤ, c ≠ n := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [ne_eq, mul_eq_zero, div_eq_zero_iff, hπ, hp, hq, or_false, sin_eq_zero_iff,
    not_exists]
  exact forall_congr' fun n => not_congr (by rw [mul_comm, mul_left_inj' hπ])

/-- The Wronskian of the regularized pair at `0` is nonzero at a point of the plane cut along
`(−∞, 0]` and `[1, ∞)` exactly when `c ∉ ℤ`. -/
theorem wronskian_regularizedGaussHypergeometric_zero_ne_zero_iff (a b : ℂ) {c z : ℂ}
    (hz₀ : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b c z * deriv (fun w => w ^ (1 - c) *
          regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z -
        deriv (regularizedGaussHypergeometric a b c) z *
          (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) ≠ 0 ↔
      ∀ n : ℤ, c ≠ n := by
  rw [wronskian_regularizedGaussHypergeometric_zero a b c hz₀ hz₁]
  exact sin_pi_mul_div_pi_mul_ne_zero_iff
    (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hz₀)))
    (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hz₁)))

/-- **The regularized pair at `0` spans the solutions** for `c ∉ ℤ`: on a preconnected open subset
`U` of the plane cut along `(−∞, 0]` and `[1, ∞)`, every holomorphic solution `w` of the
hypergeometric equation (DLMF 15.10.1) is
`A 𝐅(a, b; c; z) + B z^{1−c} 𝐅(a − c + 1, b − c + 1; 2 − c; z)` with constants `A`, `B`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_regularizedGaussHypergeometric_zero
    {a b c : ℂ} {U : Set ℂ} {w : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ slitPlane ∩ {z | 1 - z ∈ slitPlane}) (hc : ∀ n : ℤ, c ≠ n)
    (hw : DifferentiableOn ℂ w U)
    (hw' : ∀ z ∈ U, z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z -
      a * b * w z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, w z = A * regularizedGaussHypergeometric a b c z +
      B * (z ^ (1 - c) * regularizedGaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  exact hU.exists_eq_mul_add_mul_of_hypergeometricEquation hUc
    ((analyticOnNhd_regularizedGaussHypergeometric a b c).differentiableOn.mono
      fun z hz => (hUs hz).2)
    ((analyticOnNhd_cpow_mul_regularizedGaussHypergeometric a b c).differentiableOn.mono hUs) hw
    (fun z hz => regularizedGaussHypergeometric_hypergeometricEquation a b c (hUs hz).2)
    (fun z hz => cpow_mul_regularizedGaussHypergeometric_hypergeometricEquation a b c
      (hUs hz).1) hw' hz₀
    ((wronskian_regularizedGaussHypergeometric_zero_ne_zero_iff a b (hUs hz₀).1 (hUs hz₀).2).2 hc)

/-- **The second solution at `0`** (DLMF 15.10.2): `w = z^{1−c} F(a − c + 1, b − c + 1; 2 − c; z)`
satisfies the hypergeometric equation for `z ∈ slitPlane`, on the cut `[1, ∞)` with junk values `0`.
If `2 − c ∈ {0, −1, −2, …}`, then `w = 0`. -/
theorem cpow_mul_gaussHypergeometric_hypergeometricEquation (a b c : ℂ) {z : ℂ}
    (hz₀ : z ∈ slitPlane) :
    z * (1 - z) * deriv^[2] (fun w => w ^ (1 - c) *
          gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z +
        (c - (a + b + 1) * z) * deriv (fun w => w ^ (1 - c) *
          gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z -
      a * b * (z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) = 0 := by
  have hF := mul_gaussHypergeometric_eq (· ^ (1 - c)) (·) (a - c + 1) (b - c + 1) (2 - c)
  rw [congrFun hF z, hF]
  exact hypergeometricEquation_const_mul (Gamma (2 - c))
    (cpow_mul_regularizedGaussHypergeometric_hypergeometricEquation a b c hz₀)

/-- **The Wronskian of the pair at `0`** (DLMF 15.10.3): if neither `c` nor `2 − c` is a nonpositive
integer, then on the plane cut along `(−∞, 0]` and `[1, ∞)`
`𝒲{F(a, b; c; z), z^{1−c} F(a − c + 1, b − c + 1; 2 − c; z)} = (1 − c) z^{−c} (1 − z)^{c−a−b−1}`. -/
theorem wronskian_gaussHypergeometric_zero (a b : ℂ) {c z : ℂ} (hc : ∀ k : ℕ, c ≠ -k)
    (hc₂ : ∀ k : ℕ, 2 - c ≠ -k) (hz₀ : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    gaussHypergeometric a b c z * deriv (fun w => w ^ (1 - c) *
          gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) w) z -
        deriv (gaussHypergeometric a b c) z *
          (z ^ (1 - c) * gaussHypergeometric (a - c + 1) (b - c + 1) (2 - c) z) =
      (1 - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  have hΓ := Gamma_mul_Gamma_mul_sin_pi_mul_div_pi (s := 1 - c)
    (by simpa only [show (1 : ℂ) - c + 1 = 2 - c by ring] using hc₂) (by simpa using hc)
  rw [show (1 : ℂ) - c + 1 = 2 - c by ring, show -(1 - c) + 1 = c by ring, mul_sub, mul_one,
    sin_pi_sub] at hΓ
  rw [mul_gaussHypergeometric_eq (· ^ (1 - c)) (·), funext (gaussHypergeometric_def a b c),
    deriv_const_mul_field', deriv_const_mul_field', gaussHypergeometric_def]
  linear_combination Gamma c * Gamma (2 - c) *
      wronskian_regularizedGaussHypergeometric_zero a b c hz₀ hz₁ +
    z ^ (-c) * (1 - z) ^ (c - a - b - 1) * hΓ

/-! ### The pair at `1` -/

/-- The second solution at `0` for the parameters `(a, b, a + b − c + 1)`. -/
private theorem cpow_mul_regularizedGaussHypergeometric_reflect (a b c : ℂ) :
    (fun w => w ^ (1 - (a + b - c + 1)) * regularizedGaussHypergeometric (a - (a + b - c + 1) + 1)
        (b - (a + b - c + 1) + 1) (2 - (a + b - c + 1)) w) =
      fun w => w ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) w := by
  funext w
  rw [regularizedGaussHypergeometric_comm, show b - (a + b - c + 1) + 1 = c - a by ring,
    show a - (a + b - c + 1) + 1 = c - b by ring, show 1 - (a + b - c + 1) = c - a - b by ring,
    show 2 - (a + b - c + 1) = c - a - b + 1 by ring]

/-- **The first solution at `1`** (DLMF 15.10.4, regularized): `w = 𝐅(a, b; a + b − c + 1; 1 − z)`
satisfies the hypergeometric equation `z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0`, for
all complex `a`, `b`, `c`. On the cut `(−∞, 0]` this holds with the junk values `0` of `𝐅` and
`deriv`. -/
theorem regularizedGaussHypergeometric_one_sub_hypergeometricEquation (a b c z : ℂ) :
    z * (1 - z) *
          deriv^[2] (fun w => regularizedGaussHypergeometric a b (a + b - c + 1) (1 - w)) z +
        (c - (a + b + 1) * z) *
          deriv (fun w => regularizedGaussHypergeometric a b (a + b - c + 1) (1 - w)) z -
      a * b * regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) = 0 := by
  refine TauCeti.hypergeometricEquation_comp_one_sub_iff.2 ?_
  by_cases hz : 1 - (1 - z) ∈ slitPlane
  · exact regularizedGaussHypergeometric_hypergeometricEquation a b _ hz
  · exact hypergeometricEquation_of_one_sub_notMem_slitPlane
      (fun w hw => regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hw) hz

/-- The second solution at `1`, `(1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)`, is
holomorphic on the plane cut along `(−∞, 0]` and `[1, ∞)`. -/
theorem analyticOnNhd_one_sub_cpow_mul_regularizedGaussHypergeometric_one_sub (a b c : ℂ) :
    AnalyticOnNhd ℂ (fun w => (1 - w) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w))
      (slitPlane ∩ {w | 1 - w ∈ slitPlane}) := fun w hw =>
  ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw.2).mul
    ((analyticOnNhd_regularizedGaussHypergeometric _ _ _ (1 - w)
      (by simpa only [mem_ofPred_eq, sub_sub_cancel] using hw.1)).comp
        (f := fun w : ℂ => 1 - w) (by fun_prop))

/-- **The second solution at `1`** (DLMF 15.10.4, regularized):
`w = (1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)` satisfies the hypergeometric equation
where `1 − z ∈ slitPlane`, for all complex `a`, `b`, `c`. On the cut `(−∞, 0]` this holds with the
junk values `0` of `𝐅` and `deriv`. -/
theorem one_sub_cpow_mul_regularizedGaussHypergeometric_one_sub_hypergeometricEquation (a b c : ℂ)
    {z : ℂ} (hz₁ : 1 - z ∈ slitPlane) :
    z * (1 - z) * deriv^[2] (fun w => (1 - w) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w)) z +
        (c - (a + b + 1) * z) * deriv (fun w => (1 - w) ^ (c - a - b) *
          regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
      a * b * ((1 - z) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) = 0 := by
  have h := cpow_mul_regularizedGaussHypergeometric_hypergeometricEquation a b (a + b - c + 1)
    hz₁
  rw [congrFun (cpow_mul_regularizedGaussHypergeometric_reflect a b c) (1 - z),
    cpow_mul_regularizedGaussHypergeometric_reflect] at h
  exact TauCeti.hypergeometricEquation_comp_one_sub_iff.2 h

/-- **The Wronskian of the regularized pair at `1`** (DLMF 15.10.5, regularized): on the plane cut
along `(−∞, 0]` and `[1, ∞)`, for all complex `a`, `b`, `c`,
`𝒲{𝐅(a, b; a + b − c + 1; 1 − z), (1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)}`
`= (sin π(a + b − c) / π) z^{−c} (1 − z)^{c−a−b−1}`. -/
theorem wronskian_regularizedGaussHypergeometric_one (a b c : ℂ) {z : ℂ}
    (hz₀ : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) *
          deriv (fun w => (1 - w) ^ (c - a - b) *
            regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
        deriv (fun w => regularizedGaussHypergeometric a b (a + b - c + 1) (1 - w)) z *
          ((1 - z) ^ (c - a - b) *
            regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) =
      sin (π * (a + b - c)) / π * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  have h := wronskian_regularizedGaussHypergeometric_zero a b (a + b - c + 1) hz₁
    (by rwa [sub_sub_cancel])
  rw [cpow_mul_regularizedGaussHypergeometric_reflect,
    congrFun (cpow_mul_regularizedGaussHypergeometric_reflect a b c) (1 - z), sub_sub_cancel,
    show -(a + b - c + 1) = c - a - b - 1 by ring,
    show a + b - c + 1 - a - b - 1 = -c by ring, mul_add, mul_one, sin_add_pi] at h
  rw [deriv_comp_const_sub (fun w => w ^ (c - a - b) *
      regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) w) 1 z,
    deriv_comp_const_sub (regularizedGaussHypergeometric a b (a + b - c + 1)) 1 z]
  linear_combination -h

/-- The Wronskian of the regularized pair at `1` is nonzero at a point of the plane cut along
`(−∞, 0]` and `[1, ∞)` exactly when `c − a − b ∉ ℤ`. -/
theorem wronskian_regularizedGaussHypergeometric_one_ne_zero_iff {a b c z : ℂ}
    (hz₀ : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) *
          deriv (fun w => (1 - w) ^ (c - a - b) *
            regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
        deriv (fun w => regularizedGaussHypergeometric a b (a + b - c + 1) (1 - w)) z *
          ((1 - z) ^ (c - a - b) *
            regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) ≠ 0 ↔
      ∀ n : ℤ, c - a - b ≠ n := by
  rw [wronskian_regularizedGaussHypergeometric_one a b c hz₀ hz₁,
    sin_pi_mul_div_pi_mul_ne_zero_iff (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hz₀)))
      (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hz₁)))]
  exact ⟨fun h n hn => h (-n) (by push_cast; linear_combination -hn),
    fun h n hn => h (-n) (by push_cast; linear_combination -hn)⟩

/-- **The regularized pair at `1` spans the solutions** for `c − a − b ∉ ℤ`: on a preconnected open
subset `U` of the plane cut along `(−∞, 0]` and `[1, ∞)`, every holomorphic solution `w` of the
hypergeometric equation (DLMF 15.10.1) is `A 𝐅(a, b; a + b − c + 1; 1 − z)`
`+ B (1 − z)^{c−a−b} 𝐅(c − a, c − b; c − a − b + 1; 1 − z)` with constants `A`, `B`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_regularizedGaussHypergeometric_one
    {a b c : ℂ} {U : Set ℂ} {w : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ slitPlane ∩ {z | 1 - z ∈ slitPlane}) (hc : ∀ n : ℤ, c - a - b ≠ n)
    (hw : DifferentiableOn ℂ w U)
    (hw' : ∀ z ∈ U, z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z -
      a * b * w z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, w z = A * regularizedGaussHypergeometric a b (a + b - c + 1) (1 - z) +
      B * ((1 - z) ^ (c - a - b) *
        regularizedGaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  exact hU.exists_eq_mul_add_mul_of_hypergeometricEquation hUc
    (fun z hz => ((analyticOnNhd_regularizedGaussHypergeometric a b _ (1 - z)
      (by simpa only [mem_ofPred_eq, sub_sub_cancel] using (hUs hz).1)).differentiableAt.comp
        (f := fun w : ℂ => 1 - w) z (by fun_prop)).differentiableWithinAt)
    ((analyticOnNhd_one_sub_cpow_mul_regularizedGaussHypergeometric_one_sub
      a b c).differentiableOn.mono hUs) hw
    (fun z _ => regularizedGaussHypergeometric_one_sub_hypergeometricEquation a b c z)
    (fun z hz => one_sub_cpow_mul_regularizedGaussHypergeometric_one_sub_hypergeometricEquation
      a b c (hUs hz).2) hw' hz₀
    ((wronskian_regularizedGaussHypergeometric_one_ne_zero_iff (hUs hz₀).1 (hUs hz₀).2).2 hc)

/-- **The first solution at `1`** (DLMF 15.10.4): `w = F(a, b; a + b − c + 1; 1 − z)` satisfies the
hypergeometric equation, on the cut `(−∞, 0]` with junk values `0`. If
`a + b − c + 1 ∈ {0, −1, −2, …}`, then `w = 0`. -/
theorem gaussHypergeometric_one_sub_hypergeometricEquation (a b c z : ℂ) :
    z * (1 - z) * deriv^[2] (fun w => gaussHypergeometric a b (a + b - c + 1) (1 - w)) z +
        (c - (a + b + 1) * z) * deriv (fun w => gaussHypergeometric a b (a + b - c + 1) (1 - w)) z -
      a * b * gaussHypergeometric a b (a + b - c + 1) (1 - z) = 0 := by
  simp only [gaussHypergeometric_def]
  exact hypergeometricEquation_const_mul _
    (regularizedGaussHypergeometric_one_sub_hypergeometricEquation a b c z)

/-- **The second solution at `1`** (DLMF 15.10.4):
`w = (1 − z)^{c−a−b} F(c − a, c − b; c − a − b + 1; 1 − z)` satisfies the hypergeometric equation
where `1 − z ∈ slitPlane`, on the cut `(−∞, 0]` with junk values `0`. If
`c − a − b + 1 ∈ {0, −1, −2, …}`, then `w = 0`. -/
theorem one_sub_cpow_mul_gaussHypergeometric_one_sub_hypergeometricEquation (a b c : ℂ) {z : ℂ}
    (hz₁ : 1 - z ∈ slitPlane) :
    z * (1 - z) * deriv^[2] (fun w => (1 - w) ^ (c - a - b) *
          gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w)) z +
        (c - (a + b + 1) * z) * deriv (fun w => (1 - w) ^ (c - a - b) *
          gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
      a * b * ((1 - z) ^ (c - a - b) *
        gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) = 0 := by
  have hF := mul_gaussHypergeometric_eq (fun w => (1 - w) ^ (c - a - b)) (1 - ·)
    (c - a) (c - b) (c - a - b + 1)
  rw [congrFun hF z, hF]
  exact hypergeometricEquation_const_mul _
    (one_sub_cpow_mul_regularizedGaussHypergeometric_one_sub_hypergeometricEquation a b c hz₁)

/-- **The Wronskian of the pair at `1`** (DLMF 15.10.5): if neither `a + b − c + 1` nor
`c − a − b + 1` is a nonpositive integer, then on the plane cut along `(−∞, 0]` and `[1, ∞)`
`𝒲{F(a, b; a + b − c + 1; 1 − z), (1 − z)^{c−a−b} F(c − a, c − b; c − a − b + 1; 1 − z)}`
`= (a + b − c) z^{−c} (1 − z)^{c−a−b−1}`. -/
theorem wronskian_gaussHypergeometric_one {a b c z : ℂ} (hc : ∀ k : ℕ, a + b - c + 1 ≠ -k)
    (hc₂ : ∀ k : ℕ, c - a - b + 1 ≠ -k) (hz₀ : z ∈ slitPlane) (hz₁ : 1 - z ∈ slitPlane) :
    gaussHypergeometric a b (a + b - c + 1) (1 - z) *
          deriv (fun w => (1 - w) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - w)) z -
        deriv (fun w => gaussHypergeometric a b (a + b - c + 1) (1 - w)) z *
          ((1 - z) ^ (c - a - b) *
            gaussHypergeometric (c - a) (c - b) (c - a - b + 1) (1 - z)) =
      (a + b - c) * z ^ (-c) * (1 - z) ^ (c - a - b - 1) := by
  have hF := mul_gaussHypergeometric_eq (fun w => (1 - w) ^ (c - a - b)) (1 - ·)
    (c - a) (c - b) (c - a - b + 1)
  have hΓ := Gamma_mul_Gamma_mul_sin_pi_mul_div_pi (s := a + b - c) hc
    (by simpa only [neg_sub, sub_sub] using hc₂)
  rw [neg_sub, ← sub_sub] at hΓ
  rw [congrFun hF z, hF]
  simp only [gaussHypergeometric_def, deriv_const_mul_field']
  linear_combination Gamma (a + b - c + 1) * Gamma (c - a - b + 1) *
      wronskian_regularizedGaussHypergeometric_one a b c hz₀ hz₁ +
    z ^ (-c) * (1 - z) ^ (c - a - b - 1) * hΓ

/-! ### The pair at `∞` -/

private theorem one_sub_inv_mem_slitPlane_of_sub_one_mem {z : ℂ} (hz : z - 1 ∈ slitPlane) :
    1 - z⁻¹ ∈ slitPlane := by
  rw [TauCeti.one_sub_inv_mem_slitPlane_iff]
  rintro ⟨x, hx, rfl⟩
  rw [← ofReal_one, ← ofReal_sub, ofReal_mem_slitPlane] at hz
  linarith [hx.2]

/-- The solution `z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z)` at `∞` is holomorphic on `ℂ \ (−∞, 1]`.
The other solution at `∞` is this one with `a` and `b` interchanged. -/
theorem analyticOnNhd_cpow_neg_mul_regularizedGaussHypergeometric_inv (a b c : ℂ) :
    AnalyticOnNhd ℂ
      (fun w => w ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹)
      {z | z - 1 ∈ slitPlane} := fun w hw =>
  (analyticAt_id.cpow analyticAt_const (mem_slitPlane_of_sub_one_mem_slitPlane hw)).mul
    ((analyticOnNhd_regularizedGaussHypergeometric _ _ _ w⁻¹
      (one_sub_inv_mem_slitPlane_of_sub_one_mem hw)).comp
        (analyticAt_inv (slitPlane_ne_zero (mem_slitPlane_of_sub_one_mem_slitPlane hw))))

/-- **The solutions at `∞`** (DLMF 15.10.6, regularized):
`w = z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z)` satisfies the hypergeometric equation
`z (1 − z) w'' + (c − (a + b + 1) z) w′ − a b w = 0` on `ℂ \ (−∞, 1]`, for all complex `a`, `b`,
`c`. The equation is symmetric in `a` and `b`, so this covers both functions of the pair. -/
theorem cpow_neg_mul_regularizedGaussHypergeometric_inv_hypergeometricEquation (a b c : ℂ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    z * (1 - z) * deriv^[2] (fun w => w ^ (-a) *
          regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) z +
        (c - (a + b + 1) * z) * deriv (fun w => w ^ (-a) *
          regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) z -
      a * b * (z ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) = 0 := by
  have hz₁ := one_sub_inv_mem_slitPlane_of_sub_one_mem hz
  exact TauCeti.hypergeometricEquation_cpow_mul_comp_inv (mem_slitPlane_of_sub_one_mem_slitPlane hz)
    (analyticOnNhd_regularizedGaussHypergeometric _ _ _ _ hz₁)
    (regularizedGaussHypergeometric_hypergeometricEquation _ _ _ hz₁)

/-- Outside the closed unit disk the solutions at `∞` are given by the series in `1/z`. -/
private theorem cpow_neg_mul_regularizedGaussHypergeometric_inv_eventuallyEq (a b c : ℂ) {z : ℂ}
    (hz : 1 < ‖z‖) :
    (fun w => w ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹)
      =ᶠ[𝓝 z] fun w => w ^ (-a) * regularizedGaussHGFun a (a - c + 1) (a - b + 1) w⁻¹ := by
  filter_upwards [continuous_norm.continuousAt.eventually (eventually_gt_nhds hz)] with w hw
  rw [regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _
    (by simpa using inv_lt_one_of_one_lt₀ hw)]

/-- **The Wronskian of the regularized pair at `∞`** (DLMF 15.10.7, regularized): on
`ℂ \ (−∞, 1]`, for all complex `a`, `b`, `c`,
`𝒲{z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z), z^{−b} 𝐅(b, b − c + 1; b − a + 1; 1/z)}`
`= (sin π(a − b) / π) z^{−c} (z − 1)^{c−a−b−1}`. -/
theorem wronskian_regularizedGaussHypergeometric_infty (a b c : ℂ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    z ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ *
          deriv (fun w => w ^ (-b) *
            regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) w⁻¹) z -
        deriv (fun w => w ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) z *
          (z ^ (-b) * regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) =
      sin (π * (a - b)) / π * z ^ (-c) * (z - 1) ^ (c - a - b - 1) := by
  have hF := analyticOnNhd_cpow_neg_mul_regularizedGaussHypergeometric_inv a b c
  have hG := analyticOnNhd_cpow_neg_mul_regularizedGaussHypergeometric_inv b a c
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 3)
    (g := fun z => sin (π * (a - b)) / π * z ^ (-c) * (z - 1) ^ (c - a - b - 1))
    (f := fun z => z ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ *
          deriv (fun w => w ^ (-b) *
            regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) w⁻¹) z -
        deriv (fun w => w ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) z *
          (z ^ (-b) * regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹))
    (fun w hw => ((hF w hw).mul (hG.deriv w hw)).sub ((hF.deriv w hw).mul (hG w hw)))
    (fun w hw => (analyticAt_const.mul (analyticAt_id.cpow analyticAt_const
      (mem_slitPlane_of_sub_one_mem_slitPlane hw))).mul
        ((analyticAt_id.sub analyticAt_const).cpow analyticAt_const hw))
    isConnected_setOf_sub_one_mem_slitPlane.isPreconnected (by norm_num [mem_slitPlane_iff]) ?_ hz
  filter_upwards [isOpen_setOf_sub_one_mem_slitPlane.mem_nhds
      (show (3 : ℂ) - 1 ∈ slitPlane by norm_num [mem_slitPlane_iff]),
    continuous_norm.continuousAt.eventually (eventually_gt_nhds (by norm_num : 1 < ‖(3 : ℂ)‖))]
    with w hw hw₁
  have hinv : ‖w⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ hw₁
  rw [(cpow_neg_mul_regularizedGaussHypergeometric_inv_eventuallyEq a b c hw₁).deriv_eq,
    (cpow_neg_mul_regularizedGaussHypergeometric_inv_eventuallyEq b a c hw₁).deriv_eq,
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hinv,
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun _ _ _ hinv]
  exact wronskian_cpow_neg_mul_regularizedGaussHGFun_inv a b c hw hw₁

/-- The Wronskian of the regularized pair at `∞` is nonzero at a point of `ℂ \ (−∞, 1]` exactly when
`a − b ∉ ℤ`. -/
theorem wronskian_regularizedGaussHypergeometric_infty_ne_zero_iff (a b : ℂ) {c z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    z ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ *
          deriv (fun w => w ^ (-b) *
            regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) w⁻¹) z -
        deriv (fun w => w ^ (-a) *
            regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) z *
          (z ^ (-b) * regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) ≠ 0 ↔
      ∀ n : ℤ, a - b ≠ n := by
  rw [wronskian_regularizedGaussHypergeometric_infty a b c hz]
  exact sin_pi_mul_div_pi_mul_ne_zero_iff
    (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero (mem_slitPlane_of_sub_one_mem_slitPlane hz))))
    (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hz)))

/-- **The regularized pair at `∞` spans the solutions** for `a − b ∉ ℤ`: on a preconnected open
subset `U` of `ℂ \ (−∞, 1]`, every holomorphic solution `w` of the hypergeometric equation
(DLMF 15.10.1) is `A z^{−a} 𝐅(a, a − c + 1; a − b + 1; 1/z)`
`+ B z^{−b} 𝐅(b, b − c + 1; b − a + 1; 1/z)` with constants `A`, `B`. -/
theorem _root_.IsOpen.exists_eq_mul_add_mul_regularizedGaussHypergeometric_infty
    {a b c : ℂ} {U : Set ℂ} {w : ℂ → ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hUs : U ⊆ {z | z - 1 ∈ slitPlane}) (hab : ∀ n : ℤ, a - b ≠ n) (hw : DifferentiableOn ℂ w U)
    (hw' : ∀ z ∈ U, z * (1 - z) * deriv (deriv w) z + (c - (a + b + 1) * z) * deriv w z -
      a * b * w z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, w z =
      A * (z ^ (-a) * regularizedGaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) +
        B * (z ^ (-b) * regularizedGaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, fun z hz => hz.elim⟩
  refine hU.exists_eq_mul_add_mul_of_hypergeometricEquation hUc
    ((analyticOnNhd_cpow_neg_mul_regularizedGaussHypergeometric_inv
      a b c).differentiableOn.mono hUs)
    ((analyticOnNhd_cpow_neg_mul_regularizedGaussHypergeometric_inv
      b a c).differentiableOn.mono hUs) hw
    (fun z hz => cpow_neg_mul_regularizedGaussHypergeometric_inv_hypergeometricEquation
      a b c (hUs hz)) (fun z hz => ?_) hw' hz₀
    ((wronskian_regularizedGaussHypergeometric_infty_ne_zero_iff a b (hUs hz₀)).2 hab)
  -- the equation is symmetric in `a` and `b`
  have h := cpow_neg_mul_regularizedGaussHypergeometric_inv_hypergeometricEquation b a c (hUs hz)
  rw [Function.iterate_succ_apply, Function.iterate_one] at h
  linear_combination h

/-- **The solutions at `∞`** (DLMF 15.10.6): `w = z^{−a} F(a, a − c + 1; a − b + 1; 1/z)` satisfies
the hypergeometric equation on `ℂ \ (−∞, 1]`. If `a − b + 1 ∈ {0, −1, −2, …}`, then `w = 0`. The
equation is symmetric in `a` and `b`, so this covers both functions of the pair. -/
theorem cpow_neg_mul_gaussHypergeometric_inv_hypergeometricEquation (a b c : ℂ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    z * (1 - z) * deriv^[2] (fun w => w ^ (-a) *
          gaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) z +
        (c - (a + b + 1) * z) * deriv (fun w => w ^ (-a) *
          gaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) z -
      a * b * (z ^ (-a) * gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹) = 0 := by
  have hF := mul_gaussHypergeometric_eq (· ^ (-a)) (·⁻¹) a (a - c + 1) (a - b + 1)
  rw [congrFun hF z, hF]
  exact hypergeometricEquation_const_mul _
    (cpow_neg_mul_regularizedGaussHypergeometric_inv_hypergeometricEquation a b c hz)

/-- **The Wronskian of the pair at `∞`** (DLMF 15.10.7): if neither `a − b + 1` nor `b − a + 1` is a
nonpositive integer, then on `ℂ \ (−∞, 1]`
`𝒲{z^{−a} F(a, a − c + 1; a − b + 1; 1/z), z^{−b} F(b, b − c + 1; b − a + 1; 1/z)}`
`= (a − b) z^{−c} (z − 1)^{c−a−b−1}`. -/
theorem wronskian_gaussHypergeometric_infty {a b c z : ℂ} (hab : ∀ k : ℕ, a - b + 1 ≠ -k)
    (hba : ∀ k : ℕ, b - a + 1 ≠ -k) (hz : z - 1 ∈ slitPlane) :
    z ^ (-a) * gaussHypergeometric a (a - c + 1) (a - b + 1) z⁻¹ *
          deriv (fun w => w ^ (-b) * gaussHypergeometric b (b - c + 1) (b - a + 1) w⁻¹) z -
        deriv (fun w => w ^ (-a) * gaussHypergeometric a (a - c + 1) (a - b + 1) w⁻¹) z *
          (z ^ (-b) * gaussHypergeometric b (b - c + 1) (b - a + 1) z⁻¹) =
      (a - b) * z ^ (-c) * (z - 1) ^ (c - a - b - 1) := by
  have hF := mul_gaussHypergeometric_eq (· ^ (-a)) (·⁻¹) a (a - c + 1) (a - b + 1)
  have hG := mul_gaussHypergeometric_eq (· ^ (-b)) (·⁻¹) b (b - c + 1) (b - a + 1)
  have hΓ := Gamma_mul_Gamma_mul_sin_pi_mul_div_pi (s := a - b) hab (by simpa using hba)
  rw [neg_sub] at hΓ
  rw [congrFun hF z, congrFun hG z, hF, hG, deriv_const_mul_field', deriv_const_mul_field']
  linear_combination Gamma (a - b + 1) * Gamma (b - a + 1) *
      wronskian_regularizedGaussHypergeometric_infty a b c hz +
    z ^ (-c) * (z - 1) ^ (c - a - b - 1) * hΓ

end Complex
