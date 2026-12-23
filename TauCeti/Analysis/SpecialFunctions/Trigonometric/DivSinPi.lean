/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import TauCeti.Analysis.Analytic.ExtractZeros
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# Removable singularities of `f(ν) / sin νπ` at the integers

If `f` is entire and vanishes at every integer, then the quotient `f(ν) / sin νπ` has removable
singularities at the integers: filled at each integer `n` by `(−1)ⁿ f′(n) / π`, the ratio of the
slopes of numerator and denominator, it is entire. This is how the Bessel functions of the second
kind `Y_ν` and `K_ν`, defined by such quotients off the integers, become entire in the order `ν`
for each fixed `z ≠ 0`. For `K_ν`, the argument `z = 0` is handled separately, using its
totalized value `K_ν(0) = 0`.

## Main results

* `Complex.differentiable_of_eq_div_sin`: the filled quotient `f(ν) / sin νπ` is entire.
* `Complex.tendsto_div_sin_of_continuousAt`: the quotient `f(ν) / sin νπ` tends to the value at
  an integer of any filling that is continuous there.
* `Complex.differentiable_mul_div_sin_pi_mul`: `f g / sin(π ·)` is entire when the entire
  functions `f` and `g` both vanish at the integers.
-/

public section

open scoped Real Topology

namespace Complex

/-- **Removable singularities of `f(ν) / sin νπ` at the integers.** Let `f` be entire and vanish
at every integer. If `H ν = f ν / sin νπ` for every non-integer `ν`, and `H n = (−1)ⁿ f′(n) / π`
at every integer `n`, then `H` is entire. -/
theorem differentiable_of_eq_div_sin {f H : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf₀ : ∀ n : ℤ, f n = 0) (hH : ∀ ν : ℂ, (∀ n : ℤ, ν ≠ n) → H ν = f ν / sin (ν * π))
    (hHn : ∀ n : ℤ, H n = (-1) ^ n * deriv f n / π) : Differentiable ℂ H := by
  intro ν₀
  by_cases hν₀ : ν₀ ∈ integerComplement
  · have hs₀ : sin (ν₀ * π) ≠ 0 := by
      rw [mul_comm]
      exact sin_pi_mul_ne_zero hν₀
    have hs : DifferentiableAt ℂ (fun μ : ℂ => sin (μ * π)) ν₀ := by fun_prop
    refine ((hf ν₀).div hs hs₀).congr_of_eventuallyEq ?_
    filter_upwards [hs.continuousAt.eventually_ne hs₀] with ν hν
    exact hH ν fun m hm => hν (by rw [hm, sin_int_mul_pi])
  obtain ⟨n, rfl⟩ : ∃ n : ℤ, (n : ℂ) = ν₀ := not_not.mp (mt mem_integerComplement_iff.mpr hν₀)
  have hb : (π : ℂ) * (-1) ^ n ≠ 0 :=
    mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (zpow_ne_zero _ (by norm_num))
  -- The slope of `sin νπ` at `n` is `π cos nπ = π (−1)ⁿ`.
  have hs' : HasDerivAt (fun μ : ℂ => sin (μ * π)) (π * (-1) ^ n) n :=
    ((hasDerivAt_mul_const (π : ℂ)).csin).congr_deriv (by rw [cos_int_mul_pi, mul_comm])
  have hHn' : H n = deriv f n / (π * (-1) ^ n) := by
    rw [hHn]
    simp only [div_eq_mul_inv, mul_inv, ← inv_zpow, inv_neg_one]
    ring
  refine TauCeti.differentiableAt_of_eventuallyEq_div (hf.analyticAt n)
    (Differentiable.analyticAt (by fun_prop) n) (hf₀ n) (sin_int_mul_pi n) ?_ hs' hb hHn' ?_
  · rw [div_mul_cancel₀ _ hb]
    exact (hf n).hasDerivAt
  · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) one_pos),
      self_mem_nhdsWithin] with ν hν hne
    exact hH ν (TauCeti.ne_intCast_of_mem_ball hν (Set.mem_compl_singleton_iff.mp hne))

/-- If `H ν = f ν / sin νπ` for every non-integer `ν` and `H` is continuous at an integer `n`,
then the quotient `f ν / sin νπ` tends to `H n` as `ν` tends to `n`. -/
theorem tendsto_div_sin_of_continuousAt {f H : ℂ → ℂ}
    (hH : ∀ ν : ℂ, (∀ m : ℤ, ν ≠ m) → H ν = f ν / sin (ν * π)) {n : ℤ}
    (hc : ContinuousAt H n) :
    Filter.Tendsto (fun ν => f ν / sin (ν * π)) (𝓝[≠] (n : ℂ)) (𝓝 (H n)) := by
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) one_pos),
    self_mem_nhdsWithin] with ν hν hne
  exact hH ν (TauCeti.ne_intCast_of_mem_ball hν hne)

/-- If `f` and `g` are entire and both vanish at every integer, then `f(z) g(z) / sin(πz)` is
entire: its singularities at the integers are removable, and Lean's value `0` there (division by
`0`) is the limit. -/
theorem differentiable_mul_div_sin_pi_mul {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (hf0 : ∀ k : ℤ, f k = 0) (hg0 : ∀ k : ℤ, g k = 0) :
    Differentiable ℂ fun z => f z * g z / sin (π * z) := by
  refine differentiable_of_eq_div_sin (hf.mul hg) (fun n => by simp [hf0 n])
    (fun ν _ => by rw [mul_comm ν]; rfl) fun n => ?_
  -- both sides vanish: the product and its derivative `f′ g + f g′` vanish at `n`
  simp [hf0 n, hg0 n, deriv_mul (hf n) (hg n)]

end Complex
