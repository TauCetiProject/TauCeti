/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TwoMulIntMulPi

/-!
# The Bessel function of the second kind

For a complex order `ν` that is not an integer, the Bessel function of the second kind is

`Y_ν(z) = (J_ν(z) cos νπ − J_{−ν}(z)) / sin νπ`          (DLMF 10.2.3),

and at an integer order `n` it is

`Y_n(z) = π⁻¹ (∂_ν J_ν(z)|_{ν=n} + (−1)ⁿ ∂_ν J_ν(z)|_{ν=−n})`          (DLMF 10.2.4),

with the principal power in Mathlib's `Complex.besselJ`. At an integer order the quotient
10.2.3 is `0/0`, because `J_{−n} = (−1)ⁿ J_n`. This file shows that the two cases glue together:
for every `z ≠ 0`, `ν ↦ Y_ν(z)` is entire, and each integer value 10.2.4 is the limit of the
quotient 10.2.3. The proof is the removable-singularity argument: near `n`, both the numerator
and `sin νπ` vanish to first order at `n`, so the quotient is the ratio of their slopes at `n`,
which is holomorphic there and takes the value 10.2.4 by l'Hôpital's rule. Since
`∂_ν J_ν(z)` is holomorphic in `z`, `Y_ν` is holomorphic on the slit plane for every order.

## Main definitions

* `Complex.besselY`: the Bessel function of the second kind `Y_ν(z)`.

## Main results

* `Complex.besselY_eq_div_sin`, `Complex.besselY_intCast`: the values 10.2.3 off the integers and
  10.2.4 at the integers.
* `Complex.besselY_zero_left`: `Y_0(z) = (2/π) ∂_ν J_ν(z)|_{ν=0}` (DLMF 10.15.5).
* `Complex.differentiable_besselY_left`: for `z ≠ 0`, `ν ↦ Y_ν(z)` is entire.
* `Complex.tendsto_besselY_intCast`: for `z ≠ 0`, the quotient 10.2.3 tends to `Y_n(z)` as
  `ν → n`.
* `Complex.analyticOnNhd_besselY`: `Y_ν` is holomorphic on the slit plane.

## References

* *NIST Digital Library of Mathematical Functions*, 10.2.3, 10.2.4 and 10.15.5,
  <https://dlmf.nist.gov/10.2>, <https://dlmf.nist.gov/10.15>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, (5.03)–(5.05).
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (4.5.5)–(4.5.6).
-/

public section

noncomputable section

open Filter Set
open scoped Real Topology

namespace Complex

open scoped Classical in
/-- The Bessel function of the second kind `Y_ν(z)`: DLMF 10.2.3 off the integers, and DLMF 10.2.4,
`Y_n(z) = π⁻¹ (∂_ν J_ν(z)|_{ν=n} + (−1)ⁿ ∂_ν J_ν(z)|_{ν=−n})`, at an integer order `n`, with `(−1)ⁿ`
written `cos nπ`. -/
@[pp_nodot]
def besselY (ν z : ℂ) : ℂ :=
  if ∃ n : ℤ, (n : ℂ) = ν then
    (deriv (fun μ => besselJ μ z) ν + cos (ν * π) * deriv (fun μ => besselJ μ z) (-ν)) / π
  else (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π)

/-- Off the integers, `Y_ν(z) = (J_ν(z) cos νπ − J_{−ν}(z)) / sin νπ` (DLMF 10.2.3). -/
theorem besselY_eq_div_sin {ν : ℂ} (hν : ∀ n : ℤ, ν ≠ n) (z : ℂ) :
    besselY ν z = (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π) := by
  rw [besselY, ite_eq_right]
  rintro ⟨n, rfl⟩
  exact hν n rfl

/-- At an integer order, `Y_n(z) = π⁻¹ (∂_ν J_ν(z)|_{ν=n} + (−1)ⁿ ∂_ν J_ν(z)|_{ν=−n})`
(DLMF 10.2.4). -/
theorem besselY_intCast (n : ℤ) (z : ℂ) :
    besselY n z = (deriv (fun μ => besselJ μ z) n +
      (-1) ^ n * deriv (fun μ => besselJ μ z) (-n)) / π := by
  rw [besselY, ite_eq_left ⟨n, rfl⟩, cos_int_mul_pi]

/-- `Y_0(z) = (2/π) ∂_ν J_ν(z)|_{ν=0}` (DLMF 10.15.5). -/
theorem besselY_zero_left (z : ℂ) :
    besselY 0 z = 2 / π * deriv (fun μ => besselJ μ z) 0 := by
  rw [← Int.cast_zero, besselY_intCast]
  simp
  ring

/-- An integer within distance `1` of an integer `n` is `n`. -/
private theorem intCast_eq_of_norm_sub_lt_one {m n : ℤ} (h : ‖(m : ℂ) - n‖ < 1) : m = n := by
  rw [← Int.cast_sub, norm_intCast, ← Int.cast_abs] at h
  have : |m - n| < 1 := by exact_mod_cast h
  rwa [Int.abs_lt_one_iff, sub_eq_zero] at this

/-- Near an integer `n`, `Y_ν(z)` is the ratio of the slopes at `n` of the numerator
`J_ν(z) cos νπ − J_{−ν}(z)` and the denominator `sin νπ` of DLMF 10.2.3; both vanish at `n`. -/
private theorem besselY_eventuallyEq_dslope_div_dslope {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    (besselY · z) =ᶠ[𝓝 (n : ℂ)] fun ν =>
      dslope (fun μ => besselJ μ z * cos (μ * π) - besselJ (-μ) z) n ν /
        dslope (fun μ => sin (μ * π)) n ν := by
  set J : ℂ → ℂ := fun μ => besselJ μ z with hJ_def
  set f : ℂ → ℂ := fun μ => J μ * cos (μ * π) - J (-μ) with hf_def
  set s : ℂ → ℂ := fun μ => sin (μ * π)
  have hJ := differentiable_besselJ_left hz
  have hfn : f n = 0 := by
    simp only [hf_def, hJ_def, cos_int_mul_pi, besselJ_neg_int]
    ring
  have hsn : s n = 0 := sin_int_mul_pi n
  have hcos : cos ((n : ℂ) * π) ^ 2 = 1 := by
    rw [cos_int_mul_pi, ← zpow_natCast, ← zpow_mul]
    exact (even_two.mul_left n).neg_one_zpow
  filter_upwards [Metric.ball_mem_nhds (n : ℂ) one_pos] with ν hν
  rcases eq_or_ne ν n with rfl | hne
  · -- At `n` itself, the ratio of the derivatives is l'Hôpital's value DLMF 10.2.4.
    have hf' : HasDerivAt f (deriv J n * cos (n * π) + J n * (-sin (n * π) * π) -
        deriv J (-n) * (-1)) n := by
      refine ((hJ n).hasDerivAt.mul ?_).sub ?_
      · simpa using ((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).ccos
      · exact (hJ _).hasDerivAt.comp (n : ℂ) (hasDerivAt_neg (n : ℂ))
    have hs' : HasDerivAt s (cos (n * π) * π) n := by
      simpa using ((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).csin
    rw [dslope_same, dslope_same, hf'.deriv, hs'.deriv, besselY, ite_eq_left ⟨n, rfl⟩,
      sin_int_mul_pi]
    have hc₀ : cos (n * π) ≠ 0 := by
      intro h
      simp [h] at hcos
    field_simp
    linear_combination (deriv J (-n)) * hcos
  · -- Away from `n`, the ball contains no integer, and the slopes cancel the factor `ν - n`.
    have hν' : ∀ m : ℤ, ν ≠ m := by
      rintro m rfl
      refine hne (congrArg _ (intCast_eq_of_norm_sub_lt_one ?_))
      simpa [dist_eq_norm] using hν
    rw [besselY_eq_div_sin hν', dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field,
      slope_def_field, hfn, hsn, sub_zero, sub_zero,
      div_div_div_cancel_right₀ (sub_ne_zero.mpr hne)]

/-- For `z ≠ 0`, `Y_ν(z)` is an entire function of the order `ν`: the quotient DLMF 10.2.3 has
removable singularities at the integers, where its values are DLMF 10.2.4. -/
theorem differentiable_besselY_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ fun ν => besselY ν z := by
  have hJ := differentiable_besselJ_left hz
  have hf : Differentiable ℂ fun μ => besselJ μ z * cos (μ * π) - besselJ (-μ) z :=
    (hJ.mul (by fun_prop)).sub (hJ.comp differentiable_neg)
  have hs : Differentiable ℂ fun μ : ℂ => sin (μ * π) := by fun_prop
  intro ν₀
  by_cases hs₀ : sin (ν₀ * π) = 0
  · obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp hs₀
    obtain rfl : ν₀ = n := mul_right_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) hn
    refine DifferentiableAt.congr_of_eventuallyEq ?_ (besselY_eventuallyEq_dslope_div_dslope hz n)
    have hd (g : ℂ → ℂ) (hg : Differentiable ℂ g) : DifferentiableAt ℂ (dslope g n) n :=
      ((differentiableOn_dslope univ_mem).mpr hg.differentiableOn).differentiableAt univ_mem
    refine (hd _ hf).div (hd _ hs) ?_
    have hs' : HasDerivAt (fun μ : ℂ => sin (μ * π)) (cos (n * π) * π) n := by
      simpa using ((hasDerivAt_id (n : ℂ)).mul_const (π : ℂ)).csin
    rw [dslope_same, hs'.deriv, cos_int_mul_pi]
    exact mul_ne_zero (zpow_ne_zero _ (by norm_num)) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  · refine DifferentiableAt.congr_of_eventuallyEq ((hf ν₀).div (hs ν₀) hs₀) ?_
    filter_upwards [(hs ν₀).continuousAt.eventually_ne hs₀] with ν hν
    refine besselY_eq_div_sin (fun m hm => hν ?_) z
    rw [hm, sin_int_mul_pi]

/-- For `z ≠ 0`, the quotient DLMF 10.2.3 tends to `Y_n(z)` as the order tends to an integer
`n`. -/
theorem tendsto_besselY_intCast {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    Tendsto (fun ν => (besselJ ν z * cos (ν * π) - besselJ (-ν) z) / sin (ν * π))
      (𝓝[≠] (n : ℂ)) (𝓝 (besselY n z)) := by
  refine ((differentiable_besselY_left hz n).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (n : ℂ) one_pos),
    self_mem_nhdsWithin] with ν hν hne
  refine besselY_eq_div_sin (fun m hm => hne ?_) z
  rw [hm] at hν ⊢
  exact congrArg _ (intCast_eq_of_norm_sub_lt_one (by simpa [dist_eq_norm] using hν))

/-- `Y_ν` is holomorphic on the slit plane, for every order `ν`. -/
theorem analyticOnNhd_besselY (ν : ℂ) : AnalyticOnNhd ℂ (besselY ν) slitPlane := by
  by_cases hν : ∃ n : ℤ, (n : ℂ) = ν
  · obtain ⟨n, rfl⟩ := hν
    rw [funext (besselY_intCast n)]
    intro z hz
    exact ((analyticOnNhd_deriv_besselJ_left _ z hz).add
      (analyticAt_const.mul (analyticOnNhd_deriv_besselJ_left _ z hz))).div_const
  · push Not at hν
    rw [funext (besselY_eq_div_sin fun n h => hν n h.symm)]
    intro z hz
    exact (((analyticAt_besselJ ν hz).mul analyticAt_const).sub
      (analyticAt_besselJ (-ν) hz)).div_const

end Complex
