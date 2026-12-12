/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.SpecialFunctions.Bessel.Basic

/-!
# The fundamental pair of Bessel solutions

For every complex order `ν`, the functions `Complex.besselJ ν` and `Complex.besselY ν`
span the holomorphic solutions of Bessel's equation on every preconnected open subset of
the principal slit plane. On a nonempty such domain the two coefficients are unique.
In particular, every solution on the slit plane has a unique representation as
`c.1 * Complex.besselJ ν z + c.2 * Complex.besselY ν z`.

This includes integer orders: the pair `J_ν`, `J_{-ν}` becomes dependent there, whereas
the Wronskian of `J_ν`, `Y_ν` is always `2 / (π * z)` on the slit plane.
The span argument uses `IsOpen.exists_eq_mul_add_mul_of_secondOrderLinearEquation`
with the Wronskian `Complex.besselJ_mul_deriv_besselY_sub`.

## References

* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §9.1.
* NIST *Digital Library of Mathematical Functions*, §10.2(ii), §10.5,
  <https://dlmf.nist.gov/10.2>, <https://dlmf.nist.gov/10.5>.
-/

public section

open Set Filter Topology

/-- The Bessel functions `J_ν`, `Y_ν` span the holomorphic solutions of Bessel's equation on
every preconnected open subset of the slit plane, for every complex order `ν`. -/
theorem IsOpen.exists_eq_mul_besselJ_add_mul_besselY_of_bessel_ode {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ Complex.slitPlane)
    (ν : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hode : ∀ z ∈ U,
      z ^ 2 * deriv (deriv f) z + z * deriv f z + (z ^ 2 - ν ^ 2) * f z = 0) :
    ∃ a b : ℂ, ∀ z ∈ U, f z = a * Complex.besselJ ν z + b * Complex.besselY ν z := by
  obtain rfl | ⟨z₀, hz₀⟩ := U.eq_empty_or_nonempty
  · exact ⟨0, 0, by simp⟩
  have hW : Complex.besselJ ν z₀ * deriv (Complex.besselY ν) z₀ -
      deriv (Complex.besselJ ν) z₀ * Complex.besselY ν z₀ ≠ 0 := by
    rw [Complex.besselJ_mul_deriv_besselY_sub ν (hUs hz₀)]
    exact div_ne_zero (by norm_num) (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.slitPlane_ne_zero (hUs hz₀)))
  exact hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ
    (P := fun z => z ^ 2) (Q := id) (R := fun z => z ^ 2 - ν ^ 2)
    (fun z hz => pow_ne_zero 2 (Complex.slitPlane_ne_zero (hUs hz.1)))
    ((Complex.analyticOnNhd_besselJ ν).differentiableOn.mono hUs)
    ((Complex.analyticOnNhd_besselY ν).differentiableOn.mono hUs) hf
    (fun z hz => Complex.besselJ_ode ν (hUs hz.1))
    (fun z hz => Complex.besselY_ode ν (hUs hz.1))
    (fun z hz => hode z hz.1) hz₀ hW

/-- On a nonempty preconnected open subset of the slit plane, a holomorphic solution of
Bessel's equation has unique constant coefficients in the fundamental pair `J_ν`, `Y_ν`. -/
theorem IsOpen.existsUnique_eqOn_besselJ_add_besselY_of_bessel_ode {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ Complex.slitPlane)
    (hne : U.Nonempty) (ν : ℂ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hode : ∀ z ∈ U,
      z ^ 2 * deriv (deriv f) z + z * deriv f z + (z ^ 2 - ν ^ 2) * f z = 0) :
    ∃! c : ℂ × ℂ, EqOn f
      (fun z => c.1 * Complex.besselJ ν z + c.2 * Complex.besselY ν z) U := by
  obtain ⟨a, b, hab⟩ := hU.exists_eq_mul_besselJ_add_mul_besselY_of_bessel_ode hUc hUs ν hf hode
  refine ⟨(a, b), hab, ?_⟩
  rintro ⟨c, d⟩ hcd
  obtain ⟨z₀, hz₀⟩ := hne
  have hJ := (Complex.analyticAt_besselJ ν (hUs hz₀)).differentiableAt
  have hY := (Complex.analyticOnNhd_besselY ν z₀ (hUs hz₀)).differentiableAt
  have heq : (fun z => c * Complex.besselJ ν z + d * Complex.besselY ν z) =ᶠ[𝓝 z₀]
      (fun z => a * Complex.besselJ ν z + b * Complex.besselY ν z) :=
    eventually_of_mem (hU.mem_nhds hz₀) fun z hz => (hcd hz).symm.trans (hab z hz)
  have hd : c * deriv (Complex.besselJ ν) z₀ + d * deriv (Complex.besselY ν) z₀ =
      a * deriv (Complex.besselJ ν) z₀ + b * deriv (Complex.besselY ν) z₀ :=
    ((hJ.hasDerivAt.const_mul c).add (hY.hasDerivAt.const_mul d)).unique
      (((hJ.hasDerivAt.const_mul a).add (hY.hasDerivAt.const_mul b)).congr_of_eventuallyEq heq)
  have hv := heq.eq_of_nhds
  have hW := Complex.besselJ_mul_deriv_besselY_sub ν (hUs hz₀)
  have hW0 : (2 : ℂ) / (Real.pi * z₀) ≠ 0 := div_ne_zero (by norm_num)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      (Complex.slitPlane_ne_zero (hUs hz₀)))
  apply Prod.ext
  · apply (mul_right_inj' hW0).mp
    linear_combination deriv (Complex.besselY ν) z₀ * hv - Complex.besselY ν z₀ * hd -
      (c - a) * hW
  · apply (mul_right_inj' hW0).mp
    linear_combination Complex.besselJ ν z₀ * hd - deriv (Complex.besselJ ν) z₀ * hv -
      (d - b) * hW

namespace Complex

/-- Every holomorphic solution of Bessel's equation on the principal slit plane is a unique
constant linear combination of `J_ν` and `Y_ν`, including at integer orders. -/
theorem existsUnique_eqOn_besselJ_add_besselY_of_bessel_ode (ν : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlane)
    (hode : ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv f) z + z * deriv f z + (z ^ 2 - ν ^ 2) * f z = 0) :
    ∃! c : ℂ × ℂ, EqOn f (fun z => c.1 * besselJ ν z + c.2 * besselY ν z) slitPlane :=
  isOpen_slitPlane.existsUnique_eqOn_besselJ_add_besselY_of_bessel_ode
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    Subset.rfl ⟨1, one_mem_slitPlane⟩ ν hf hode

end Complex
