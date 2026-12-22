/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.Y
import TauCeti.Analysis.ODE.Complex.Wronskian
import TauCeti.Analysis.ODE.Wronskian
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

Bessel's equation is also used in the normalized form `w′′ + w′/z + (1 − ν²/z²) w = 0`, with the
same span (`IsOpen.exists_eq_mul_besselJ_add_mul_besselY_of_normalized_bessel_ode`). For `z ≠ 0`
the two forms are equivalent (`Ne.add_div_add_sub_div_sq_mul_eq_zero_iff`, for the equation
`w′′ + w′/z + (σ − ν²/z²) w = 0` with any `σ`).

## References

* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, §9.3, p. 226.
* NIST *Digital Library of Mathematical Functions*, §10.2(ii), §10.5,
  <https://dlmf.nist.gov/10.2>, <https://dlmf.nist.gov/10.5>.
-/

public section

open Set Filter Topology

/-- Multiplying the Bessel-type equation `a + b/z + (σ − ν²/z²) c = 0` by `z²`, in any field. -/
theorem Ne.add_div_add_sub_div_sq_mul_eq_zero_iff {K : Type*} [Field K]
    {σ ν z a b c : K} (hz : z ≠ 0) :
    a + b / z + (σ - ν ^ 2 / z ^ 2) * c = 0 ↔ z ^ 2 * a + z * b + (σ * z ^ 2 - ν ^ 2) * c = 0 := by
  constructor <;> intro h
  · field_simp at h
    linear_combination h
  · field_simp
    linear_combination h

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
  exact hU.exists_eq_mul_add_mul_of_secondOrderLinearEquation hUc dense_univ
    (P := fun z => z ^ 2) (Q := id) (R := fun z => z ^ 2 - ν ^ 2)
    (fun z hz => pow_ne_zero 2 (Complex.slitPlane_ne_zero (hUs hz.1)))
    ((Complex.analyticOnNhd_besselJ ν).differentiableOn.mono hUs)
    ((Complex.analyticOnNhd_besselY ν).differentiableOn.mono hUs) hf
    (fun z hz => Complex.besselJ_ode ν (hUs hz.1))
    (fun z hz => Complex.besselY_ode ν (hUs hz.1))
    (fun z hz => hode z hz.1) hz₀
    (Complex.besselJ_mul_deriv_besselY_sub_ne_zero ν (hUs hz₀))

/-- `J_ν`, `Y_ν` span the solutions of `w′′ + w′/z + (1 − ν²/z²) w = 0` on any preconnected
open subset of the slit plane. -/
theorem IsOpen.exists_eq_mul_besselJ_add_mul_besselY_of_normalized_bessel_ode {U : Set ℂ}
    (hU : IsOpen U) (hUc : IsPreconnected U) (hUs : U ⊆ Complex.slitPlane)
    (ν : ℂ) (u : ℂ → ℂ) (hu : DifferentiableOn ℂ u U)
    (h : ∀ z ∈ U, deriv^[2] u z + deriv u z / z + (1 - ν ^ 2 / z ^ 2) * u z = 0) :
    ∃ A B : ℂ, ∀ z ∈ U, u z = A * Complex.besselJ ν z + B * Complex.besselY ν z :=
  hU.exists_eq_mul_besselJ_add_mul_besselY_of_bessel_ode
    hUc hUs ν hu fun z hz ↦ by
      have hz₀ := Complex.slitPlane_ne_zero (hUs hz)
      have h' := hz₀.add_div_add_sub_div_sq_mul_eq_zero_iff.mp (h z hz)
      rw [Function.iterate_succ_apply', Function.iterate_one] at h'
      linear_combination h'

/-- On a nonempty preconnected open subset of the slit plane, a holomorphic solution of
Bessel's equation has unique constant coefficients in the fundamental pair `J_ν`, `Y_ν`. -/
theorem IsOpen.existsUnique_eqOn_mul_besselJ_add_mul_besselY_of_bessel_ode {U : Set ℂ}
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
  exact Prod.ext_iff.mpr (hJ.eq_and_eq_of_wronskian_ne_zero hY
    (Complex.besselJ_mul_deriv_besselY_sub_ne_zero ν (hUs hz₀)) heq)

namespace Complex

/-- Every holomorphic solution of Bessel's equation on the principal slit plane is a unique
constant linear combination of `J_ν` and `Y_ν`, including at integer orders. -/
theorem existsUnique_eqOn_mul_besselJ_add_mul_besselY_of_bessel_ode (ν : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f slitPlane)
    (hode : ∀ z ∈ slitPlane,
      z ^ 2 * deriv (deriv f) z + z * deriv f z + (z ^ 2 - ν ^ 2) * f z = 0) :
    ∃! c : ℂ × ℂ, EqOn f (fun z => c.1 * besselJ ν z + c.2 * besselY ν z) slitPlane :=
  isOpen_slitPlane.existsUnique_eqOn_mul_besselJ_add_mul_besselY_of_bessel_ode
    (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
    Subset.rfl ⟨1, one_mem_slitPlane⟩ ν hf hode

end Complex
