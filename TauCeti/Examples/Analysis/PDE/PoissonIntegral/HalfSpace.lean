/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace

/-!
# The normalizing constant of the Poisson kernel of a half-space

For the half-space `ℝⁿ × (0, ∞)` of `ℝ^{n+1}`, with boundary `ℝⁿ`, the Poisson kernel is
`c t / (‖y - x'‖² + t²) ^ ((n + 1) / 2)` for a pole `x = (x', t)` and a boundary point `y`, that is
`c t ‖y - x‖ ^ (-(n + 1))`. Requiring it to integrate to `1` over the boundary for a pole with
`t > 0` determines the constant: the kernel `c t ‖y - x‖ ^ (-(n + 1))` has mass one if and only if

`c = Γ((n + 1) / 2) / π ^ ((n + 1) / 2)`

(`TauCeti.Examples.HalfSpacePoisson.integral_mul_inner_mul_norm_sub_rpow_eq_one_iff`). The
half-space is stated with an arbitrary unit inward normal `v`, the height of the pole being
`t = ⟪v, x⟫`, and its boundary is the hyperplane `v^⊥` with its Lebesgue measure. The constant
is that of `TauCeti.halfSpacePoissonKernel`, written through the Gamma function in
`TauCeti.halfSpacePoissonKernel_eq_Gamma`, whose mass one is
`TauCeti.integral_halfSpacePoissonKernel`.

## Main declarations

* `TauCeti.Examples.HalfSpacePoisson.integral_mul_inner_mul_norm_sub_rpow_eq_one_iff`: the mass of
  `c t ‖y - x‖ ^ (-(n + 1))` over the boundary is `1` exactly when
  `c = Γ((n + 1) / 2) / π ^ ((n + 1) / 2)`.

## References

* L. C. Evans, *Partial Differential Equations*, Section 2.2.4.
* E. M. Stein, G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*, Chapter II,
  Section 1.
-/

public section

namespace TauCeti.Examples.HalfSpacePoisson

open MeasureTheory

open scoped RealInnerProductSpace

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The normalization of the half-space Poisson kernel.** For the half-space of `ℝ^{n+1}` with
unit inward normal `v`, a pole `x` at height `t = ⟪v, x⟫ > 0` and a constant `c`, the kernel
`c t ‖y - x‖ ^ (-(n + 1))` integrates to `1` over the boundary hyperplane `v^⊥` if and only if
`c = Γ((n + 1) / 2) / π ^ ((n + 1) / 2)`. -/
theorem integral_mul_inner_mul_norm_sub_rpow_eq_one_iff (v : {w : E // ‖w‖ = 1}) {x : E}
    (hx : 0 < ⟪(v : E), x⟫) (c : ℝ) :
    ∫ y : (ℝ ∙ (v : E))ᗮ, c * ⟪(v : E), x⟫ * ‖(y : E) - x‖ ^ (-((n + 1 : ℕ) : ℝ)) = 1 ↔
      c = Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) := by
  have hΓ : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 0 < Real.pi ^ (((n : ℝ) + 1) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have hc₀ : Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) ≠ 0 :=
    (div_pos hΓ hπ).ne'
  -- The integrand is `c / c₀` times the Poisson kernel, which has mass one.
  have hK (y : (ℝ ∙ (v : E))ᗮ) :
      c * ⟪(v : E), x⟫ * ‖(y : E) - x‖ ^ (-((n + 1 : ℕ) : ℝ)) =
        c / (Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2)) *
          halfSpacePoissonKernel (n + 1) v x y := by
    rw [halfSpacePoissonKernel_eq_Gamma]
    push_cast
    field_simp
  simp_rw [hK]
  rw [integral_const_mul, integral_halfSpacePoissonKernel v hx, mul_one, div_eq_one_iff_eq hc₀]

end TauCeti.Examples.HalfSpacePoisson
