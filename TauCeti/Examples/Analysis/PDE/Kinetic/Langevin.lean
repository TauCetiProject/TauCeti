/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Kinetic.Langevin.MicroscopicCoercivity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Worked example: the constant in microscopic coercivity is optimal

For a function `f (x, ω) = g(x) ωᵢ`, linear in the velocity, the velocity average is zero and
`S f = -α f`. So at every position microscopic coercivity
(`TauCeti.mul_integral_sub_velocityAverage_sq_le`) is an equality, and the friction `α` cannot be
replaced by a larger constant.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InnerProductSpace Laplacian

namespace TauCeti.Examples.Langevin

variable {X ι : Type*}

/-- The function `f (x, ω) = g(x) ωᵢ` on phase space. -/
def velocityLinear (g : X → ℝ) (i : ι) (z : X × EuclideanSpace ℝ ι) : ℝ := g z.1 * z.2 i

/-- The value of `velocityLinear g i` at a position and a velocity. -/
@[simp]
theorem velocityLinear_apply (g : X → ℝ) (i : ι) (x : X) (v : EuclideanSpace ℝ ι) :
    velocityLinear g i (x, v) = g x * v i := (rfl)

variable [Fintype ι]

/-- `S f = -α f` for `f (x, ω) = g(x) ωᵢ`. -/
theorem langevinSym_velocityLinear (α β : ℝ) (g : X → ℝ) (i : ι) (z : X × EuclideanSpace ℝ ι) :
    langevinSym α β (velocityLinear g i) z = -α * velocityLinear g i z := by
  obtain ⟨x, v⟩ := z
  have h : (fun w ↦ velocityLinear g i (x, w)) =
      ⇑(g x • EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ ι →L[ℝ] ℝ) := by
    ext w
    simp
  rw [langevinSym_def, h, ContinuousLinearMap.laplacian, ContinuousLinearMap.fderiv]
  simp

variable [DecidableEq ι]

/-- The velocity average of `f (x, ω) = g(x) ωᵢ` is zero. -/
theorem velocityAverage_velocityLinear (β : ℝ) (g : X → ℝ) (i : ι) :
    velocityAverage β (velocityLinear g i) = 0 := by
  ext x
  simp [velocityAverage_def, integral_const_mul]

/-- For `f (x, ω) = g(x) ωᵢ` microscopic coercivity at a fixed position is an equality. -/
theorem mul_integral_velocityLinear_sq_eq (α β : ℝ) (g : X → ℝ) (i : ι) (x : X) :
    α * ∫ v, (velocityLinear g i (x, v) - velocityAverage β (velocityLinear g i) x) ^ 2
        ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) =
      -∫ v, langevinSym α β (velocityLinear g i) (x, v) * velocityLinear g i (x, v)
        ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) := by
  simp_rw [velocityAverage_velocityLinear, langevinSym_velocityLinear, mul_assoc,
    integral_const_mul, neg_mul, neg_neg, Pi.zero_apply, sub_zero, sq]

/-- The second moment of `f (x, ω) = g(x) ωᵢ` in the velocity is `β⁻¹ g(x)²`. -/
theorem integral_velocityLinear_sq {β : ℝ} (hβ : 0 ≤ β) (g : X → ℝ) (i : ι) (x : X) :
    ∫ v, velocityLinear g i (x, v) ^ 2 ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) =
      β⁻¹ * g x ^ 2 := by
  have h := variance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι))
    (Matrix.PosSemidef.one.smul (inv_nonneg.2 hβ) : (β⁻¹ • (1 : Matrix ι ι ℝ)).PosSemidef) i
  rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
  simp_rw [velocityLinear_apply, mul_pow, integral_const_mul, h]
  simp [mul_comm]

/-- **The constant `α` in microscopic coercivity is optimal.** If the inequality holds with a
constant `c` for the single function `f (x, ω) = g(x) ωᵢ` at a position with `g(x) ≠ 0`, then
`c ≤ α`. -/
theorem le_of_mul_integral_velocityLinear_sq_le {α β c : ℝ} (hβ : 0 < β) {g : X → ℝ} {i : ι} {x : X}
    (hx : g x ≠ 0)
    (h : c * ∫ v, (velocityLinear g i (x, v) - velocityAverage β (velocityLinear g i) x) ^ 2
        ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ)) ≤
      -∫ v, langevinSym α β (velocityLinear g i) (x, v) * velocityLinear g i (x, v)
        ∂multivariateGaussian 0 (β⁻¹ • (1 : Matrix ι ι ℝ))) : c ≤ α := by
  rw [← mul_integral_velocityLinear_sq_eq] at h
  simp_rw [velocityAverage_velocityLinear, Pi.zero_apply, sub_zero] at h
  rw [integral_velocityLinear_sq hβ.le] at h
  exact le_of_mul_le_mul_right h (by positivity)

end TauCeti.Examples.Langevin
