/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LotkaVolterra
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.LyapunovStability.DirectMethod

/-!
# Stable equilibria that are not asymptotically stable

A Lyapunov function whose derivative along the field vanishes identically is a first integral: it
is constant along every solution. Lyapunov's stability theorem
`TauCeti.isLyapunovStable_of_lyapunov` still makes the equilibrium Lyapunov stable, but no solution
from a nearby point other than the equilibrium can converge to it, because the first integral takes
a strictly larger value there than at the equilibrium. So the strict inequality in Lyapunov's
asymptotic stability theorem
`TauCeti.isAsymptoticallyStable_of_lyapunov` cannot be relaxed to the nonstrict one of the
stability theorem. This file proves this for two systems.

* The harmonic oscillator `x′ = y`, `y′ = -x` on `ℝ × ℝ`, whose origin is Lyapunov stable
  (`TauCeti.LyapunovStabilityExample.isLyapunovStable_harmonicOscillator`), is not asymptotically
  stable (`TauCeti.LyapunovStabilityExample.not_isAsymptoticallyStable_harmonicOscillator`): its
  solutions are rotations about the origin.
* For positive parameters, the equilibrium `(γ / δ, α / β)` of the Lotka–Volterra predator–prey
  system `x′ = x (α - β y)`, `y′ = y (δ x - γ)` is Lyapunov stable
  (`TauCeti.LyapunovStabilityExample.isLyapunovStable_lotkaVolterraField`), with the first integral
  `δ x - γ log x + β y - α log y`, shifted to vanish at the equilibrium, as Lyapunov function on a
  ball inside the open quadrant. It is not asymptotically stable
  (`TauCeti.LyapunovStabilityExample.not_isAsymptoticallyStable_lotkaVolterraField`).

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, §6.6 (Theorems 6.13 and 6.14 and the
  example on p. 202) and §7.1.
-/

public section

open Filter Metric Set Topology

namespace TauCeti.LyapunovStabilityExample

/-! ### The harmonic oscillator -/

/-- **The harmonic oscillator is not asymptotically stable.** The origin is not an asymptotically
stable equilibrium of `x′ = y`, `y′ = -x`: the solution `t ↦ (a cos t, -a sin t)` from `(a, 0)`
keeps `x ^ 2 + y ^ 2 = a ^ 2`. -/
theorem not_isAsymptoticallyStable_harmonicOscillator :
    ¬ IsAsymptoticallyStable (fun p : ℝ × ℝ ↦ (p.2, -p.1)) 0 := by
  intro hst
  obtain ⟨-, δ, hδ, h⟩ := isAsymptoticallyStable_iff.1 hst
  set a := δ / 2
  have ha : 0 < a := half_pos hδ
  have haδ : a < δ := half_lt_self hδ
  have hη : IsIntegralCurve (fun t ↦ (a * Real.cos t, -(a * Real.sin t)))
      (fun _ (p : ℝ × ℝ) ↦ (p.2, -p.1)) := fun t ↦ by
    have h1 : HasDerivAt (fun t ↦ a * Real.cos t) (a * -Real.sin t) t :=
      (Real.hasDerivAt_cos t).const_mul a
    have h2 : HasDerivAt (fun t ↦ -(a * Real.sin t)) (-(a * Real.cos t)) t :=
      ((Real.hasDerivAt_sin t).const_mul a).neg
    exact HasDerivAt.congr_deriv (HasDerivAt.prodMk h1 h2) (by simp)
  have hmem := mem_forwardSolutions_of_isIntegralCurve hη (x := (a, 0)) (by simp)
  have hlim := (h (a, 0) (by simpa [abs_of_pos ha, haδ] using hδ)).2 _ hmem
  -- Along the solution, `x ^ 2 + y ^ 2` keeps the value `a ^ 2`, but it would tend to `0`.
  have hV := ((show Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 by fun_prop).tendsto 0).comp hlim
  have hconst : (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) ∘
      (fun t ↦ (a * Real.cos t, -(a * Real.sin t))) = fun _ ↦ a ^ 2 := by
    ext t
    simp only [Function.comp_apply]
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [hconst] at hV
  exact ha.ne' (pow_eq_zero_iff two_ne_zero |>.1 (by simpa using tendsto_const_nhds_iff.1 hV))

/-! ### The predator–prey equilibrium -/

section LotkaVolterra

variable {α β γ δ : ℝ}

/-- Points within `min (γ / δ) (α / β)` of the equilibrium `(γ / δ, α / β)` lie in the open
quadrant. -/
private theorem pos_of_mem_ball_lotkaVolterra {z : ℝ × ℝ}
    (hz : z ∈ ball (γ / δ, α / β) (min (γ / δ) (α / β))) : 0 < z.1 ∧ 0 < z.2 := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, lt_min_iff, lt_min_iff]
    at hz
  constructor
  · linarith [neg_abs_le (z.1 - γ / δ), hz.1.1]
  · linarith [neg_abs_le (z.2 - α / β), hz.2.2]

/-- **The predator–prey equilibrium is Lyapunov stable.** For positive parameters, the equilibrium
`(γ / δ, α / β)` of the Lotka–Volterra system `x′ = x (α - β y)`, `y′ = y (δ x - γ)` is Lyapunov
stable. The first integral `δ x - γ log x + β y - α log y`, shifted to vanish at the equilibrium,
is a Lyapunov function for it. -/
theorem isLyapunovStable_lotkaVolterraField (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ) :
    IsLyapunovStable (lotkaVolterraField α β γ δ) (γ / δ, α / β) := by
  refine isLyapunovStable_of_lyapunov (V := fun z ↦ lotkaVolterraIntegral α β γ δ z -
      lotkaVolterraIntegral α β γ δ (γ / δ, α / β)) (r := min (γ / δ) (α / β))
    contDiff_lotkaVolterraField (lt_min (div_pos hγ hδ) (div_pos hα hβ)) (fun z hz ↦ ?_)
    (sub_self _) (fun z hz hne ↦ ?_) fun z hz ↦ ?_ <;>
  obtain ⟨h1, h2⟩ := pos_of_mem_ball_lotkaVolterra hz
  · exact ((differentiableAt_lotkaVolterraIntegral h1.ne' h2.ne').sub_const
      _).differentiableWithinAt
  · exact sub_pos.2 (lotkaVolterraIntegral_div_div_lt hα.le hβ hγ.le hδ h1 h2 hne)
  · rw [fderiv_sub_const, fderiv_lotkaVolterraIntegral_lotkaVolterraField h1.ne' h2.ne']

/-- **The predator–prey equilibrium is not asymptotically stable.** For positive parameters, the
equilibrium `(γ / δ, α / β)` of the Lotka–Volterra system is not asymptotically stable: the first
integral is constant along every solution in the open quadrant and takes its strict minimum at the
equilibrium, so no solution from another point of the open quadrant tends to the equilibrium. -/
theorem not_isAsymptoticallyStable_lotkaVolterraField (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hδ : 0 < δ) : ¬ IsAsymptoticallyStable (lotkaVolterraField α β γ δ) (γ / δ, α / β) := by
  intro hst
  obtain ⟨-, ε, hε, h⟩ := isAsymptoticallyStable_iff.1 hst
  have hρ : 0 < γ / δ := div_pos hγ hδ
  have hσ : 0 < α / β := div_pos hα hβ
  set z₀ : ℝ × ℝ := (γ / δ + ε / 2, α / β) with hz₀
  have h1 : 0 < z₀.1 := by positivity
  have hne : z₀ ≠ (γ / δ, α / β) := fun h ↦ (half_pos hε).ne' (by simpa [hz₀] using h)
  obtain ⟨⟨w, hw⟩, hall⟩ := h z₀ (by simpa [hz₀, Prod.dist_eq, abs_of_pos hε] using hε)
  obtain ⟨hw0, hwc⟩ := mem_forwardSolutions_iff.1 hw
  -- The first integral keeps its value at `z₀` along `w`, but would tend to its value at the
  -- equilibrium.
  have hconst : ∀ᶠ t in atTop, lotkaVolterraIntegral α β γ δ (w t) =
      lotkaVolterraIntegral α β γ δ z₀ := (eventually_ge_atTop 0).mono fun t ht ↦ hw0 ▸
    lotkaVolterraIntegral_eq ordConnected_Ici hwc self_mem_Ici (hw0 ▸ h1.ne') (hw0 ▸ hσ.ne') ht
  have hlim := (differentiableAt_lotkaVolterraIntegral (α := α) (β := β) (γ := γ) (δ := δ)
    hρ.ne' hσ.ne').continuousAt.tendsto.comp (hall w hw)
  exact (lotkaVolterraIntegral_div_div_lt hα.le hβ hγ.le hδ h1 hσ hne).ne
    (tendsto_nhds_unique (tendsto_const_nhds.congr' (hconst.mono fun _ h ↦ h.symm)) hlim).symm

end LotkaVolterra

end TauCeti.LyapunovStabilityExample
