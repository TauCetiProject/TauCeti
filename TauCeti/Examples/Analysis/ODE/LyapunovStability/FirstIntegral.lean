/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LotkaVolterra
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import TauCeti.Analysis.ODE.LyapunovStability.DirectMethod
import TauCeti.Examples.Analysis.ODE.LyapunovStability

/-!
# Stable equilibria that are not asymptotically stable

A Lyapunov function whose derivative along the field vanishes identically is a first integral: it
is constant along every solution. Lyapunov's stability theorem
`TauCeti.isLyapunovStable_of_lyapunov` still makes the equilibrium Lyapunov stable, but no solution
from a nearby point other than the equilibrium can converge to it, because the first integral takes
a strictly larger value there than at the equilibrium
(`TauCeti.not_isAsymptoticallyStable_of_fderiv_apply_eq_zero`). So the strict inequality in
Lyapunov's asymptotic stability theorem
`TauCeti.isAsymptoticallyStable_of_lyapunov` cannot be relaxed to the nonstrict one of the
stability theorem. This file applies this to two systems.

* The harmonic oscillator `x′ = y`, `y′ = -x` on `ℝ × ℝ`, whose origin is Lyapunov stable
  (`TauCeti.LyapunovStabilityExample.isLyapunovStable_harmonicOscillator`), is not asymptotically
  stable (`TauCeti.LyapunovStabilityExample.not_isAsymptoticallyStable_harmonicOscillator`): its
  energy `x ^ 2 + y ^ 2` is a first integral.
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
stable equilibrium of `x′ = y`, `y′ = -x`: the energy `x ^ 2 + y ^ 2` is a first integral, and it
is nonzero away from the origin. -/
theorem not_isAsymptoticallyStable_harmonicOscillator :
    ¬ IsAsymptoticallyStable (fun p : ℝ × ℝ ↦ (p.2, -p.1)) 0 := by
  refine not_isAsymptoticallyStable_of_fderiv_apply_eq_zero
    (V := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) one_pos (by fun_prop)
    (fun p _ ↦ fderiv_energy_harmonicOscillator p) ?_
  -- The energy `t ^ 2` of the points `(t, 0)` with `t ≠ 0`, which tend to the origin, is nonzero.
  have ht : Tendsto (fun t : ℝ ↦ (t, (0 : ℝ))) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.prodMk continuous_const).tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
  exact ht.frequently (eventually_nhdsWithin_of_forall fun t (h : t ≠ 0) ↦ by
    simpa using h).frequently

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
  have hr : 0 < min (γ / δ) (α / β) := lt_min (div_pos hγ hδ) (div_pos hα hβ)
  refine not_isAsymptoticallyStable_of_fderiv_apply_eq_zero (V := lotkaVolterraIntegral α β γ δ)
    hr (fun z hz ↦ ?_) (fun z hz ↦ ?_) ?_
  · obtain ⟨h1, h2⟩ := pos_of_mem_ball_lotkaVolterra hz
    exact (differentiableAt_lotkaVolterraIntegral h1.ne' h2.ne').differentiableWithinAt
  · obtain ⟨h1, h2⟩ := pos_of_mem_ball_lotkaVolterra hz
    exact fderiv_lotkaVolterraIntegral_lotkaVolterraField h1.ne' h2.ne'
  -- On the punctured ball the first integral is strictly larger than at the equilibrium.
  have hne : ∀ᶠ z in 𝓝[≠] (γ / δ, α / β), lotkaVolterraIntegral α β γ δ z ≠
      lotkaVolterraIntegral α β γ δ (γ / δ, α / β) :=
    eventually_nhdsWithin_iff.2 (eventually_of_mem (ball_mem_nhds _ hr) fun z hz hne ↦
      (lotkaVolterraIntegral_div_div_lt hα.le hβ hγ.le hδ (pos_of_mem_ball_lotkaVolterra hz).1
        (pos_of_mem_ball_lotkaVolterra hz).2 hne).ne')
  exact hne.frequently.filter_mono nhdsWithin_le_nhds

end LotkaVolterra

end TauCeti.LyapunovStabilityExample
