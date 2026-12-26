/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OptimalControl.HamiltonJacobiBellman
public import TauCeti.Analysis.PDE.HamiltonJacobi.Comparison.StateDependent

/-!
# Uniqueness of the value function

Under the standing assumptions `TauCeti.ControlProblem.Assumptions`, the value function
`(t, x) ↦ v(t, x)` of a control problem is the only function that is bounded and continuous on
`[0, T] × ℝⁿ`, is a viscosity solution of the Hamilton–Jacobi–Bellman equation
`-∂ₜw + H(x, Dₓw) = 0` on `(0, T) × ℝⁿ` and equals the final cost `g` at time `T`.

The value function is such a solution: it is bounded and Lipschitz on `[0, T] × ℝⁿ`
(`TauCeti.ControlProblem.valueFunction_bounded_lipschitz`), hence continuous there
(`TauCeti.ControlProblem.continuousOn_valueFunction`), it is a viscosity solution
(`TauCeti.ControlProblem.isHamiltonJacobiViscositySolution_valueFunction`) and `v(T, ·) = g`. The
Hamiltonian satisfies `|H(x, p) - H(x, q)| ≤ M_f ‖p - q‖` and
`|H(x, p) - H(y, p)| ≤ max(K_f, K_L) ‖x - y‖ (1 + ‖p‖)`, so the comparison principle
`TauCeti.IsHamiltonJacobiViscositySolution.eqOn_of_isHamiltonJacobiViscositySolution` applies.

## Main results

* `TauCeti.ControlProblem.eqOn_valueFunction_of_isHamiltonJacobiViscositySolution`: uniqueness of
  the value function among bounded continuous viscosity solutions with final value `g`.

## References

* D. Liberzon, *Calculus of Variations and Optimal Control Theory: A Concise Introduction*,
  Princeton University Press, 2012, §5.3.3, p. 141.
* J. Calder, *Lecture notes on viscosity solutions*, University of Minnesota, Corollary 6.7.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti.ControlProblem

variable {n m : ℕ} {P : ControlProblem n m}

/-- **Uniqueness of the value function.** Under the standing assumptions, a function `w` that is
bounded and continuous on `[0, T] × ℝⁿ`, is a viscosity solution of the Hamilton–Jacobi–Bellman
equation `-∂ₜw + H(x, Dₓw) = 0` on `(0, T) × ℝⁿ` and satisfies `w(T, x) = g(x)` for every `x` is
the value function on `[0, T] × ℝⁿ`. -/
theorem eqOn_valueFunction_of_isHamiltonJacobiViscositySolution (hP : P.Assumptions)
    {w : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsHamiltonJacobiViscositySolution P.hamiltonian (Ioo 0 P.T ×ˢ univ) w)
    (hwc : ContinuousOn w (Icc 0 P.T ×ˢ univ))
    (hwb : Bornology.IsBounded (w '' (Icc 0 P.T ×ˢ univ))) (hwT : ∀ x, w (P.T, x) = P.g x) :
    EqOn w (fun z ↦ P.valueFunction z.1 z.2) (Icc 0 P.T ×ˢ univ) := by
  obtain ⟨⟨C, hC⟩, -⟩ := P.valueFunction_bounded_lipschitz hP
  obtain ⟨Mf, hMf⟩ := hP.bounded_f
  obtain ⟨Kf, hKf⟩ := hP.lipschitz_f
  obtain ⟨KL, hKL⟩ := hP.lipschitz_L
  have hlin (c : ℝ) : Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] 0) (𝓝 0) :=
    (by simpa using (continuous_const_mul c).tendsto 0 : Tendsto (fun r : ℝ ↦ c * r) (𝓝 0) (𝓝 0))
      |>.mono_left nhdsWithin_le_nhds
  refine hw.eqOn_of_isHamiltonJacobiViscositySolution (hlin _) (hlin Mf)
    (fun x y p ↦ by
      simpa only [mul_assoc] using abs_hamiltonian_sub_hamiltonian_le_max_mul hKf hKL p x y)
    (fun x p q ↦ abs_hamiltonian_sub_hamiltonian_le_mul_norm_sub hP.nonempty_U
      (fun u hu ↦ hMf x u hu) p q)
    (P.isHamiltonJacobiViscositySolution_valueFunction hP) hwc (continuousOn_valueFunction hP) hwb
    (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩)
    fun x ↦ (hwT x).trans (hP.valueFunction_terminal x).symm
  rintro _ ⟨z, hz, rfl⟩
  exact hC z.1 hz.1 z.2

end TauCeti.ControlProblem
