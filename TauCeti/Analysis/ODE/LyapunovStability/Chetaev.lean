/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Order.Compact

/-!
# Chetaev's instability theorem

Let `f` be a vector field on a proper real normed space `E` (for instance a finite-dimensional
one), continuous on a ball about `x₀`, and let `V : E → ℝ` be continuously differentiable on that
ball. Suppose that `V` takes positive values arbitrarily close to `x₀`, and that its derivative
`fderiv ℝ V x (f x)` along `f` is positive at every point `x` of the ball where `V x > 0`.
`TauCeti.not_isLyapunovStable_of_chetaev` shows that `x₀` is then not Lyapunov stable.

Neither the value `V x₀` nor the condition `f x₀ = 0` enters. The theorem is the instability
counterpart of Lyapunov's stability theorem `TauCeti.isLyapunovStable_of_lyapunov`, and it is the
route to instability from a linearization with an eigenvalue of positive real part, where `V` is
an indefinite quadratic form.

Were `x₀` stable, a forward solution `γ` from a point `x` close to `x₀` with `V x > 0` would stay in
a closed ball `B` inside the ball where `V` is defined. On the compact set of points of `B` where
`V` is at least `V x`, the derivative of `V` along `f` is continuous and positive, hence at least
some `m > 0`. A comparison argument (`image_le_of_deriv_right_lt_deriv_boundary'`) then gives
`V (γ t) ≥ V x + m t / 2` for all `t ≥ 0`, which contradicts the boundedness of `V` on `B`.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, second
  edition, Texts in Applied Mathematics 6, Springer, 1998, Theorem 20, for the special case in
  which the derivative of `V` along `f` is at least `c V` on the ball for some `c > 0`.
-/

public section

open Metric Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {V : E → ℝ}
  {x₀ : E} {r : ℝ}

/-- **Chetaev's instability theorem.** Let `f` be a vector field on a proper real normed space
(for instance a finite-dimensional one), continuous on the ball of radius `r > 0` about `x₀`, and
let `V` be continuously differentiable on that ball. If `x₀` lies in the closure of the set where
`V` is positive, and the derivative `fderiv ℝ V x (f x)` of `V` along `f` is positive at every
point `x` of the ball with `V x > 0`, then `x₀` is not Lyapunov stable.

Neither `V x₀` nor `f x₀` is constrained. Sontag, *Mathematical Control Theory*, Theorem 20, is
the special case in which the derivative of `V` along `f` is at least `c V` on the ball. -/
theorem not_isLyapunovStable_of_chetaev [ProperSpace E] (hf : ContinuousOn f (ball x₀ r))
    (hr : 0 < r) (hV : ContDiffOn ℝ 1 V (ball x₀ r)) (hcl : x₀ ∈ closure {x | 0 < V x})
    (hinc : ∀ x ∈ ball x₀ r, 0 < V x → 0 < fderiv ℝ V x (f x)) :
    ¬ IsLyapunovStable f x₀ := by
  intro hstable
  -- A forward solution `γ` from a point `x` near `x₀` with `V x > 0` stays in the closed ball `B`.
  obtain ⟨δ, hδ, hclose⟩ := isLyapunovStable_iff.mp hstable (r / 2) (half_pos hr)
  obtain ⟨x, hxV, hx⟩ := Metric.mem_closure_iff.mp hcl δ hδ
  obtain ⟨⟨γ, hγ⟩, hstay⟩ := hclose x (by rwa [dist_comm])
  obtain ⟨hγ₀, hγI⟩ := mem_forwardSolutions_iff.mp hγ
  set B := closedBall x₀ (r / 2)
  have hB : IsCompact B := isCompact_closedBall x₀ (r / 2)
  have hBr : B ⊆ ball x₀ r := closedBall_subset_ball (half_lt_self hr)
  have hγB : ∀ t ≥ 0, γ t ∈ B := fun t ht ↦ ball_subset_closedBall (hstay γ hγ t ht)
  have hxB : x ∈ B := hγ₀ ▸ hγB 0 le_rfl
  have hVc : ContinuousOn V B := hV.continuousOn.mono hBr
  have hL : ContinuousOn (fun y ↦ fderiv ℝ V y (f y)) (ball x₀ r) :=
    (hV.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply hf
  -- The derivative of `V` along `f` is at least `m > 0` where `V ≥ V x` on `B`.
  set K := B ∩ V ⁻¹' Ici (V x)
  have hK : IsCompact K :=
    hB.of_isClosed_subset (hVc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici)
      inter_subset_left
  obtain ⟨y, hyK, hymin⟩ :=
    hK.exists_isMinOn ⟨x, hxB, le_rfl⟩ (hL.mono (inter_subset_left.trans hBr))
  set m := fderiv ℝ V y (f y)
  have hm : 0 < m := hinc y (hBr hyK.1) (hxV.trans_le hyK.2)
  -- `V` is bounded above on `B`, by `V z`.
  obtain ⟨z, -, hzmax⟩ := hB.exists_isMaxOn ⟨x₀, mem_closedBall_self (half_pos hr).le⟩ hVc
  -- The derivative of `V ∘ γ` at `t ≥ 0` is the derivative of `V` along `f` at `γ t`.
  have hderiv : ∀ t ≥ 0,
      HasDerivWithinAt (V ∘ γ) (fderiv ℝ V (γ t) (f (γ t))) (Ici 0) t := fun t ht ↦
    ((hV.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds (hBr (hγB t ht)))).hasFDerivAt.comp_hasDerivWithinAt t (hγI t ht)
  -- Comparison with the line `V x + m t / 2`, which `V ∘ γ` can only meet with a larger slope.
  have hgrow : ∀ T ≥ 0, V x + T * (m / 2) ≤ V (γ T) := fun T hT ↦
    image_le_of_deriv_right_lt_deriv_boundary' (f := fun t ↦ V x + t * (m / 2))
      (f' := fun _ ↦ m / 2) (by fun_prop)
      (fun t _ ↦ ((hasDerivAt_mul_const (m / 2)).const_add (V x)).hasDerivWithinAt) (by simp [hγ₀])
      (fun t ht ↦ (hderiv t ht.1).continuousWithinAt.mono (Icc_subset_Ici_self))
      (fun t ht ↦ (hderiv t ht.1).mono (Ici_subset_Ici.2 ht.1))
      (fun t ht heq ↦ (half_lt_self hm).trans_le (hymin ⟨hγB t ht.1, by
        have := mul_nonneg ht.1 (half_pos hm).le
        simp only [Function.comp_apply] at heq
        exact mem_preimage.2 (mem_Ici.2 (by linarith))⟩))
      (right_mem_Icc.2 hT)
  -- At a late enough time `T` the line exceeds the bound `V z` of `V` on `B`.
  have hxz : V x ≤ V z := hzmax hxB
  have hT : 0 ≤ 2 * (V z - V x + 1) / m := div_nonneg (by linarith) hm.le
  have h := (hgrow _ hT).trans (hzmax (hγB _ hT))
  rw [show 2 * (V z - V x + 1) / m * (m / 2) = V z - V x + 1 by field_simp] at h
  linarith

end TauCeti
