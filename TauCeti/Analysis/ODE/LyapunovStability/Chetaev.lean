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
counterpart of Lyapunov's stability theorem `TauCeti.isLyapunovStable_of_lyapunov`.

`TauCeti.not_isLyapunovStable_of_forall_exists_le_fderiv` asks for less: `V` is differentiable
on the ball, and for every `ε > 0` its derivative along `f` is bounded below by a
positive number on the points of the ball with `V x ≥ ε`. Then `f` need not be continuous. This
form gives instability from a linearization with an eigenvalue of positive real part
(`TauCeti.not_isLyapunovStable_of_re_pos`), where `V` is a quadratic form, possibly indefinite,
that is positive at some vector. Chetaev's theorem also follows, since on a compact set where
`V ≥ ε` the derivative of `V` along `f` is continuous and positive.

Were `x₀` stable, a forward solution `γ` from a point `x` close to `x₀` with `V x > 0` would stay in
the ball. The derivative of `V` along `f` is at least some `m > 0` where `V` is at least `V x`. A
comparison argument (`image_le_of_deriv_right_lt_deriv_boundary'`) then gives
`V (γ t) ≥ V x + m t / 2` for all `t ≥ 0`, which contradicts the boundedness of `V`
near `x₀`.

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

/-- **Chetaev's instability theorem for a field without continuity.** Let `V` be differentiable on
the ball of radius `r > 0` about `x₀`, and let `x₀` lie in the closure of the set where `V` is
positive. Suppose that for every `ε > 0` the derivative `fderiv ℝ V x (f x)` of `V`
along `f` is at least some `m > 0` at all points `x` of the ball with `V x ≥ ε`. Then `x₀` is not
Lyapunov stable.

The field `f` need not be continuous, and the space need not be proper. The hypothesis on the
derivative holds with `m = c ε` if the derivative is at least `c V` for some `c > 0`, as in Sontag,
*Mathematical Control Theory*, Theorem 20. -/
theorem not_isLyapunovStable_of_forall_exists_le_fderiv (hr : 0 < r)
    (hV : DifferentiableOn ℝ V (ball x₀ r)) (hcl : x₀ ∈ closure {x | 0 < V x})
    (hinc : ∀ ε > 0, ∃ m > 0, ∀ x ∈ ball x₀ r, ε ≤ V x → m ≤ fderiv ℝ V x (f x)) :
    ¬ IsLyapunovStable f x₀ := by
  intro hstable
  -- `V` is bounded above on a ball of radius `ρ`.
  obtain ⟨ρ, hρ, hVM⟩ : ∃ ρ > 0, ∀ x ∈ ball x₀ ρ, x ∈ ball x₀ r ∧ V x < V x₀ + 1 := by
    have hc := (hV.differentiableAt (ball_mem_nhds x₀ hr)).continuousAt
    exact Metric.eventually_nhds_iff_ball.1
      (Filter.Eventually.and (ball_mem_nhds x₀ hr) (hc.eventually (gt_mem_nhds (lt_add_one _))))
  set M := V x₀ + 1
  -- A forward solution `γ` from a point `x` near `x₀` with `V x > 0` stays in that ball.
  obtain ⟨δ, hδ, hclose⟩ := isLyapunovStable_iff.mp hstable ρ hρ
  obtain ⟨x, hxV, hx⟩ := Metric.mem_closure_iff.mp hcl δ hδ
  obtain ⟨⟨γ, hγ⟩, hstay⟩ := hclose x (by rwa [dist_comm])
  obtain ⟨hγ₀, hγI⟩ := mem_forwardSolutions_iff.mp hγ
  have hγB (t : ℝ) (ht : 0 ≤ t) : γ t ∈ ball x₀ r := (hVM _ (hstay γ hγ t ht)).1
  have hγM (t : ℝ) (ht : 0 ≤ t) : V (γ t) ≤ M := (hVM _ (hstay γ hγ t ht)).2.le
  obtain ⟨m, hm, hmV⟩ := hinc (V x) hxV
  -- The derivative of `V ∘ γ` at `t ≥ 0` is the derivative of `V` along `f` at `γ t`.
  have hderiv : ∀ t ≥ 0,
      HasDerivWithinAt (V ∘ γ) (fderiv ℝ V (γ t) (f (γ t))) (Ici 0) t := fun t ht ↦
    (hV.differentiableAt (isOpen_ball.mem_nhds (hγB t ht))).hasFDerivAt.comp_hasDerivWithinAt t
      (hγI t ht)
  -- Comparison with the line `V x + m t / 2`, which `V ∘ γ` can only meet with a larger slope.
  have hgrow : ∀ T ≥ 0, V x + T * (m / 2) ≤ V (γ T) := fun T hT ↦
    image_le_of_deriv_right_lt_deriv_boundary' (f := fun t ↦ V x + t * (m / 2))
      (f' := fun _ ↦ m / 2) (by fun_prop)
      (fun t _ ↦ ((hasDerivAt_mul_const (m / 2)).const_add (V x)).hasDerivWithinAt) (by simp [hγ₀])
      (fun t ht ↦ (hderiv t ht.1).continuousWithinAt.mono (Icc_subset_Ici_self))
      (fun t ht ↦ (hderiv t ht.1).mono (Ici_subset_Ici.2 ht.1))
      (fun t ht heq ↦ (half_lt_self hm).trans_le (hmV _ (hγB t ht.1) (by
        have := mul_nonneg ht.1 (half_pos hm).le
        simp only [Function.comp_apply] at heq
        linarith)))
      (right_mem_Icc.2 hT)
  -- At a late enough time `T` the line exceeds the bound `M` of `V`.
  have hxM : V x ≤ M := hγ₀ ▸ hγM 0 le_rfl
  have hT : 0 ≤ 2 * (M - V x + 1) / m := div_nonneg (by linarith) hm.le
  have h := (hgrow _ hT).trans (hγM _ hT)
  rw [show 2 * (M - V x + 1) / m * (m / 2) = M - V x + 1 by field_simp] at h
  linarith

/-- **Chetaev's instability theorem.** Let `f` be a vector field on a proper real normed space
(for instance a finite-dimensional one), continuous on the ball of radius `r > 0` about `x₀`, and
let `V` be continuously differentiable on that ball. If `x₀` lies in the closure of the set where
`V` is positive, and the derivative `fderiv ℝ V x (f x)` of `V` along `f` is positive at every
point `x` of the ball with `V x > 0`, then `x₀` is not Lyapunov stable.

Neither `V x₀` nor `f x₀` is constrained. -/
theorem not_isLyapunovStable_of_chetaev [ProperSpace E] (hf : ContinuousOn f (ball x₀ r))
    (hr : 0 < r) (hV : ContDiffOn ℝ 1 V (ball x₀ r)) (hcl : x₀ ∈ closure {x | 0 < V x})
    (hinc : ∀ x ∈ ball x₀ r, 0 < V x → 0 < fderiv ℝ V x (f x)) :
    ¬ IsLyapunovStable f x₀ := by
  set B := closedBall x₀ (r / 2)
  have hB : IsCompact B := isCompact_closedBall x₀ (r / 2)
  have hBr : B ⊆ ball x₀ r := closedBall_subset_ball (half_lt_self hr)
  have hVc : ContinuousOn V B := hV.continuousOn.mono hBr
  have hL : ContinuousOn (fun y ↦ fderiv ℝ V y (f y)) (ball x₀ r) :=
    (hV.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply hf
  refine not_isLyapunovStable_of_forall_exists_le_fderiv (half_pos hr)
    ((hV.differentiableOn one_ne_zero).mono (ball_subset_ball (half_le_self hr.le)))
    hcl fun ε hε ↦ ?_
  -- The derivative of `V` along `f` has a positive minimum on the points of `B` with `V ≥ ε`.
  set K := B ∩ V ⁻¹' Ici ε
  have hK : IsCompact K :=
    hB.of_isClosed_subset (hVc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Ici)
      inter_subset_left
  rcases K.eq_empty_or_nonempty with hK₀ | hK₀
  · exact ⟨1, one_pos, fun x hx hxV ↦ (hK₀.subset ⟨ball_subset_closedBall hx, hxV⟩).elim⟩
  obtain ⟨y, hyK, hymin⟩ := hK.exists_isMinOn hK₀ (hL.mono (inter_subset_left.trans hBr))
  exact ⟨_, hinc y (hBr hyK.1) (hε.trans_le hyK.2), fun x hx hxV ↦
    hymin ⟨ball_subset_closedBall hx, hxV⟩⟩

end TauCeti
