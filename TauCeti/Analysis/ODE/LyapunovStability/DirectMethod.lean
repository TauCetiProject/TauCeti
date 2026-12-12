/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.ODE.APrioriBound

/-!
# Lyapunov's direct method: stability

Let `f` be a continuously differentiable vector field on a finite-dimensional real normed space
`E`, and `V : E → ℝ` a function, differentiable on a ball about `x₀`, that vanishes at `x₀`, is
positive at the other points of the ball, and does not increase along `f` there: its derivative
`fderiv ℝ V x (f x)` along `f` is nonpositive on the ball. Such a `V` is a *Lyapunov function*,
and `TauCeti.isLyapunovStable_of_lyapunov` shows that it makes `x₀` Lyapunov stable, with no
knowledge of the solutions of `x′ = f x` beyond the sign of that derivative.

Given `ε > 0`, pick a radius `ρ < ε` inside the ball. The function `V` has a positive minimum `m`
on the compact sphere of radius `ρ` about `x₀`, and is below `m` on a small ball about `x₀`. A
solution starting there cannot reach the sphere: up to the first time it does, it stays in the
closed ball of radius `ρ`, along which `V` does not increase, so `V` would still be below `m` at
that time. Hence every solution on a bounded interval `[0, T)` stays in the closed ball of radius
`ρ`, and the a priori bound `ContDiff.exists_isIntegralCurveOn_Ici_of_isCompact` provides the
forward solution that Lyapunov stability requires.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Theorem 6.13 with Lemmas 6.11 and 6.12,
  and (6.40).
-/

public section

open Metric Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {V : E → ℝ}
  {x₀ : E} {r ρ m : ℝ}

/-- A solution of `x′ = f x` on `[0, t]` starting in the ball of radius `ρ < r` about `x₀`, at a
point where `V` is below its lower bound `m` on the sphere of radius `ρ`, is still in that ball at
time `t`, provided `V` is differentiable with nonpositive derivative along `f` on the ball of
radius `r`. -/
private theorem mem_ball_of_isIntegralCurveOn_Icc (hρr : ρ < r)
    (hV : DifferentiableOn ℝ V (ball x₀ r)) (hdec : ∀ x ∈ ball x₀ r, fderiv ℝ V x (f x) ≤ 0)
    (hm : ∀ y ∈ sphere x₀ ρ, m ≤ V y) {γ : ℝ → E} (h₀ : γ 0 ∈ ball x₀ ρ) (hV₀ : V (γ 0) < m)
    {t : ℝ} (ht : 0 ≤ t) (hγ : IsIntegralCurveOn γ (fun _ ↦ f) (Icc 0 t)) :
    γ t ∈ ball x₀ ρ := by
  by_contra hout
  -- `τ` is the first time in `[0, t]` at which `γ` lies outside the open ball of radius `ρ`.
  have hcont : ContinuousOn γ (Icc 0 t) := hγ.continuousOn
  set S := Icc 0 t ∩ γ ⁻¹' (ball x₀ ρ)ᶜ
  have hSb : BddBelow S := ⟨0, fun u hu ↦ hu.1.1⟩
  have hτ : sInf S ∈ S :=
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_ball.isClosed_compl).csInf_mem
      ⟨t, ⟨ht, le_rfl⟩, hout⟩ hSb
  set τ := sInf S
  have hτt : Icc 0 τ ⊆ Icc 0 t := Icc_subset_Icc_right hτ.1.2
  have hbefore : ∀ u ∈ Ico 0 τ, γ u ∈ ball x₀ ρ := fun u hu ↦ by
    by_contra h
    exact (csInf_le hSb ⟨⟨hu.1, hu.2.le.trans hτ.1.2⟩, h⟩).not_gt hu.2
  have hτ₀ : 0 < τ := hτ.1.1.lt_of_ne fun h ↦ hτ.2 (h ▸ h₀)
  -- By continuity, `γ τ` lies on the sphere of radius `ρ`.
  have hτρ : γ τ ∈ closedBall x₀ ρ := by
    have hcl : τ ∈ closure (Ico 0 τ) := by
      rw [closure_Ico hτ₀.ne]
      exact right_mem_Icc.2 hτ₀.le
    simpa only [isClosed_closedBall.closure_eq] using
      ((hcont τ hτ.1).mono (Ico_subset_Icc_self.trans hτt)).mem_closure hcl
        fun u hu ↦ ball_subset_closedBall (hbefore u hu)
  have hsph : γ τ ∈ sphere x₀ ρ := by
    rw [← closedBall_sdiff_ball]
    exact ⟨hτρ, hτ.2⟩
  -- On `[0, τ]` the curve stays in the ball of radius `r`, where `V` does not increase along it.
  have hmaps : MapsTo γ (Icc 0 τ) (ball x₀ r) := fun u hu ↦ by
    rcases hu.2.lt_or_eq with hlt | rfl
    · exact ball_subset_ball hρr.le (hbefore u ⟨hu.1, hlt⟩)
    · exact closedBall_subset_ball hρr hτρ
  have hd : ∀ u ∈ Icc 0 τ,
      HasDerivWithinAt (V ∘ γ) (fderiv ℝ V (γ u) (f (γ u))) (Icc 0 τ) u := fun u hu ↦
    (hV.differentiableAt (isOpen_ball.mem_nhds (hmaps hu))).hasFDerivAt.comp_hasDerivWithinAt u
      ((hγ u (hτt hu)).mono hτt)
  have hanti : AntitoneOn (V ∘ γ) (Icc 0 τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ)
      (fun u hu ↦ (hd u hu).continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu)).mono interior_subset)
      fun u hu ↦ hdec _ (hmaps (interior_subset hu))
  have hle : V (γ τ) ≤ V (γ 0) :=
    hanti (left_mem_Icc.2 hτ₀.le) (right_mem_Icc.2 hτ₀.le) hτ₀.le
  linarith [hm _ hsph]

/-- **Lyapunov's stability theorem.** Let `f` be a continuously differentiable vector field on a
finite-dimensional real normed space, and let `V` be differentiable on the ball of radius `r > 0`
about `x₀`, vanish at `x₀`, be positive at the other points of the ball, and have nonpositive
derivative `fderiv ℝ V x (f x)` along `f` at every point `x` of the ball. Then `x₀` is Lyapunov
stable. In particular `f x₀ = 0` (`TauCeti.IsLyapunovStable.eq_zero`).

See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.13 and (6.40). -/
theorem isLyapunovStable_of_lyapunov [FiniteDimensional ℝ E] (hf : ContDiff ℝ 1 f) (hr : 0 < r)
    (hV : DifferentiableOn ℝ V (ball x₀ r)) (hV₀ : V x₀ = 0)
    (hpos : ∀ x ∈ ball x₀ r, x ≠ x₀ → 0 < V x) (hdec : ∀ x ∈ ball x₀ r, fderiv ℝ V x (f x) ≤ 0) :
    IsLyapunovStable f x₀ := by
  refine isLyapunovStable_iff.mpr fun ε hε ↦ ?_
  set ρ := min (ε / 2) (r / 2)
  have hρ : 0 < ρ := lt_min (half_pos hε) (half_pos hr)
  have hρr : ρ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hsph : sphere x₀ ρ ⊆ ball x₀ r := sphere_subset_closedBall.trans (closedBall_subset_ball hρr)
  -- `V` has a positive lower bound `m` on the sphere of radius `ρ`.
  obtain ⟨m, hm₀, hm⟩ : ∃ m > 0, ∀ y ∈ sphere x₀ ρ, m ≤ V y := by
    rcases (sphere x₀ ρ).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨y, hy, hmin⟩ :=
        (isCompact_sphere x₀ ρ).exists_isMinOn hne (hV.continuousOn.mono hsph)
      exact ⟨V y, hpos y (hsph hy) (ne_of_mem_sphere hy hρ.ne'), fun z hz ↦ hmin hz⟩
  -- Near `x₀`, `V` is below `m`.
  obtain ⟨δ, hδ, hVδ⟩ := Metric.continuousAt_iff.mp
    (hV.differentiableAt (ball_mem_nhds x₀ hr)).continuousAt m hm₀
  refine ⟨min δ ρ, lt_min hδ hρ, fun x hx ↦ ?_⟩
  have hxρ : x ∈ ball x₀ ρ := hx.trans_le (min_le_right _ _)
  have hVx : V x < m := by
    have h := hVδ (hx.trans_le (min_le_left _ _))
    rw [hV₀, Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  -- Every solution from `x`, on any interval of times `I` containing `[0, t]`, is in the ball of
  -- radius `ρ` at time `t`.
  have htrap : ∀ {I : Set ℝ} {γ : ℝ → E}, γ 0 = x → IsIntegralCurveOn γ (fun _ ↦ f) I →
      ∀ t, 0 ≤ t → Icc 0 t ⊆ I → γ t ∈ ball x₀ ρ := fun h₀ hγ t ht hI ↦
    mem_ball_of_isIntegralCurveOn_Icc hρr hV hdec hm (h₀ ▸ hxρ) (h₀ ▸ hVx) ht (hγ.mono hI)
  refine ⟨?_, fun γ hγ t ht ↦ ?_⟩
  · obtain ⟨γ, h₀, hγ⟩ := hf.exists_isIntegralCurveOn_Ici_of_isCompact
      (isCompact_closedBall x₀ ρ) fun T _ γ hγ h₀ t ht ↦
        ball_subset_closedBall (htrap h₀ hγ t ht.1 (Icc_subset_Ico_right ht.2))
    exact ⟨γ, mem_forwardSolutions_iff.mpr ⟨h₀, hγ⟩⟩
  · obtain ⟨h₀, hγ⟩ := mem_forwardSolutions_iff.mp hγ
    exact (htrap h₀ hγ t ht Icc_subset_Ici_self).trans hρε

end TauCeti
