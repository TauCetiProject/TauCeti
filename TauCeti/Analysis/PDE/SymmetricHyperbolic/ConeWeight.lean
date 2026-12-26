/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Analysis.InnerProductSpace.SmoothRadius
public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# The weight of the local energy on a propagation cone

The local energy argument for finite propagation speed uses, for a speed `c`, a radius `R`, a
centre `x₀` and a regularization `ε ≠ 0`, the weight

    φ(t, x) = ψ(ρ_ε(x) + c t),   ψ(s) = smoothTransition (R − s),

where `ρ_ε(x) = √(ε² + ‖x − x₀‖²)` is `TauCeti.smoothRadius ε x₀ x`. This file defines `φ`
(`coneWeight ε c R x₀`) and proves:

* `contDiff_coneWeight`: `φ` is smooth jointly in `(t, x)`;
* `coneWeight_nonneg`, `coneWeight_le_one`, `coneWeight_pos_iff` (`φ > 0` exactly where
  `ρ_ε(x) + c t < R`) and `coneWeight_eq_zero_of_le` (`φ = 0` where `R ≤ ‖x − x₀‖ + c t`);
* `support_coneWeight_subset`, `hasCompactSupport_coneWeight`, and
  `coneWeight_eq_zero_of_notMem_closedBall`: at each time `t` the weight is supported in the ball
  `B(x₀, R − c t)` (hence has compact support on a proper space), and for times within `δ` of `t`
  it vanishes outside the closed ball of radius `R − c t + |c| δ`;
* `hasDerivAt_coneWeight_time` and `hasFDerivAt_coneWeight_space`: `∂ₜφ = ψ'(ρ_ε + c t) c` and
  `∇φ = ψ'(ρ_ε + c t) ∇ρ_ε`, with `ψ' ≤ 0`;
* `LinearSystem.IsPropagationSpeed.coneWeight_flux_nonpos`, the **sign of the flux term**: if `c`
  is a speed of the system, then
  `∂ₜφ ⟪A⁰ξ, ξ⟫ + Σⱼ ∂ⱼφ ⟪Aʲξ, ξ⟫ = ψ' (c⟪A⁰ξ, ξ⟫ + Σⱼ ∂ⱼρ_ε ⟪Aʲξ, ξ⟫) ≤ 0`, because
  `‖∇ρ_ε‖ < 1` and the speed bounds `|Σⱼ wⱼ⟪Aʲξ, ξ⟫|` by `c⟪A⁰ξ, ξ⟫` for `‖w‖ ≤ 1`
  (`LinearSystem.IsPropagationSpeed.dotProduct_add_sum_nonneg`).

This is the flux term in the derivative of the local energy `E(t) = ∫ φ⟪A⁰u, u⟫ dx` used to
prove finite propagation speed.
-/

public section

open Matrix Set
open scoped ContDiff InnerProductSpace

namespace TauCeti.SymmetricHyperbolic

/-! ### The weight -/

section Weight

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The weight `φ(t, x) = smoothTransition (R − ρ_ε(x) − c t)` of the local energy on the cone
`ρ_ε(x) + c t < R`, where `ρ_ε(x) = √(ε² + ‖x − x₀‖²)`. -/
noncomputable def coneWeight (ε c R : ℝ) (x₀ : E) (t : ℝ) (x : E) : ℝ :=
  Real.smoothTransition (R - smoothRadius ε x₀ x - c * t)

/-- The defining formula of `coneWeight`. -/
theorem coneWeight_def (ε c R : ℝ) (x₀ : E) (t : ℝ) (x : E) :
    coneWeight ε c R x₀ t x = Real.smoothTransition (R - smoothRadius ε x₀ x - c * t) := by
  rw [coneWeight]

variable {ε c R : ℝ} {x₀ : E}

/-- The weight is nonnegative. -/
theorem coneWeight_nonneg (t : ℝ) (x : E) : 0 ≤ coneWeight ε c R x₀ t x := by
  rw [coneWeight_def]
  exact Real.smoothTransition.nonneg _

/-- The weight is at most one. -/
theorem coneWeight_le_one (t : ℝ) (x : E) : coneWeight ε c R x₀ t x ≤ 1 := by
  rw [coneWeight_def]
  exact Real.smoothTransition.le_one _

/-- The weight is positive exactly on the cone `ρ_ε(x) + c t < R`. -/
theorem coneWeight_pos_iff {t : ℝ} {x : E} :
    0 < coneWeight ε c R x₀ t x ↔ smoothRadius ε x₀ x + c * t < R := by
  rw [coneWeight_def, (Real.smoothTransition.nonneg _).lt_iff_ne', Ne,
    Real.smoothTransition.zero_iff_nonpos, not_le]
  constructor <;> intro h <;> linarith

/-- Outside the cone `‖x − x₀‖ + c t < R` the weight vanishes; in particular, for `c t ≥ 0` it
vanishes outside the ball `B(x₀, R)`. -/
theorem coneWeight_eq_zero_of_le {t : ℝ} {x : E} (h : R ≤ ‖x - x₀‖ + c * t) :
    coneWeight ε c R x₀ t x = 0 := by
  rw [coneWeight_def, Real.smoothTransition.zero_iff_nonpos]
  linarith [norm_sub_le_smoothRadius ε x₀ x]

/-- At time `t` the weight is supported in the ball `B(x₀, R − c t)`. -/
theorem support_coneWeight_subset (t : ℝ) :
    Function.support (coneWeight ε c R x₀ t) ⊆ Metric.ball x₀ (R - c * t) := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra h
  exact hx (coneWeight_eq_zero_of_le (by linarith))

/-- On a proper space the weight has compact support in `x` at each time `t`. -/
theorem hasCompactSupport_coneWeight [ProperSpace E] (t : ℝ) :
    HasCompactSupport (coneWeight ε c R x₀ t) :=
  HasCompactSupport.intro (isCompact_closedBall x₀ (R - c * t)) fun _ hx ↦
    Function.notMem_support.1 fun h ↦ hx (Metric.ball_subset_closedBall
      (support_coneWeight_subset t h))

/-- For times `s` within `δ` of `t`, the weight vanishes outside the closed ball of radius
`R - c * t + |c| * δ`. -/
theorem coneWeight_eq_zero_of_notMem_closedBall {s t δ : ℝ} (hs : s ∈ Metric.ball t δ) {x : E}
    (hx : x ∉ Metric.closedBall x₀ (R - c * t + |c| * δ)) : coneWeight ε c R x₀ s x = 0 := by
  rw [Metric.mem_ball, Real.dist_eq] at hs
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
  have hcs : -(|c| * δ) ≤ c * (s - t) := by
    have h1 : |c * (s - t)| ≤ |c| * δ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hs.le (abs_nonneg c)
    linarith [neg_abs_le (c * (s - t))]
  exact coneWeight_eq_zero_of_le (by linarith)

/-- **The time derivative of the weight**, `∂ₜφ = −c θ'(R − ρ_ε − c t)` with
`θ = smoothTransition`, that is `ψ'(ρ_ε + c t) c` for `ψ(s) = θ(R − s)`. -/
theorem hasDerivAt_coneWeight_time (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ coneWeight ε c R x₀ s x)
      (-(deriv Real.smoothTransition (R - smoothRadius ε x₀ x - c * t)) * c) t := by
  have hin : HasDerivAt (fun s ↦ R - smoothRadius ε x₀ x - c * s) (-c) t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_sub (R - smoothRadius ε x₀ x)
  simpa only [coneWeight_def, mul_neg, neg_mul] using hin.smoothTransition

end Weight

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ε c R : ℝ} {x₀ : E}

/-- The weight is smooth jointly in `(t, x)`. -/
theorem contDiff_coneWeight (hε : ε ≠ 0) {k : ℕ∞} :
    ContDiff ℝ k fun p : ℝ × E ↦ coneWeight ε c R x₀ p.1 p.2 := by
  simp only [coneWeight_def]
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub
    ((contDiff_smoothRadius hε x₀).comp contDiff_snd)).sub (contDiff_const.mul contDiff_fst))

/-- **The spatial derivative of the weight**, `∇φ = −θ'(R − ρ_ε − c t) ∇ρ_ε`, that is
`ψ'(ρ_ε + c t) ∇ρ_ε`, with `∇ρ_ε = ρ_ε⁻¹ (x − x₀)`. -/
theorem hasFDerivAt_coneWeight_space (hε : ε ≠ 0) (t : ℝ) (x : E) :
    HasFDerivAt (coneWeight ε c R x₀ t)
      ((-(deriv Real.smoothTransition (R - smoothRadius ε x₀ x - c * t))) •
        ((smoothRadius ε x₀ x)⁻¹ • innerSL ℝ (x - x₀))) x := by
  have hin : HasFDerivAt (fun y ↦ R - smoothRadius ε x₀ y - c * t)
      (-((smoothRadius ε x₀ x)⁻¹ • innerSL ℝ (x - x₀))) x := by
    simpa using ((hasFDerivAt_smoothRadius hε x₀ x).const_sub R).sub_const (c * t)
  have := hin.smoothTransition
  rw [smul_neg, ← neg_smul] at this
  exact this

end InnerProductSpace

/-! ### The sign of the flux term -/

variable {n N : ℕ}

/-- **The sign of the flux term.** If `c` is a speed of the system and `ε ≠ 0`, the derivatives of
the weight `φ = coneWeight ε c R x₀` satisfy
`∂ₜφ ⟪A⁰ξ, ξ⟫ + Σⱼ ∂ⱼφ ⟪Aʲξ, ξ⟫ ≤ 0` at every point and for every `ξ`. -/
theorem LinearSystem.IsPropagationSpeed.coneWeight_flux_nonpos {S : LinearSystem n N} {c : ℝ}
    (hc : S.IsPropagationSpeed c) {ε : ℝ} (hε : ε ≠ 0) (R : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) (ξ : Fin N → ℝ) :
    deriv (fun s ↦ coneWeight ε c R x₀ s x) t * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)) +
      ∑ j, fderiv ℝ (coneWeight ε c R x₀ t) x (EuclideanSpace.single j 1) *
        (ξ ⬝ᵥ (S.A j t x *ᵥ ξ)) ≤ 0 := by
  set d := deriv Real.smoothTransition (R - smoothRadius ε x₀ x - c * t)
  set w : EuclideanSpace ℝ (Fin n) := (smoothRadius ε x₀ x)⁻¹ • (x - x₀)
  have hd : 0 ≤ d := Real.smoothTransition.deriv_nonneg _
  have hw : ‖w‖ ≤ 1 := (norm_inv_smoothRadius_smul_sub_lt_one hε x₀ x).le
  have hj (j : Fin n) : fderiv ℝ (coneWeight ε c R x₀ t) x (EuclideanSpace.single j 1) =
      -d * w j := by
    rw [(hasFDerivAt_coneWeight_space hε t x).fderiv]
    simp [w, d, EuclideanSpace.inner_single_right, mul_comm]
  rw [(hasDerivAt_coneWeight_time t x).deriv]
  simp only [hj]
  have key := hc.dotProduct_add_sum_nonneg t x hw ξ
  have : -d * c * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)) + ∑ j, -d * w j * (ξ ⬝ᵥ (S.A j t x *ᵥ ξ)) =
      -d * (c * (ξ ⬝ᵥ (S.A0 t x *ᵥ ξ)) + ∑ j, w j * (ξ ⬝ᵥ (S.A j t x *ᵥ ξ))) := by
    rw [mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  rw [this]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hd) key

end TauCeti.SymmetricHyperbolic
