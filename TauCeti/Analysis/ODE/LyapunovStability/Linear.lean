/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Stability of scalar linear fields

For `a : ℝ`, the forward solutions of `x′ = a • x` on a real normed space `E` from `x` are the
curves that agree with `t ↦ exp (a * t) • x` at every nonnegative time: this curve is one
(`TauCeti.exp_smul_mem_forwardSolutions`), and every forward solution equals it on `[0, ∞)`
(`TauCeti.eq_exp_smul_of_mem_forwardSolutions`). Consequently the origin is exponentially stable
for `x′ = a • x` when `a < 0` (`TauCeti.isExponentiallyStable_const_smul`), and on a nontrivial
space it is asymptotically stable, or exponentially stable, exactly when `a < 0`
(`TauCeti.isAsymptoticallyStable_const_smul_iff`, `TauCeti.isExponentiallyStable_const_smul_iff`).

At each `t ≥ 0` the norm of a forward solution from `x` is `exp (a * t) * ‖x‖`
(`TauCeti.norm_eq_exp_mul_of_mem_forwardSolutions`). For `a ≤ 0` it never exceeds `‖x‖`,
so the origin is Lyapunov stable (`TauCeti.isLyapunovStable_const_smul`). At `a = 0` the
solution is constant on `[0, ∞)`. For `a > 0` the norm tends to infinity
whenever `x ≠ 0` (`TauCeti.tendsto_norm_atTop_of_mem_forwardSolutions_const_smul`).
Thus on a nontrivial space the origin is Lyapunov stable exactly when `a ≤ 0`
(`TauCeti.isLyapunovStable_const_smul_iff`).

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, §6.5.
-/

public section

open Filter Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : ℝ} {x : E} {γ : ℝ → E}

/-- The curve `t ↦ exp (a * t) • x` is a forward solution of `x′ = a • x` from `x`. -/
theorem exp_smul_mem_forwardSolutions (a : ℝ) (x : E) :
    (fun t ↦ Real.exp (a * t) • x) ∈ forwardSolutions (fun y ↦ a • y) x := by
  refine mem_forwardSolutions_of_isIntegralCurve (fun t ↦ ?_) (by simp)
  refine (((hasDerivAt_id' t).const_mul a).exp.smul_const x).congr_deriv ?_
  rw [mul_one, mul_comm]
  exact (smul_smul _ _ _).symm

/-- Every forward solution of `x′ = a • x` from `x` equals `exp (a * t) • x` at each
nonnegative time `t`. -/
theorem eq_exp_smul_of_mem_forwardSolutions (hγ : γ ∈ forwardSolutions (fun y ↦ a • y) x)
    {t : ℝ} (ht : 0 ≤ t) : γ t = Real.exp (a * t) • x := by
  obtain ⟨h₀, hcurve⟩ := mem_forwardSolutions_iff.mp hγ
  have hsub : uIcc 0 t ⊆ Ici 0 := fun s hs ↦ (uIcc_of_le ht ▸ hs).1
  simpa only [sub_zero, h₀] using
    eq_exp_smul_of_hasDerivWithinAt_smul (s := 0) fun s hs ↦ (hcurve s (hsub hs)).mono hsub

/-- The norm of a forward solution of `x′ = a • x` scales by `exp (a * t)` at time `t ≥ 0`. -/
theorem norm_eq_exp_mul_of_mem_forwardSolutions (hγ : γ ∈ forwardSolutions (fun y ↦ a • y) x)
    {t : ℝ} (ht : 0 ≤ t) : ‖γ t‖ = Real.exp (a * t) * ‖x‖ := by
  rw [eq_exp_smul_of_mem_forwardSolutions hγ ht, norm_smul_of_nonneg (Real.exp_pos _).le]

/-- For `a > 0`, every forward solution of `x′ = a • x` from a nonzero point eventually
leaves every bounded set. -/
theorem tendsto_norm_atTop_of_mem_forwardSolutions_const_smul
    (hγ : γ ∈ forwardSolutions (fun y ↦ a • y) x) (ha : 0 < a) (hx : x ≠ 0) :
    Tendsto (fun t ↦ ‖γ t‖) atTop atTop := by
  refine ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).atTop_mul_const
    (norm_pos_iff.mpr hx)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Function.comp_apply, id_eq, norm_eq_exp_mul_of_mem_forwardSolutions hγ ht]

/-- For `a ≤ 0` the origin is Lyapunov stable for `x′ = a • x`. -/
theorem isLyapunovStable_const_smul (ha : a ≤ 0) :
    IsLyapunovStable (fun y : E ↦ a • y) 0 := by
  refine isLyapunovStable_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun y hy ↦ ⟨⟨_, exp_smul_mem_forwardSolutions a y⟩, fun γ hγ t ht ↦ ?_⟩⟩
  rw [dist_zero_right] at hy ⊢
  rw [norm_eq_exp_mul_of_mem_forwardSolutions hγ ht]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg y)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha ht))) hy

/-- On a nontrivial real normed space, the origin is Lyapunov stable for `x′ = a • x`
exactly when `a ≤ 0`. -/
theorem isLyapunovStable_const_smul_iff [Nontrivial E] :
    IsLyapunovStable (fun y : E ↦ a • y) 0 ↔ a ≤ 0 := by
  refine ⟨?_, isLyapunovStable_const_smul⟩
  contrapose!
  intro ha
  refine not_isLyapunovStable_iff.mpr ⟨1, one_pos, fun δ hδ ↦ ?_⟩
  obtain ⟨y, hy, hdist⟩ := (dense_compl_singleton (0 : E)).exists_dist_lt 0 hδ
  have hγ := exp_smul_mem_forwardSolutions a y
  have hlim := tendsto_norm_atTop_of_mem_forwardSolutions_const_smul hγ ha
    (mem_compl_singleton_iff.mp hy)
  refine ⟨y, (dist_comm y 0).trans_lt hdist, .inr ⟨_, hγ, ?_⟩⟩
  simp only [dist_zero_right]
  exact ((eventually_gt_atTop 0).and (hlim.eventually_ge_atTop 1)).exists

/-- For `a < 0` the origin is exponentially stable for `x′ = a • x`. -/
theorem isExponentiallyStable_const_smul (ha : a < 0) :
    IsExponentiallyStable (fun y : E ↦ a • y) 0 :=
  isExponentiallyStable_iff.mpr ⟨1, one_pos, 1, -a, neg_pos.mpr ha,
    fun y _ ↦ ⟨⟨_, exp_smul_mem_forwardSolutions a y⟩, fun γ hγ t ht ↦ by
      rw [eq_exp_smul_of_mem_forwardSolutions hγ ht]
      simp [norm_smul]⟩⟩

/-- On a nontrivial real normed space, the origin is asymptotically stable for `x′ = a • x`
exactly when `a < 0`. -/
theorem isAsymptoticallyStable_const_smul_iff [Nontrivial E] :
    IsAsymptoticallyStable (fun y : E ↦ a • y) 0 ↔ a < 0 := by
  refine ⟨fun h ↦ ?_, fun ha ↦ (isExponentiallyStable_const_smul ha).isAsymptoticallyStable⟩
  by_contra! ha
  obtain ⟨δ, hδ, hconv⟩ := h.exists_tendsto
  obtain ⟨y, hy⟩ := exists_norm_eq E (half_pos hδ).le
  have hlim := ((hconv y (by simpa [hy] using half_lt_self hδ)).2 _
    (exp_smul_mem_forwardSolutions a y)).norm
  have hle : ‖y‖ ≤ ‖(0 : E)‖ := ge_of_tendsto hlim <| (eventually_ge_atTop 0).mono fun t ht ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact le_mul_of_one_le_left (norm_nonneg y) (Real.one_le_exp (mul_nonneg ha ht))
  rw [norm_zero, hy] at hle
  linarith

/-- On a nontrivial real normed space, the origin is exponentially stable for `x′ = a • x`
exactly when `a < 0`. -/
theorem isExponentiallyStable_const_smul_iff [Nontrivial E] :
    IsExponentiallyStable (fun y : E ↦ a • y) 0 ↔ a < 0 :=
  ⟨fun h ↦ isAsymptoticallyStable_const_smul_iff.mp h.isAsymptoticallyStable,
    isExponentiallyStable_const_smul⟩

end TauCeti
