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
for `x′ = a • x` when `a < 0` (`TauCeti.isExponentiallyStable_const_smul`), and Lyapunov stable
when `a ≤ 0` (`TauCeti.isLyapunovStable_const_smul`). On a nontrivial space it is Lyapunov stable
exactly when `a ≤ 0` (`TauCeti.isLyapunovStable_const_smul_iff`), and asymptotically stable, or
exponentially stable, exactly when `a < 0` (`TauCeti.isAsymptoticallyStable_const_smul_iff`,
`TauCeti.isExponentiallyStable_const_smul_iff`).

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

/-- For `a < 0` the origin is exponentially stable for `x′ = a • x`. -/
theorem isExponentiallyStable_const_smul (ha : a < 0) :
    IsExponentiallyStable (fun y : E ↦ a • y) 0 :=
  isExponentiallyStable_iff.mpr ⟨1, one_pos, 1, -a, neg_pos.mpr ha,
    fun y _ ↦ ⟨⟨_, exp_smul_mem_forwardSolutions a y⟩, fun γ hγ t ht ↦ by
      rw [eq_exp_smul_of_mem_forwardSolutions hγ ht]
      simp [norm_smul]⟩⟩

/-- For `a ≤ 0` the origin is Lyapunov stable for `x′ = a • x`. -/
theorem isLyapunovStable_const_smul (ha : a ≤ 0) :
    IsLyapunovStable (fun y : E ↦ a • y) 0 := by
  refine isLyapunovStable_iff.mpr fun ε hε ↦ ⟨ε, hε, fun y hy ↦
    ⟨⟨_, exp_smul_mem_forwardSolutions a y⟩, fun γ hγ t ht ↦ ?_⟩⟩
  rw [eq_exp_smul_of_mem_forwardSolutions hγ ht, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg y)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ha ht))).trans_lt
    (by simpa using hy)

/-- On a nontrivial real normed space, the origin is Lyapunov stable for `x′ = a • x` exactly
when `a ≤ 0`. -/
theorem isLyapunovStable_const_smul_iff [Nontrivial E] :
    IsLyapunovStable (fun y : E ↦ a • y) 0 ↔ a ≤ 0 := by
  refine ⟨fun h ↦ ?_, isLyapunovStable_const_smul⟩
  by_contra! ha
  obtain ⟨δ, hδ, hstable⟩ := isLyapunovStable_iff.mp h 1 one_pos
  obtain ⟨y, hy⟩ := exists_norm_eq E (half_pos hδ).le
  -- The solution `exp (a * t) • y` from `y` stays within distance `1` of the origin ...
  have hbound : ∀ t ≥ 0, Real.exp (a * t) * (δ / 2) < 1 := fun t ht ↦ by
    have h := (hstable y (by simpa [hy] using half_lt_self hδ)).2 _
      (exp_smul_mem_forwardSolutions a y) t ht
    rwa [dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hy] at h
  -- ... but at `t = 2 / (a * δ)` its norm is at least `(1 + 2 / δ) * (δ / 2) = δ / 2 + 1`.
  have hat : a * (2 / (a * δ)) = 2 / δ := by field_simp
  have hexp : 1 + 2 / δ ≤ Real.exp (a * (2 / (a * δ))) := by
    rw [hat, add_comm]
    exact Real.add_one_le_exp _
  have hlow : δ / 2 + 1 ≤ Real.exp (a * (2 / (a * δ))) * (δ / 2) := by
    calc δ / 2 + 1 = (1 + 2 / δ) * (δ / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp (by positivity)
  linarith [hbound (2 / (a * δ)) (by positivity)]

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
