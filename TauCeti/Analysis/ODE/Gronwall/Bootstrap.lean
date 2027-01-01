/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A bootstrap with an exponential weight

Estimates for differential equations often have the following form: from a bound
`φ σ ≤ M e^{-c (σ - s)} + Q` on `[s, τ]` one obtains a better bound at the final time `τ`, in which
`M` is replaced by `P + M / 2`. If `φ` is continuous, this improvement can be absorbed:
`TauCeti.le_two_mul_exp_add_of_forall_le` gives the bound with `M = 2 P`. For `c > 0` this is a
decay estimate; for `c < 0` it replaces Grönwall's inequality when `φ τ` is controlled by the
supremum of `φ` over the past.

`TauCeti.norm_le_of_norm_deriv_le_of_past_sup_le` applies this bootstrap to a differential
inequality with a term controlled by the past supremum of the solution norm.

## Proof

Take for `M` the maximum over `[s, t]` of `max (φ σ - Q) 0 · e^{c (σ - s)}` and apply the
hypothesis at a point where the maximum is attained. This gives `M ≤ P + M / 2`, that is
`M ≤ 2 P`.
-/

public section

open Real Set

namespace TauCeti

/-- **Bootstrap with an exponential weight.** Let `φ` be continuous on `[s, t]` and `P ≥ 0`.
Suppose that whenever `φ σ ≤ M e^{-c (σ - s)} + Q` on `[s, τ]`, with `M ≥ 0` and `τ ∈ [s, t]`, the
bound improves at `τ` to `φ τ ≤ (P + M / 2) e^{-c (τ - s)} + Q`. Then
`φ t ≤ 2 P e^{-c (t - s)} + Q`. The rate `c` may have either sign. -/
theorem le_two_mul_exp_add_of_forall_le {φ : ℝ → ℝ} {c P Q s t : ℝ} (hst : s ≤ t)
    (hφ : ContinuousOn φ (Icc s t)) (hP : 0 ≤ P)
    (h : ∀ τ ∈ Icc s t, ∀ M, 0 ≤ M → (∀ σ ∈ Icc s τ, φ σ ≤ M * exp (-c * (σ - s)) + Q) →
      φ τ ≤ (P + M / 2) * exp (-c * (τ - s)) + Q) :
    φ t ≤ 2 * P * exp (-c * (t - s)) + Q := by
  set w : ℝ → ℝ := fun σ ↦ max (φ σ - Q) 0 * exp (c * (σ - s)) with hw
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (f := w) (nonempty_Icc.2 hst)
    (((hφ.sub continuousOn_const).sup continuousOn_const).mul
      (by fun_prop : Continuous fun σ ↦ exp (c * (σ - s))).continuousOn)
  have hcancel (σ : ℝ) : exp (c * (σ - s)) * exp (-c * (σ - s)) = 1 := by
    rw [← exp_add, show c * (σ - s) + -c * (σ - s) = 0 by ring, exp_zero]
  have hM : 0 ≤ w τ := mul_nonneg (le_max_right _ _) (exp_pos _).le
  have hφM : ∀ σ ∈ Icc s t, φ σ ≤ w τ * exp (-c * (σ - s)) + Q := by
    intro σ hσ
    have h₁ : φ σ - Q ≤ w σ * exp (-c * (σ - s)) := by
      rw [hw, mul_assoc, hcancel, mul_one]
      exact le_max_left _ _
    have h₂ : w σ ≤ w τ := hmax hσ
    linarith [mul_le_mul_of_nonneg_right h₂ (exp_pos (-c * (σ - s))).le]
  have key := h τ hτ (w τ) hM fun σ hσ ↦ hφM σ ⟨hσ.1, hσ.2.trans hτ.2⟩
  -- `M = w τ` is the maximum of `max (φ σ - Q) 0 e^{c (σ - s)}` on `[s, t]`; at the point `τ`
  -- where it is attained, `key` gives `M ≤ P + M / 2`.
  have hMle : w τ ≤ P + w τ / 2 := by
    have hwτ : w τ = max (φ τ - Q) 0 * exp (c * (τ - s)) := rfl
    rcases le_total (φ τ - Q) 0 with h | h
    · rw [hwτ, max_eq_right h, zero_mul]
      positivity
    · calc w τ = (φ τ - Q) * exp (c * (τ - s)) := by rw [hwτ, max_eq_left h]
        _ ≤ (P + w τ / 2) * exp (-c * (τ - s)) * exp (c * (τ - s)) := by
            gcongr
            linarith
        _ = P + w τ / 2 := by rw [mul_assoc, mul_comm (exp _), hcancel, mul_one]
  calc φ t ≤ w τ * exp (-c * (t - s)) + Q := hφM t ⟨hst, le_rfl⟩
    _ ≤ 2 * P * exp (-c * (t - s)) + Q := by gcongr; linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Grönwall inequality with a past supremum.** If `‖u'‖ ≤ L (‖u‖ + φ) + β`, where `φ` is
controlled by the supremum of `‖u‖` over the past and `β` has a primitive `J` that grows by
at most `D`, then `u` grows at most by a constant factor and a constant multiple of the data. -/
theorem norm_le_of_norm_deriv_le_of_past_sup_le {u u' : ℝ → E} {φ β J : ℝ → ℝ}
    {a b L K P D : ℝ} (hL : 0 ≤ L) (hP : 0 ≤ P)
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hu' : ∀ t ∈ Icc a b, ‖u' t‖ ≤ L * (‖u t‖ + φ t) + β t)
    (hJ : ∀ t ∈ Icc a b, HasDerivWithinAt J (β t) (Icc a b) t) (hJD : ∀ t ∈ Icc a b, J t - J a ≤ D)
    (hφ : ∀ t ∈ Icc a b, ∀ B : ℝ, (∀ σ ∈ Icc a t, ‖u σ‖ ≤ B) → φ t ≤ K * (B + P)) :
    ∀ t ∈ Icc a b, ‖u t‖ ≤ 2 * (‖u a‖ + L * K * P * (b - a) + D) *
      Real.exp ((2 * L * (1 + K) + 1) * (t - a)) := by
  intro t ht
  have huc : ContinuousOn u (Icc a b) := fun t ht ↦ (hu t ht).continuousWithinAt
  have hD : 0 ≤ D := (sub_self (J a)).symm.trans_le (hJD a (left_mem_Icc.2 (ht.1.trans ht.2)))
  have hba : 0 ≤ b - a := sub_nonneg.2 (ht.1.trans ht.2)
  have hK : 0 ≤ K := by
    by_contra! hK
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn huc
    have h1 := hφ t ht (max M ((φ t - 1) / K - P)) fun σ hσ ↦
      (hM σ ⟨hσ.1, hσ.2.trans ht.2⟩).trans (le_max_left _ _)
    have h2 := mul_le_mul_of_nonpos_left (le_max_right M ((φ t - 1) / K - P)) hK.le
    rw [mul_sub, mul_div_cancel₀ _ hK.ne] at h2
    linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2 * L * (1 + K) + 1 := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  rw [← hΛ]
  have h := le_two_mul_exp_add_of_forall_le (φ := fun t ↦ ‖u t‖) (c := -Λ) (Q := 0)
    (P := ‖u a‖ + L * K * P * (b - a) + D) ht.1 (huc.mono (Icc_subset_Icc_right ht.2)).norm
    (by positivity) fun τ hτ M hM huM ↦ ?_
  · simpa using h
  simp only [neg_neg, add_zero] at huM ⊢
  have hsub : Icc a τ ⊆ Icc a b := Icc_subset_Icc_right (hτ.2.trans ht.2)
  have hB (σ : ℝ) (hσ : σ ∈ Icc a τ) : HasDerivWithinAt
      (fun σ ↦ ‖u a‖ + M / 2 * Real.exp (Λ * (σ - a)) + L * K * P * (σ - a) + (J σ - J a))
      (M / 2 * (Real.exp (Λ * (σ - a)) * Λ) + L * K * P + β σ) (Icc a τ) σ := by
    have h1 := (((hasDerivAt_id σ).sub_const a).const_mul Λ).exp.const_mul (M / 2)
    have h2 := ((hasDerivAt_id σ).sub_const a).const_mul (L * K * P)
    simpa using ((h1.const_add ‖u a‖).fun_add h2).hasDerivWithinAt.fun_add
      (((hJ σ (hsub hσ)).mono hsub).sub_const (J a))
  have hexp := Real.one_le_exp (mul_nonneg hΛ0.le (sub_nonneg.2 hτ.1))
  have hbound (σ : ℝ) (hσ : σ ∈ Ico a τ) :
      ‖u' σ‖ ≤ M / 2 * (Real.exp (Λ * (σ - a)) * Λ) + L * K * P + β σ := by
    have hσ' := Ico_subset_Icc_self hσ
    have h1 := hφ σ (hsub hσ') (M * Real.exp (Λ * (σ - a))) fun σ' hσ'' ↦
      (huM σ' ⟨hσ''.1, hσ''.2.trans hσ'.2⟩).trans (by gcongr; exact hσ''.2)
    calc ‖u' σ‖ ≤ L * (‖u σ‖ + φ σ) + β σ := hu' σ (hsub hσ')
      _ ≤ L * (M * Real.exp (Λ * (σ - a)) + K * (M * Real.exp (Λ * (σ - a)) + P)) + β σ := by
          gcongr; exact huM σ hσ'
      _ = M / 2 * (Real.exp (Λ * (σ - a)) * (2 * L * (1 + K))) + L * K * P + β σ := by ring
      _ ≤ _ := by gcongr; linarith
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (huc.mono hsub)
    (fun σ hσ ↦ (hu σ (hsub (Ico_subset_Icc_self hσ))).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem ⟨hσ.1, hσ.2.trans_le (hτ.2.trans ht.2)⟩))
    (by simpa using div_nonneg hM zero_le_two) (fun σ hσ ↦ (hB σ hσ).continuousWithinAt)
    (fun σ hσ ↦ (hB σ (Ico_subset_Icc_self hσ)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hσ)) hbound (right_mem_Icc.2 hτ.1)
  have h1 : L * K * P * (τ - a) ≤ L * K * P * (b - a) := by gcongr; exact hτ.2.trans ht.2
  calc ‖u τ‖ ≤ (‖u a‖ + L * K * P * (b - a) + D) * 1 + M / 2 * Real.exp (Λ * (τ - a)) := by
        linarith [hJD τ (hsub (right_mem_Icc.2 hτ.1))]
    _ ≤ _ := by rw [add_mul _ (M / 2)]; gcongr

end TauCeti
