/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Logistic
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.Analysis.ODE.ExistUnique

/-!
# The SIS model

In the SIS model of an epidemic, infective individuals recover at rate `γ` and are then again
susceptible. The infective fraction `i` (with susceptible fraction `s = 1 - i`) solves

  `i' = β i (1 - i) - γ i`,

where `β` is the transmission rate. This file states the equation as the scalar vector field
`TauCeti.sisField β γ`, whose solutions on `[0, ∞)` (in the sense of Mathlib's
`IsIntegralCurveOn`, with a one-sided derivative at `0`) enter the statements as hypotheses.

For `β ≠ 0` and `β ≠ γ` the field is the logistic field with rate `β - γ` and capacity
`1 - γ / β`, so the logistic equation describes the solutions. For `β = γ` the field is `-β i²`,
and the solution from `i 0` is `t ↦ i 0 / (1 + β i 0 t)`. Consequently, for `β > 0` every
solution on `[0, ∞)` with `i 0 > 0` tends to `max 0 (1 - γ / β)`: to the endemic level
`1 - γ / β` if `γ < β`, and to `0` if `β ≤ γ`.

## Main definitions

* `TauCeti.sisField β γ`: the field `i ↦ β i (1 - i) - γ i`.

## Main results

* `TauCeti.sisField_eq_logisticField`: for `β ≠ 0` and `β ≠ γ`,
  `sisField β γ = logisticField (β - γ) (1 - γ / β)`.
* `TauCeti.isIntegralCurveOn_sisField_self_iff`: for `β i 0 ≥ 0`, a curve solves `i' = -β i²`
  on `[0, ∞)` if and only if it is `t ↦ i 0 / (1 + β i 0 t)` there.
* `TauCeti.tendsto_sis`: for `β > 0` and `i 0 > 0`, a solution on `[0, ∞)` tends to
  `max 0 (1 - γ / β)`.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- The field `i ↦ β i (1 - i) - γ i` of the infective fraction in the SIS model, with
transmission rate `β` and recovery rate `γ`. -/
def sisField (β γ i : ℝ) : ℝ :=
  β * i * (1 - i) - γ * i

/-- Unfolding lemma for `sisField`. -/
theorem sisField_def (β γ i : ℝ) : sisField β γ i = β * i * (1 - i) - γ * i := (rfl)

/-- The disease-free state is an equilibrium of the SIS field. -/
@[simp]
theorem sisField_zero (β γ : ℝ) : sisField β γ 0 = 0 := by
  simp [sisField_def]

/-- For `β ≠ 0` the endemic level `1 - γ / β` is an equilibrium of the SIS field. -/
theorem sisField_one_sub_div {β : ℝ} (hβ : β ≠ 0) (γ : ℝ) : sisField β γ (1 - γ / β) = 0 := by
  rw [sisField_def]
  field_simp
  ring

/-- The SIS field is a polynomial in `i`, hence smooth. -/
theorem contDiff_sisField (β γ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (sisField β γ) := by
  unfold sisField
  fun_prop

/-- For `β ≠ 0` and `β ≠ γ` the SIS field is the logistic field with rate `β - γ` and capacity
`1 - γ / β`. -/
theorem sisField_eq_logisticField {β γ : ℝ} (hβ : β ≠ 0) (hβγ : β ≠ γ) :
    sisField β γ = logisticField (β - γ) (1 - γ / β) := by
  have hβγ' : β - γ ≠ 0 := sub_ne_zero.2 hβγ
  funext x
  rw [sisField_def, logisticField_def, one_sub_div hβ]
  field_simp
  ring

/-- **The SIS model at `β = γ`.** If `β i 0 ≥ 0`, a curve `i` solves
`i' = sisField β β i = -β i²` on `[0, ∞)` if and only if it agrees there with
`t ↦ i 0 / (1 + β i 0 t)`. -/
theorem isIntegralCurveOn_sisField_self_iff {β : ℝ} {i : ℝ → ℝ} (h : 0 ≤ β * i 0) :
    IsIntegralCurveOn i (fun _ ↦ sisField β β) (Ici 0) ↔
      EqOn i (fun t ↦ i 0 / (1 + β * i 0 * t)) (Ici 0) := by
  have hsol : IsIntegralCurveOn (fun t ↦ i 0 / (1 + β * i 0 * t)) (fun _ ↦ sisField β β)
      (Ici 0) := by
    intro t ht
    have hD : 1 + β * i 0 * t ≠ 0 := by
      have := mul_nonneg h (mem_Ici.1 ht)
      exact (by linarith : (0 : ℝ) < 1 + β * i 0 * t).ne'
    have hd : HasDerivAt (fun u ↦ 1 + β * i 0 * u) (β * i 0) t := by
      simpa using ((hasDerivAt_id t).const_mul (β * i 0)).const_add 1
    refine (((hasDerivAt_const t (i 0)).div hd hD).hasDerivWithinAt).congr_deriv ?_
    beta_reduce
    rw [sisField_def]
    field_simp
    ring
  refine ⟨fun hi ↦ ?_, fun h t ht ↦ ?_⟩
  · exact hi.eqOn_of_contDiffAt hsol isPreconnected_Ici
      (fun _ _ ↦ (contDiff_sisField β β).contDiffAt) (mem_Ici.2 le_rfl) (by simp)
  · rw [h ht]
    exact (hsol t ht).congr h (h ht)

/-- **Limit of the SIS model.** For `β > 0`, a solution of the SIS model on `[0, ∞)` with a
positive initial value tends to `max 0 (1 - γ / β)`: to the endemic level `1 - γ / β` if
`γ < β`, and to `0` if `β ≤ γ`. -/
theorem tendsto_sis {β γ : ℝ} (hβ : 0 < β) {i : ℝ → ℝ}
    (hi : IsIntegralCurveOn i (fun _ ↦ sisField β γ) (Ici 0)) (h0 : 0 < i 0) :
    Tendsto i atTop (𝓝 (max 0 (1 - γ / β))) := by
  rcases lt_trichotomy γ β with hγβ | rfl | hβγ
  · have hK : 0 < 1 - γ / β := sub_pos.2 ((div_lt_one hβ).2 hγβ)
    rw [max_eq_right hK.le]
    rw [sisField_eq_logisticField hβ.ne' hγβ.ne'] at hi
    exact tendsto_atTop_of_isIntegralCurveOn_logisticField (sub_pos.2 hγβ) hK hi h0
  · rw [div_self hβ.ne', sub_self, max_self]
    have h := (isIntegralCurveOn_sisField_self_iff (mul_pos hβ h0).le).1 hi
    refine (Tendsto.const_div_atTop ?_ (i 0)).congr'
      (eventually_ge_atTop 0 |>.mono fun _ ht ↦ (h ht).symm)
    exact tendsto_atTop_add_const_left _ 1 (tendsto_id.const_mul_atTop (mul_pos hβ h0))
  · have hK : 1 - γ / β < 0 := sub_neg.2 ((one_lt_div hβ).2 hβγ)
    rw [max_eq_left hK.le]
    rw [sisField_eq_logisticField hβ.ne' hβγ.ne] at hi
    -- For `t ≥ 0` the denominator `i 0 (1 - e) + (1 - γ / β) e` with `e ≥ 1` is negative.
    have hD : ∀ t ∈ Ici (0 : ℝ), i 0 + (1 - γ / β - i 0) * Real.exp (-((β - γ) * t)) ≠ 0 := by
      intro t ht
      have he : 1 ≤ Real.exp (-((β - γ) * t)) := Real.one_le_exp
        (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hβγ.le) (mem_Ici.1 ht)))
      have h1 := mul_nonneg h0.le (sub_nonneg.2 he)
      have h2 := mul_neg_of_neg_of_pos hK (one_pos.trans_le he)
      exact (by nlinarith : i 0 + (1 - γ / β - i 0) * Real.exp (-((β - γ) * t)) < 0).ne
    have h := (isIntegralCurveOn_logisticField_iff_of_denom_ne_zero hD).1 hi
    exact (tendsto_logisticSolution_atTop_zero_of_neg (sub_neg.2 hβγ) (hK.trans h0).ne).congr'
      (eventually_ge_atTop 0 |>.mono fun _ ht ↦ (h ht).symm)

end TauCeti
