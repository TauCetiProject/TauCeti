/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.LeftStep
public import TauCeti.Probability.Process.SimpleProcess.NormalForm
import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
import TauCeti.Probability.Process.SimpleProcess.FiniteGrid

/-!
# Sampling a bounded adapted process along a finite set of times

Let `Y` be a bounded adapted process, `D` a finite set of times and `T` a time. The process
`t ↦ Y (D.leftStep t)`, which holds on each interval between consecutive points of `insert ⊥ D` the
value of `Y` at its left endpoint, is a simple process once it is set to zero after `T`. Up to time
`T`, its elementary integral against `X` is the Riemann sum
`∑ d, B (Y d⁻) (X d - X d⁻)`, over the points `d` of `D` strictly before `t` and `d = t`, where
`d⁻ = D.leftStep d`.

The value at `⊥` is `Y ⊥`, so that the simple process and the sampled process agree at every time of
`[⊥, T]`.

## Main statements

* `TauCeti.SimpleProcess.exists_eq_comp_leftStep`: the simple process, and its elementary integrals.
-/

public section

open MeasureTheory

namespace TauCeti.SimpleProcess

variable {ι Ω E F G : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {𝓕 : Filtration ι mΩ}

/-- The elementary integral at `t` of a simple process whose intervals have no endpoint before `t`
outside of `insert ⊥ D` is its Riemann sum along `D`. -/
theorem integral_apply_eq_sum_leftStep {B : E →L[ℝ] F →L[ℝ] G} (V : SimpleProcess E 𝓕)
    {D : Finset ι} {t : ι} (hD : ∀ e ∈ V.endpoints, e ≠ ⊥ → e < t → e ∈ D) (X : ι → Ω → F)
    (ω : Ω) :
    (V ●[B] X) t ω = ∑ d ∈ insert t (D.filter (· < t)),
      B (V d ω) (X d ω - X (D.leftStep d) ω) := by
  have h := D.sum_sub_leftStep (fun s ↦ (V ●[B] X) s ω) t
  rw [show (V ●[B] X) ⊥ ω = 0 by simp [integral_apply], sub_zero] at h
  refine h.symm.trans (Finset.sum_congr rfl fun d hd ↦ ?_)
  have hdt : d ≤ t := by
    rcases Finset.mem_insert.1 hd with rfl | hd
    exacts [le_rfl, (Finset.mem_filter.1 hd).2.le]
  exact V.integral_apply_sub_integral_apply X (D.leftStep_le d) (fun e he h ↦
    (D.le_leftStep (hD e he (bot_le.trans_lt h.1).ne' (h.2.trans_le hdt)) h.2).not_gt h.1) ω

/-- **Sampling a bounded adapted process.** For a bounded adapted process `Y`, a finite set of times
`D` and a time `T`, there is a simple process equal to `Y (D.leftStep t)` at every `t ≤ T` and to
zero after `T`. At every `t ≤ T`, its elementary integral is the Riemann sum of `Y` along `D`. -/
theorem exists_eq_comp_leftStep {Y : ι → Ω → E} (hY : StronglyAdapted 𝓕 Y) {C : ℝ}
    (hC : ∀ t ω, ‖Y t ω‖ ≤ C) (D : Finset ι) (T : ι) :
    ∃ V : SimpleProcess E 𝓕, (∀ t ≤ T, V t = Y (D.leftStep t)) ∧ (∀ t, T < t → V t = 0) ∧
      ∀ (B : E →L[ℝ] F →L[ℝ] G) (X : ι → Ω → F), ∀ t ≤ T, ∀ ω,
        (V ●[B] X) t ω = ∑ d ∈ insert t (D.filter (· < t)),
          B (Y (D.leftStep d) ω) (X d ω - X (D.leftStep d) ω) := by
  classical
  let G₀ : Finset ι := insert ⊥ (insert T (D.filter (· < T)))
  let U : SimpleProcess E 𝓕 := ofGrid G₀ Y (fun s _ ↦ hY s) ⟨C, fun s _ ↦ hC s⟩
  let V : SimpleProcess E 𝓕 :=
    { U with
      valueBot := Y ⊥
      stronglyMeasurable_valueBot := hY ⊥
      bounded_valueBot := ⟨C, hC ⊥⟩ }
  have hG₀T : ∀ g ∈ G₀, g ≤ T := by grind
  have hVU : ∀ t ≠ ⊥, V t = U t := fun t ht ↦ by
    ext ω
    exact apply_congr_of_ne_bot ht fun _ ↦ rfl
  have hend : V.endpoints ⊆ G₀ := by
    rw [endpoints_def, show V.value = U.value from rfl, ← endpoints_def]
    exact endpoints_ofGrid_subset _ _
  have hV : ∀ t ≤ T, V t = Y (D.leftStep t) := fun t ht ↦ by
    rcases eq_or_ne t ⊥ with rfl | ht₀
    · rw [Finset.leftStep_bot]
      exact funext V.apply_bot
    have hmem : D.leftStep t ∈ G₀ := by
      have := D.leftStep_mem_insert_bot t
      have := D.leftStep_lt ht₀
      grind
    have hlt : D.leftStep t < T := (D.leftStep_lt ht₀).trans_le ht
    have hnext : t ≤ G₀.gridNext (D.leftStep t) := by
      have h₁ := (Finset.lt_gridNext_iff (G := G₀)).2 ⟨T, by simp [G₀], hlt⟩
      by_contra! h
      have h₂ : G₀.gridNext (D.leftStep t) ∈ D := by
        have h₂ := Finset.gridNext_mem hmem
        simp only [G₀, Finset.mem_insert, Finset.mem_filter] at h₂
        exact h₂.elim (fun h₂ ↦ absurd (h₂ ▸ h₁) not_lt_bot)
          (·.elim (fun h₂ ↦ absurd (h₂ ▸ h) ht.not_gt) (·.1))
      exact (Finset.le_leftStep h₂ h).not_gt h₁
    rw [hVU t ht₀]
    exact funext (ofGrid_apply_of_mem_Ioc _ _ hmem ⟨D.leftStep_lt ht₀, hnext⟩)
  refine ⟨V, hV, fun t ht ↦ V.apply_eq_zero_of_forall_lt (bot_le.trans_lt ht).ne'
    fun e he ↦ (hG₀T e (hend he)).trans_lt ht, fun B X t ht ω ↦ ?_⟩
  rw [V.integral_apply_eq_sum_leftStep (D := D) (fun e he he₀ het ↦ by grind) X ω]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [hV d (by grind)]

end TauCeti.SimpleProcess
