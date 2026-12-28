/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.ConullFlow.Basic
public import TauCeti.MeasureTheory.Measure.Irrational
import TauCeti.Dynamics.Ergodic.ConullFlow.Density

/-!
# Checks: translation of the line as a conull flow

* Translation on `ℝ` transports the density `1_[0, 1]` to `1_[t, t + 1]` at time `t`
  (`TauCeti.map_timeMap_translation_withDensity_indicator_Icc`).
* Translation on `ℝ` is a single orbit, so `ℝ` is its only nonempty invariant set
  (`TauCeti.eq_univ_of_forall_mapsTo_vadd_real`). The irrational numbers are conull
  (`MeasureTheory.Measure.measure_compl_setOf_irrational`), but no conull flow is given by
  translation on them (`TauCeti.not_exists_conullFlow_translation_irrational`). So a conull set need
  not carry a given flow.
* The family `T t x = x + t` for `x ≠ 0`, `T t 0 = 0` satisfies the group law almost everywhere for
  each pair of times, but not everywhere. It is realized by translation
  (`TauCeti.translationOffZero_add_ae_eq`, `TauCeti.timeMap_ofVAdd_ae_eq_translationOffZero`).
* A realization is not unique as a pointwise flow: there is a conull flow on `ℝ` whose time-`t` maps
  agree almost everywhere with translation by `t`, for every `t`, and which differs from translation
  along every orbit (`TauCeti.exists_conullFlow_ae_eq_translation_forall_exists_ne`).
-/

public section

open MeasureTheory Set

namespace TauCeti

/-- Translation on `ℝ` transports the density `1_[0, 1]` to `1_[t, t + 1]` at time `t`. -/
theorem map_timeMap_translation_withDensity_indicator_Icc (t : ℝ) :
    ((volume : Measure ℝ).withDensity ((Icc 0 1).indicator 1)).map
        ((ConullFlow.ofVAdd (volume : Measure ℝ)).timeMap t) =
      volume.withDensity ((Icc t (t + 1)).indicator 1) := by
  rw [ConullFlow.map_timeMap_withDensity]
  congr 1
  ext x
  simp only [Function.comp_apply, ConullFlow.timeMap_ofVAdd, vadd_eq_add, indicator_apply, mem_Icc]
  congr 1
  rw [eq_iff_iff]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The only nonempty subset of `ℝ` invariant under all translations is `ℝ`. -/
theorem eq_univ_of_forall_mapsTo_vadd_real {s : Set ℝ} (hs : s.Nonempty)
    (hinv : ∀ t : ℝ, MapsTo (t +ᵥ ·) s s) : s = univ := by
  obtain ⟨x, hx⟩ := hs
  refine eq_univ_of_forall fun y ↦ ?_
  simpa using hinv (y - x) hx

/-- No conull flow is given by translation on the irrational numbers, although they are conull:
`√2 + (-√2) = 0` is rational. -/
theorem not_exists_conullFlow_translation_irrational :
    ¬ ∃ Φ : ConullFlow (volume : Measure ℝ), Φ.carrier = {x | Irrational x} ∧
      ∀ t : ℝ, ∀ x ∈ Φ.carrier, Φ.timeMap t x = t + x := by
  rintro ⟨Φ, hc, hΦ⟩
  have hx : √2 ∈ Φ.carrier := by
    rw [hc]
    exact irrational_sqrt_two
  have h := Φ.mapsTo_timeMap (-√2) hx
  rw [hΦ _ _ hx, neg_add_cancel, hc] at h
  exact not_irrational_zero h

/-! ### A family of maps that satisfies the group law only almost everywhere -/

/-- Translation of the line by `t`, changed to fix the point `0`. -/
noncomputable def translationOffZero (t x : ℝ) : ℝ :=
  if x = 0 then 0 else x + t

@[simp]
theorem translationOffZero_zero (t : ℝ) : translationOffZero t 0 = 0 :=
  ite_eq_left rfl

theorem translationOffZero_of_ne_zero (t : ℝ) {x : ℝ} (hx : x ≠ 0) :
    translationOffZero t x = x + t :=
  ite_eq_right hx

/-- The family is jointly measurable. -/
theorem measurable_uncurry_translationOffZero :
    Measurable (Function.uncurry translationOffZero) :=
  Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_const
    (measurable_snd.add measurable_fst)

/-- Each map of the family is translation, almost everywhere. -/
theorem translationOffZero_ae_eq (t : ℝ) : translationOffZero t =ᵐ[volume] (· + t) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with x hx using translationOffZero_of_ne_zero t hx

/-- The maps of the family preserve Lebesgue measure. -/
theorem measurePreserving_translationOffZero (t : ℝ) :
    MeasurePreserving (translationOffZero t) :=
  (measurePreserving_add_right volume t).congr
    (measurable_uncurry_translationOffZero.comp measurable_prodMk_left)
    (translationOffZero_ae_eq t).symm

/-- At time `0` the family is the identity. -/
theorem translationOffZero_time_zero : translationOffZero 0 = id := by
  ext x
  by_cases hx : x = 0 <;> simp [translationOffZero, hx]

/-- For each pair of times the group law holds almost everywhere. -/
theorem translationOffZero_add_ae_eq (s t : ℝ) :
    translationOffZero (s + t) =ᵐ[volume] translationOffZero s ∘ translationOffZero t := by
  filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (-t)] with x hx hxt
  rw [Function.comp_apply, translationOffZero_of_ne_zero _ hx, translationOffZero_of_ne_zero t hx,
    translationOffZero_of_ne_zero s fun h ↦ hxt (eq_neg_of_add_eq_zero_left h)]
  ring

/-- The group law fails at every point `x ≠ 0`, for some pair of times. -/
theorem exists_translationOffZero_add_ne {x : ℝ} (hx : x ≠ 0) :
    ∃ s t, translationOffZero (s + t) x ≠ translationOffZero s (translationOffZero t x) := by
  refine ⟨1, -x, ?_⟩
  rw [translationOffZero_of_ne_zero _ hx, translationOffZero_of_ne_zero _ hx, add_neg_cancel,
    translationOffZero_zero]
  norm_num

/-- The family is realized by translation, which is a flow on all of `ℝ`. -/
theorem timeMap_ofVAdd_ae_eq_translationOffZero (t : ℝ) :
    (ConullFlow.ofVAdd (volume : Measure ℝ)).timeMap t =ᵐ[volume] translationOffZero t := by
  filter_upwards [translationOffZero_ae_eq t] with x hx
  rw [hx, ConullFlow.timeMap_ofVAdd, vadd_eq_add, add_comm]

/-- There is a flow on `ℝ` whose time-`t` maps agree almost everywhere with translation by `t`, for
every `t`, although it differs at some time from the translation flow at every point. So a
realization is not determined pointwise, not even on a conull set. The flow is obtained from
translation by exchanging the points `0` and `1`. -/
theorem exists_conullFlow_ae_eq_translation_forall_exists_ne :
    ∃ Φ : ConullFlow (volume : Measure ℝ), Φ.carrier = univ ∧
      (∀ t, Φ.timeMap t =ᵐ[volume] (t + ·)) ∧ ∀ x, ∃ t, Φ.timeMap t x ≠ t + x := by
  have hswap : Measurable (Equiv.swap (0 : ℝ) 1) := by
    rw [funext (Equiv.swap_apply_def (0 : ℝ) 1)]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (Measurable.ite (measurableSet_singleton 1) measurable_const measurable_id)
  let σ : ℝ ≃ᵐ ℝ :=
    MeasurableEquiv.ofInvolutive (Equiv.swap 0 1) (Equiv.swap_apply_self 0 1) hswap
  have hσ₀ : σ 0 = 1 := Equiv.swap_apply_left 0 1
  have hσ₁ : σ 1 = 0 := Equiv.swap_apply_right 0 1
  have hσ {x : ℝ} (h₀ : x ≠ 0) (h₁ : x ≠ 1) : σ x = x := Equiv.swap_apply_of_ne_of_ne h₀ h₁
  have hσae : σ =ᵐ[volume] id := by
    filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ)] with x h₀ h₁ using hσ h₀ h₁
  let e : (univ : Set ℝ) ≃ᵐ ℝ := (MeasurableEquiv.Set.univ ℝ).trans σ
  have hσv : MeasurePreserving σ := (MeasurePreserving.id volume).congr σ.measurable hσae.symm
  have hval : MeasurePreserving Subtype.val (volume.comap (Subtype.val : univ → ℝ)) volume :=
    ⟨measurable_subtypeVal, Measure.map_comap_subtype_coe_eq_self volume .univ (by simp)⟩
  have he : MeasurePreserving e (volume.comap Subtype.val) volume := hσv.comp hval
  let Φ : ConullFlow (volume : Measure ℝ) := .ofMeasurableEquiv univ .univ (by simp) e he
  -- `MeasurableEquiv.Set.univ ℝ` is the coercion, so these two formulas hold by definition of `e`.
  have he_apply (x : (univ : Set ℝ)) : e x = σ x := rfl
  have he_symm (y : ℝ) : (e.symm y : ℝ) = σ.symm y := rfl
  have hσs : σ.symm = σ := MeasurableEquiv.ofInvolutive_symm ..
  have hΦ (t x : ℝ) : Φ.timeMap t x = σ (t + σ x) := by
    rw [ConullFlow.timeMap_ofMeasurableEquiv _ _ _ _ _ t (mem_univ x), he_symm, he_apply, hσs,
      vadd_eq_add]
  refine ⟨Φ, ConullFlow.carrier_ofMeasurableEquiv .., fun t ↦ ?_, fun x ↦ ?_⟩
  · filter_upwards [volume.ae_ne (0 : ℝ), volume.ae_ne (1 : ℝ), volume.ae_ne (-t),
      volume.ae_ne (1 - t)] with x h₀ h₁ h₂ h₃
    rw [hΦ, hσ h₀ h₁, hσ (fun h ↦ h₂ (by linarith)) fun h ↦ h₃ (by linarith)]
  · by_cases h₀ : x = 0
    · exact ⟨2, by rw [hΦ, h₀, hσ₀, hσ] <;> norm_num⟩
    by_cases h₁ : x = 1
    · exact ⟨2, by rw [hΦ, h₁, hσ₁, hσ] <;> norm_num⟩
    · exact ⟨-x, by rw [hΦ, hσ h₀ h₁, neg_add_cancel, hσ₀]; norm_num⟩

end TauCeti
