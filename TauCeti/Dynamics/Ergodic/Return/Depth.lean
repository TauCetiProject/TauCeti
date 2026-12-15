/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap.Kac
public import TauCeti.Dynamics.Ergodic.ReturnTime
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Return times and mesh depth

Use depth zero off a return box. In the box the depth is one plus
the next return time. Kac's identity gives integrability. The tail
formula and the Borel–Cantelli lemma then give sublinear growth.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {T : X → X} {s : Set X} {μ : Measure X}

omit [MeasurableSpace X] in
/-- A return box gives a natural depth. The exceptional infinite return
time uses depth one. -/
noncomputable def returnDepth (T : X → X) (s : Set X) : X → ℕ :=
  s.indicator fun x ↦ (TauCeti.positiveReturnTime T s x).toNat + 1

omit [MeasurableSpace X] in
theorem returnDepth_pos_iff (x : X) : 0 < returnDepth T s x ↔ x ∈ s := by
  by_cases h : x ∈ s <;> simp [returnDepth, h]

omit [MeasurableSpace X] in
theorem returnDepth_eq_of_mem {x : X} (hx : x ∈ s) :
    returnDepth T s x = (TauCeti.positiveReturnTime T s x).toNat + 1 :=
  indicator_of_mem hx _

omit [MeasurableSpace X] in
/-- The future visits to the box determine the depth. -/
theorem returnDepth_eq_of_iff {x y : X} (h : ∀ n : ℕ, T^[n] x ∈ s ↔ T^[n] y ∈ s) :
    returnDepth T s x = returnDepth T s y := by
  have h0 : x ∈ s ↔ y ∈ s := h 0
  by_cases hx : x ∈ s
  · rw [returnDepth_eq_of_mem hx, returnDepth_eq_of_mem (h0.mp hx)]
    have he : TauCeti.positiveReturnTime T s x = TauCeti.positiveReturnTime T s y := by
      apply eq_of_forall_ge_iff
      intro t
      induction t using ENat.recTopCoe with
      | top => simp
      | coe n => simp only [TauCeti.positiveReturnTime_le_iff, h]
    rw [he]
  · simp [returnDepth, hx, mt h0.mpr hx]

theorem measurable_returnDepth (hT : Measurable T) (hs : MeasurableSet s) :
    Measurable (returnDepth T s) :=
  ((measurable_of_countable fun t : ℕ∞ ↦ t.toNat + 1).comp
    (TauCeti.measurable_positiveReturnTime hT hs)).indicator hs

/-- The mesh depth has finite mean. -/
theorem lintegral_returnDepth_ne_top [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hs : MeasurableSet s) :
    (∫⁻ x, (returnDepth T s x : ℝ≥0∞) ∂μ) ≠ ∞ := by
  let r (x : X) : ℝ≥0∞ := TauCeti.positiveReturnTime T s x
  have hm : Measurable r := (measurable_of_countable ENat.toENNReal).comp
    (TauCeti.measurable_positiveReturnTime hT.measurable hs)
  have hle (x : X) : (returnDepth T s x : ℝ≥0∞) ≤ s.indicator (fun x ↦ r x + 1) x := by
    by_cases hx : x ∈ s
    · rw [returnDepth_eq_of_mem hx, indicator_of_mem hx, Nat.cast_add, Nat.cast_one]
      refine add_le_add_left ?_ _
      by_cases h : TauCeti.positiveReturnTime T s x = ⊤
      · simp [h]
      · rw [← ENat.toENNReal_coe, ENat.natCast_toNat h]
    · simp [returnDepth, hx]
  apply ne_top_of_le_ne_top _ (lintegral_mono hle)
  rw [lintegral_indicator hs, lintegral_add_left hm, lintegral_const, Measure.restrict_apply_univ,
    one_mul]
  unfold r
  rw [TauCeti.lintegral_positiveReturnTime_eq_measure_iUnion_preimage hT hs]
  exact ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ s⟩

/-- An integrable natural depth along a stationary orbit grows more slowly
than any positive linear function. -/
theorem ae_eventually_mul_depth_le (hT : MeasurePreserving T μ μ)
    {d : X → ℕ} (hd : Measurable d) (hfin : (∫⁻ x, (d x : ℝ≥0∞) ∂μ) ≠ ∞) (L : ℕ) :
    ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, L * d (T^[n] x) ≤ n := by
  let r (x : X) : ℕ∞ := (L * d x : ℕ)
  have hr : Measurable r := (measurable_of_countable fun n : ℕ ↦ ((L * n : ℕ) : ℕ∞)).comp hd
  have hs (n : ℕ) : MeasurableSet {x | (n : ℕ∞) < r x} :=
    hr (.of_discrete (s := Ioi (n : ℕ∞)))
  have hsum : (∑' n : ℕ, μ ((T^[n]) ⁻¹' {x | (n : ℕ∞) < r x})) ≠ ∞ := by
    simp_rw [fun n ↦ (hT.iterate n).measure_preimage (hs n).nullMeasurableSet]
    rw [← lintegral_enat_eq_tsum μ hs]
    simp only [r, ENat.toENNReal_coe]
    simp only [Nat.cast_mul]
    have hm : Measurable fun x ↦ (d x : ℝ≥0∞) :=
      (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp hd
    rw [lintegral_const_mul _ hm]
    exact ENNReal.mul_ne_top (by simp) hfin
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with n hn
  change ¬ (n : ℕ∞) < ((L * d (T^[n] x) : ℕ) : ℕ∞) at hn
  exact_mod_cast le_of_not_gt hn

end MeasureTheory
