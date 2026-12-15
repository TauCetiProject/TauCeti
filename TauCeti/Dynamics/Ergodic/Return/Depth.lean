/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap.Kac

/-!
# Return times and mesh depth

Use depth zero off a return box. In the box the depth is one plus
the next return time. Kac's identity gives integrability. The general
orbit estimate `MeasureTheory.MeasurePreserving.ae_eventually_mul_depth_le`
then gives sublinear growth for almost every starting point.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} {T : X → X} {s : Set X}

/-- A return box gives a natural depth. The exceptional infinite return
time uses depth one. -/
noncomputable def returnDepth (T : X → X) (s : Set X) : X → ℕ :=
  s.indicator fun x ↦ (TauCeti.positiveReturnTime T s x).toNat + 1

/-- The depth equals one plus the integer return time on the box and zero outside it. -/
theorem returnDepth_def (T : X → X) (s : Set X) :
    returnDepth T s = s.indicator fun x ↦ (TauCeti.positiveReturnTime T s x).toNat + 1 :=
  (rfl)

@[simp]
theorem returnDepth_eq_zero_of_notMem {x : X} (hx : x ∉ s) : returnDepth T s x = 0 :=
  indicator_of_notMem hx _

@[simp]
theorem returnDepth_pos_iff (x : X) : 0 < returnDepth T s x ↔ x ∈ s := by
  by_cases h : x ∈ s <;> simp [returnDepth, h]

@[simp]
theorem returnDepth_eq_of_mem {x : X} (hx : x ∈ s) :
    returnDepth T s x = (TauCeti.positiveReturnTime T s x).toNat + 1 :=
  indicator_of_mem hx _

/-- The future visits to the box determine the depth. -/
theorem returnDepth_eq_of_iff {x y : X} (h : ∀ n : ℕ, T^[n] x ∈ s ↔ T^[n] y ∈ s) :
    returnDepth T s x = returnDepth T s y := by
  have h0 : x ∈ s ↔ y ∈ s := h 0
  by_cases hx : x ∈ s
  · rw [returnDepth_eq_of_mem hx, returnDepth_eq_of_mem (h0.mp hx)]
    have he : TauCeti.positiveReturnTime T s x = TauCeti.positiveReturnTime T s y := by
      apply WithTop.eq_of_forall_le_coe_iff
      intro n
      have hle : TauCeti.positiveReturnTime T s x ≤ (n : ℕ∞) ↔
          TauCeti.positiveReturnTime T s y ≤ (n : ℕ∞) := by
        simp only [TauCeti.positiveReturnTime_le_iff, h]
      exact hle
    rw [he]
  · rw [returnDepth_eq_zero_of_notMem hx, returnDepth_eq_zero_of_notMem (mt h0.mpr hx)]

variable [MeasurableSpace X] {μ : Measure X}

/-- The return depth of a measurable set under a measurable map is measurable. -/
theorem _root_.Measurable.returnDepth (hT : Measurable T) (hs : MeasurableSet s) :
    Measurable (MeasureTheory.returnDepth T s) :=
  ((measurable_of_countable fun t : ℕ∞ ↦ t.toNat + 1).comp
    (TauCeti.measurable_positiveReturnTime hT hs)).indicator hs

/-- The mesh depth has finite mean. -/
theorem MeasurePreserving.lintegral_returnDepth_ne_top [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hs : MeasurableSet s) :
    (∫⁻ x, (returnDepth T s x : ℝ≥0∞) ∂μ) ≠ ∞ := by
  let r (x : X) : ℝ≥0∞ := TauCeti.positiveReturnTime T s x
  have hm : Measurable r := (measurable_of_countable ENat.toENNReal).comp
    (TauCeti.measurable_positiveReturnTime hT.measurable hs)
  have hle (x : X) : (returnDepth T s x : ℝ≥0∞) ≤ s.indicator (fun x ↦ r x + 1) x := by
    by_cases hx : x ∈ s
    · rw [returnDepth_eq_of_mem hx, indicator_of_mem hx, Nat.cast_add, Nat.cast_one]
      refine add_le_add_left ?_ _
      exact ENat.natCast_le_toENNReal.mpr (ENat.natCast_toNat_le_self _)
    · simp [returnDepth, hx]
  apply ne_top_of_le_ne_top _ (lintegral_mono hle)
  rw [lintegral_indicator hs, lintegral_add_left hm, lintegral_const, Measure.restrict_apply_univ,
    one_mul]
  unfold r
  rw [TauCeti.lintegral_positiveReturnTime_eq_measure_iUnion_preimage hT hs]
  exact ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ s⟩

end MeasureTheory
