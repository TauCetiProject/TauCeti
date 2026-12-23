/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap.Kac

/-!
# Return depth

The function `TauCeti.returnDepth` sets the grid depth along an orbit. It is zero
off `s` and one plus the first positive return time on `s`, with value one if
there is no return. For measurable data it is measurable. Its integral is finite
for a map that preserves a finite measure.
## References

* G. A. Margulis and G. M. Tomanov, *Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces*, Invent. Math. 116 (1994), 347–392,
  Proposition 9.3 and its remark, pp. 381–383. [DOI](https://doi.org/10.1007/BF01231565)
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti

variable {X : Type*} {T : X → X} {s : Set X}

/-- The grid depth is zero off `s` and `(positiveReturnTime T s x).toNat + 1` on `s`.
It is one on `s` when there is no return. -/
noncomputable def returnDepth (T : X → X) (s : Set X) : X → ℕ :=
  s.indicator fun x ↦ (TauCeti.positiveReturnTime T s x).toNat + 1

/-- The depth equals one plus the integer return time on `s` and zero outside it. -/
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
theorem returnDepth_eq_zero_iff {x : X} : returnDepth T s x = 0 ↔ x ∉ s := by
  rw [← returnDepth_pos_iff (T := T), not_lt, Nat.le_zero]

@[simp]
theorem returnDepth_eq_of_mem {x : X} (hx : x ∈ s) :
    returnDepth T s x = (TauCeti.positiveReturnTime T s x).toNat + 1 :=
  indicator_of_mem hx _

/-- At each positive time there is a previous visit whose depth still
controls the current time. -/
theorem exists_lt_returnDepth_of_frequently {B : Set X} {x : X}
    (hx : x ∈ B) (ho : ∃ᶠ n in atTop, T^[n] x ∈ B)
    {n : ℕ} (hn : 0 < n) :
    ∃ j < n, T^[j] x ∈ B ∧ n - j < returnDepth T B (T^[j] x) := by
  classical
  let P (i : ℕ) := T^[i] x ∈ B
  let j := Nat.findGreatest P (n - 1)
  have hj : j < n := by
    have : j ≤ n - 1 := Nat.findGreatest_le _
    omega
  have hmem : T^[j] x ∈ B := Nat.findGreatest_spec (Nat.zero_le _) (show P 0 from hx)
  refine ⟨j, hj, hmem, ?_⟩
  obtain ⟨m, hnm, hm⟩ := frequently_atTop.mp ho n
  have hfin : TauCeti.positiveReturnTime T B (T^[j] x) ≠ ⊤ := by
    refine TauCeti.positiveReturnTime_ne_top_iff.mpr ⟨m - j, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact hm
  have hlt : ((n - 1 - j : ℕ) : ℕ∞) < positiveReturnTime T B (T^[j] x) := by
    refine lt_positiveReturnTime_iff.mpr fun i hi hle hret ↦ ?_
    rw [← Function.iterate_add_apply] at hret
    exact Nat.findGreatest_is_greatest (P := P) (show j < i + j by omega) (by omega) hret
  rw [← ENat.natCast_toNat hfin, Nat.cast_lt] at hlt
  rw [returnDepth_eq_of_mem hmem]
  omega

/-- The future visits to `s` determine the depth. -/
theorem returnDepth_eq_of_iff {x y : X} (h : ∀ n : ℕ, T^[n] x ∈ s ↔ T^[n] y ∈ s) :
    returnDepth T s x = returnDepth T s y := by
  have h0 : x ∈ s ↔ y ∈ s := h 0
  by_cases hx : x ∈ s
  · rw [returnDepth_eq_of_mem hx, returnDepth_eq_of_mem (h0.mp hx)]
    have he : TauCeti.positiveReturnTime T s x = TauCeti.positiveReturnTime T s y := by
      apply WithTop.eq_of_forall_le_coe_iff
      intro n
      refine (positiveReturnTime_le_iff (T := T) (A := s) (x := x) (k := n)).trans ?_
      refine Iff.trans ?_ (positiveReturnTime_le_iff (T := T) (A := s) (x := y) (k := n)).symm
      simp only [h]
    rw [he]
  · rw [returnDepth_eq_zero_of_notMem hx, returnDepth_eq_zero_of_notMem (mt h0.mpr hx)]

variable [MeasurableSpace X] {μ : Measure X}

/-- The return depth of a measurable set under a measurable map is measurable. -/
theorem _root_.Measurable.returnDepth (hT : Measurable T) (hs : MeasurableSet s) :
    Measurable (TauCeti.returnDepth T s) :=
  ((measurable_of_countable fun t : ℕ∞ ↦ t.toNat + 1).comp
    (TauCeti.measurable_positiveReturnTime hT hs)).indicator hs

/-- For a measurable set and a map that preserves a finite measure, the return depth
has finite lower integral. -/
theorem _root_.MeasureTheory.MeasurePreserving.lintegral_returnDepth_ne_top [IsFiniteMeasure μ]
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

end TauCeti
