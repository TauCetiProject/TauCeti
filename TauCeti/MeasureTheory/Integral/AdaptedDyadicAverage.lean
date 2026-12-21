/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Dyadic conditional expectations and martingale differences

On `ℝⁿ = ι → ℝ` with Lebesgue measure, the **level-`k` dyadic average** of `f : (ι → ℝ) → E` is

`dyadicExpectation k f x = ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume`,

and the **level-`k` dyadic martingale difference** is

`dyadicDifference k f x = dyadicExpectation k f x - dyadicExpectation (k + 1) f x`.

This file provides the foundational definitions and basic algebraic, norm, and measurability
properties of `dyadicExpectation` and `dyadicDifference`, in preparation for the dyadic
orthogonality, Carleson packing, and accretive adapted square function bounds.

## Main declarations

* `TauCeti.dyadicExpectation`: the level-`k` dyadic average `E_k f`.
* `TauCeti.dyadicDifference`: the level-`k` dyadic difference `D_k f = E_k f - E_{k+1} f`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

section DyadicAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **level-`k` dyadic average** of `f : (ι → ℝ) → E`: at each point `x`, the Bochner
average of `f` over the dyadic cube of level `k` containing `x`. -/
noncomputable def dyadicExpectation (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume

theorem dyadicExpectation_def (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicExpectation k f x = ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume :=
  (rfl)

/-- On any dyadic cube `dyadicCube k m`, `dyadicExpectation k f` takes the constant value
`⨍ y in dyadicCube k m, f y ∂volume`. -/
theorem dyadicExpectation_eq_setAverage {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) (f : (ι → ℝ) → E) :
    dyadicExpectation k f x = ⨍ y in dyadicCube k m, f y ∂volume := by
  rw [dyadicExpectation_def, mem_dyadicCube.1 hx]

@[simp]
theorem dyadicExpectation_zero (k : ℤ) (x : ι → ℝ) :
    dyadicExpectation k (0 : (ι → ℝ) → E) x = 0 := by
  simp [dyadicExpectation_def]

@[simp]
theorem dyadicExpectation_const [CompleteSpace E] (k : ℤ) (c : E) (x : ι → ℝ) :
    dyadicExpectation k (fun _ ↦ c) x = c := by
  rw [dyadicExpectation_def, setAverage_const (volume_dyadicCube_pos _ _).ne'
    (volume_dyadicCube_ne_top _ _)]

theorem dyadicExpectation_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicExpectation k (fun y ↦ c • f y) x = c • dyadicExpectation k f x := by
  haveI : SMulCommClass ℝ 𝕜 E :=
    ⟨fun r c x ↦ (map_real_smul (DistribSMul.toAddMonoidHom E c)
      (continuous_const_smul c) r x).symm⟩
  rw [dyadicExpectation_def, dyadicExpectation_def, setAverage_eq, setAverage_eq, integral_smul,
    smul_comm]

theorem enorm_dyadicExpectation_le_setLAverage (k : ℤ) (f : (ι → ℝ) → E) {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) :
    ‖dyadicExpectation k f x‖ₑ ≤ ⨍⁻ y in dyadicCube k m, ‖f y‖ₑ ∂volume := by
  rw [dyadicExpectation_eq_setAverage hx]
  exact enorm_setAverage_le_setLAverage volume f (dyadicCube k m)

/-- The **level-`k` dyadic martingale difference** `D_k f = E_k f - E_{k+1} f`. -/
noncomputable def dyadicDifference (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) : E :=
  dyadicExpectation k f x - dyadicExpectation (k + 1) f x

theorem dyadicDifference_def (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k f x = dyadicExpectation k f x - dyadicExpectation (k + 1) f x :=
  (rfl)

@[simp]
theorem dyadicDifference_zero (k : ℤ) (x : ι → ℝ) :
    dyadicDifference k (0 : (ι → ℝ) → E) x = 0 := by
  simp [dyadicDifference_def]

@[simp]
theorem dyadicDifference_const (k : ℤ) (c : E) (x : ι → ℝ) :
    dyadicDifference k (fun _ ↦ c) x = 0 := by
  by_cases hE : CompleteSpace E
  · simp [dyadicDifference_def]
  · simp [dyadicDifference_def, dyadicExpectation_def, setAverage_eq,
      integral_of_not_completeSpace hE]

theorem dyadicDifference_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k (fun y ↦ c • f y) x = c • dyadicDifference k f x := by
  rw [dyadicDifference_def, dyadicDifference_def, dyadicExpectation_smul, dyadicExpectation_smul,
    smul_sub]

/-- `dyadicExpectation k f` is measurable, as it factors through the measurable level-`k`
dyadic index. -/
@[fun_prop]
theorem measurable_dyadicExpectation [MeasurableSpace E]
    (k : ℤ) (f : (ι → ℝ) → E) : Measurable (dyadicExpectation k f) :=
  (measurable_of_countable fun m : ι → ℤ ↦ ⨍ y in dyadicCube k m, f y ∂volume).comp
    (.of_eval fun i ↦ by
      simp only [dyadicIndex_apply]; exact Int.measurable_floor.comp (by fun_prop))

/-- `dyadicDifference k f` is measurable, as it factors through the level-`k` dyadic index. -/
@[fun_prop]
theorem measurable_dyadicDifference [MeasurableSpace E]
    (k : ℤ) (f : (ι → ℝ) → E) : Measurable (dyadicDifference k f) := by
  have h : dyadicDifference k f = (fun m : ι → ℤ ↦
      (⨍ y in dyadicCube k m, f y ∂volume) -
        (⨍ y in dyadicCube (k + 1) (fun i ↦ m i / 2), f y ∂volume)) ∘ dyadicIndex k := by
    ext x
    simp [dyadicDifference_def, dyadicExpectation_def, dyadicIndex_add_one]
  rw [h]
  exact (measurable_of_countable _).comp
    (.of_eval fun i ↦ by
      simp only [dyadicIndex_apply]; exact Int.measurable_floor.comp (by fun_prop))

end DyadicAverage

end TauCeti
