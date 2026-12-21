/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Dyadic conditional expectations and martingale differences

On `ℝⁿ = ι → ℝ` with Lebesgue measure, the **level-`k` dyadic average** of `f : (ι → ℝ) → E` is

`dyadicExpectation k f x = ⨍ y in dyadicCube k (dyadicIndex k x), f y ∂volume`,

and the **level-`k` dyadic martingale difference** is

`dyadicDifference k f x = dyadicExpectation k f x - dyadicExpectation (k + 1) f x`.

This file provides the foundational definitions and basic algebraic, norm, and measurability
properties of `dyadicExpectation` and `dyadicDifference`, in preparation for dyadic
orthogonality, Carleson packing, and adapted square function bounds.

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

theorem dyadicExpectation_neg (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicExpectation k (fun y ↦ -f y) x = -dyadicExpectation k f x := by
  rw [dyadicExpectation_def, dyadicExpectation_def, setAverage_eq, setAverage_eq, integral_neg,
    smul_neg]

theorem dyadicExpectation_add {k : ℤ} {f g : (ι → ℝ) → E} {x : ι → ℝ}
    (hf : IntegrableOn f (dyadicCube k (dyadicIndex k x)))
    (hg : IntegrableOn g (dyadicCube k (dyadicIndex k x))) :
    dyadicExpectation k (fun y ↦ f y + g y) x =
      dyadicExpectation k f x + dyadicExpectation k g x := by
  rw [dyadicExpectation_def, dyadicExpectation_def, dyadicExpectation_def, setAverage_eq,
    setAverage_eq, setAverage_eq, integral_add hf hg, smul_add]

theorem dyadicExpectation_sub {k : ℤ} {f g : (ι → ℝ) → E} {x : ι → ℝ}
    (hf : IntegrableOn f (dyadicCube k (dyadicIndex k x)))
    (hg : IntegrableOn g (dyadicCube k (dyadicIndex k x))) :
    dyadicExpectation k (fun y ↦ f y - g y) x =
      dyadicExpectation k f x - dyadicExpectation k g x := by
  rw [dyadicExpectation_def, dyadicExpectation_def, dyadicExpectation_def, setAverage_eq,
    setAverage_eq, setAverage_eq, integral_sub hf hg, smul_sub]

/-- `dyadicExpectation k` commutes with scalar multiplication by a division ring acting
continuously on `E`. -/
theorem dyadicExpectation_smul {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicExpectation k (fun y ↦ c • f y) x = c • dyadicExpectation k f x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [dyadicExpectation_def]
  · let L : E ≃L[ℝ] E :=
      { toFun := (c • ·)
        invFun := (c⁻¹ • ·)
        left_inv := inv_smul_smul₀ hc
        right_inv := smul_inv_smul₀ hc
        map_add' := smul_add c
        map_smul' := fun r v ↦
          map_real_smul (DistribSMul.toAddMonoidHom E c) (continuous_const_smul c) r v
        continuous_toFun := continuous_const_smul c
        continuous_invFun := continuous_const_smul c⁻¹ }
    rw [dyadicExpectation_def, dyadicExpectation_def, setAverage_eq, setAverage_eq]
    exact (congrArg ((volume.real (dyadicCube k (dyadicIndex k x)))⁻¹ • ·)
      (L.integral_comp_comm (μ := volume.restrict (dyadicCube k (dyadicIndex k x))) f)).trans
      (L.map_smul _ _).symm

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

/-- On any dyadic cube `dyadicCube k m`, `dyadicDifference k f` is the constant difference
between the Bochner average of `f` on `dyadicCube k m` and on its level-`(k + 1)` parent
`dyadicCube (k + 1) (fun i ↦ m i / 2)`. -/
theorem dyadicDifference_eq_setAverage_sub {k : ℤ} {m : ι → ℤ} {x : ι → ℝ}
    (hx : x ∈ dyadicCube k m) (f : (ι → ℝ) → E) :
    dyadicDifference k f x =
      (⨍ y in dyadicCube k m, f y ∂volume) -
        ⨍ y in dyadicCube (k + 1) (fun i ↦ m i / 2), f y ∂volume := by
  rw [dyadicDifference_def, dyadicExpectation_eq_setAverage hx,
    dyadicExpectation_eq_setAverage (mem_dyadicCube.2 <| by
      rw [dyadicIndex_add_one, mem_dyadicCube.1 hx])]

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

theorem dyadicDifference_neg (k : ℤ) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k (fun y ↦ -f y) x = -dyadicDifference k f x := by
  rw [dyadicDifference_def, dyadicDifference_def, dyadicExpectation_neg, dyadicExpectation_neg,
    neg_sub_neg, neg_sub]

/-- `dyadicDifference k` is additive at `x` when both summands are integrable on the
level-`(k + 1)` dyadic cube containing `x`. -/
theorem dyadicDifference_add {k : ℤ} {f g : (ι → ℝ) → E} {x : ι → ℝ}
    (hf : IntegrableOn f (dyadicCube (k + 1) (dyadicIndex (k + 1) x)))
    (hg : IntegrableOn g (dyadicCube (k + 1) (dyadicIndex (k + 1) x))) :
    dyadicDifference k (fun y ↦ f y + g y) x =
      dyadicDifference k f x + dyadicDifference k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [dyadicDifference_def, dyadicDifference_def, dyadicDifference_def,
    dyadicExpectation_add (hf.mono_set hsub) (hg.mono_set hsub),
    dyadicExpectation_add hf hg, add_sub_add_comm]

/-- `dyadicDifference k` preserves differences at `x` when both functions are integrable on
the level-`(k + 1)` dyadic cube containing `x`. -/
theorem dyadicDifference_sub {k : ℤ} {f g : (ι → ℝ) → E} {x : ι → ℝ}
    (hf : IntegrableOn f (dyadicCube (k + 1) (dyadicIndex (k + 1) x)))
    (hg : IntegrableOn g (dyadicCube (k + 1) (dyadicIndex (k + 1) x))) :
    dyadicDifference k (fun y ↦ f y - g y) x =
      dyadicDifference k f x - dyadicDifference k g x := by
  have hsub := dyadicCube_subset_dyadicCube ((lt_add_one k).le) (mem_dyadicCube_dyadicIndex k x)
  rw [dyadicDifference_def, dyadicDifference_def, dyadicDifference_def,
    dyadicExpectation_sub (hf.mono_set hsub) (hg.mono_set hsub),
    dyadicExpectation_sub hf hg, sub_sub_sub_comm]

theorem dyadicDifference_smul {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (k : ℤ) (c : 𝕜) (f : (ι → ℝ) → E) (x : ι → ℝ) :
    dyadicDifference k (fun y ↦ c • f y) x = c • dyadicDifference k f x := by
  rw [dyadicDifference_def, dyadicDifference_def, dyadicExpectation_smul, dyadicExpectation_smul,
    smul_sub]

/-- `dyadicExpectation k f` is measurable, as it factors through the measurable level-`k`
dyadic index. -/
@[fun_prop]
theorem measurable_dyadicExpectation [MeasurableSpace E]
    (k : ℤ) (f : (ι → ℝ) → E) : Measurable (dyadicExpectation k f) :=
  (measurable_of_countable fun m : ι → ℤ ↦ ⨍ y in dyadicCube k m, f y ∂volume).comp
    (measurable_dyadicIndex k)

/-- `dyadicDifference k f` is measurable, as it factors through the level-`k` dyadic index. -/
@[fun_prop]
theorem measurable_dyadicDifference [MeasurableSpace E]
    (k : ℤ) (f : (ι → ℝ) → E) : Measurable (dyadicDifference k f) := by
  have h : dyadicDifference k f = (fun m : ι → ℤ ↦
      (⨍ y in dyadicCube k m, f y ∂volume) -
        ⨍ y in dyadicCube (k + 1) (fun i ↦ m i / 2), f y ∂volume) ∘ dyadicIndex k := by
    ext x
    exact dyadicDifference_eq_setAverage_sub (mem_dyadicCube_dyadicIndex k x) f
  rw [h]
  exact (measurable_of_countable _).comp (measurable_dyadicIndex k)

end DyadicAverage

end TauCeti
