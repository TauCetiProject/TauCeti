/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Group.Height
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Checks for heights with an integrable negative power

* On a finite-dimensional real vector space `E`, written multiplicatively, `1 + ‖x‖` is a height
  with an integrable negative power for every Haar measure. So the condition holds on groups which
  are not compact.
* The constant height `1` has an integrable negative power only for finite measures. So the
  condition fails for the constant height and the Haar measure of a noncompact group.
-/

public section

open MeasureTheory Measure Module

namespace TauCeti.Examples.GroupHeight

variable (E : Type*) [NormedAddCommGroup E]

/-- The height `1 + ‖x‖` on the additive group of a normed space. -/
noncomputable def oneAddNorm : GroupHeight (Multiplicative E) where
  toFun x := 1 + ‖x.toAdd‖
  continuous' := by fun_prop
  one_le' x := le_add_of_nonneg_right (norm_nonneg _)
  exists_mul_le' := ⟨1, fun x y ↦ by
    rw [toAdd_mul]
    nlinarith [norm_add_le x.toAdd y.toAdd, norm_nonneg x.toAdd, norm_nonneg y.toAdd]⟩
  exists_inv_le' := ⟨1, 1, fun x ↦ by simp⟩

theorem oneAddNorm_ofAdd (x : E) : oneAddNorm E (.ofAdd x) = 1 + ‖x‖ :=
  (rfl)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The height `1 + ‖x‖` has an integrable negative power for every Haar measure. -/
theorem hasIntegrablePower_oneAddNorm (μ : Measure E) [μ.IsAddHaarMeasure] :
    (oneAddNorm E).HasIntegrablePower (μ.map Multiplicative.ofAdd) := by
  refine GroupHeight.hasIntegrablePower_iff_exists_rpow.2 ⟨finrank ℝ E + 1, ?_⟩
  refine (integrable_map_measure ((oneAddNorm E).continuous.measurable.pow_const
    _).aestronglyMeasurable measurable_ofAdd.aemeasurable).2 ?_
  exact (integrable_one_add_norm (μ := μ) (lt_add_one (finrank ℝ E : ℝ))).congr
    (.of_forall fun x ↦ by simp only [Function.comp_apply, oneAddNorm_ofAdd])

/-- The constant height `1`. -/
def one (G : Type*) [TopologicalSpace G] [Group G] : GroupHeight G where
  toFun _ := 1
  continuous' := continuous_const
  one_le' _ := le_rfl
  exists_mul_le' := ⟨1, by simp⟩
  exists_inv_le' := ⟨1, 1, by simp⟩

/-- The constant height has an integrable negative power only for finite measures. -/
theorem hasIntegrablePower_one_iff {G : Type*} [TopologicalSpace G] [Group G] [MeasurableSpace G]
    {μ : Measure G} : (one G).HasIntegrablePower μ ↔ IsFiniteMeasure μ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ .of_isFiniteMeasure⟩
  obtain ⟨N, hN⟩ := GroupHeight.hasIntegrablePower_def.1 h
  have hN' : Integrable (fun _ : G ↦ (1 : ℝ)) μ :=
    hN.congr (.of_forall fun x ↦ by
      have hx : one G x = 1 := rfl
      simp only [hx, one_pow, inv_one])
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 hN'

end TauCeti.Examples.GroupHeight
