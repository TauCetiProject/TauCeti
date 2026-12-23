/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Transport to a smaller measure in Lᵖ

`MeasureTheory.Lp.ofMeasureLE` specializes Mathlib's transport to domination with constant one.
It is contractive, preserves representatives and respects identity and composition of
measure inequalities.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} {m : MeasurableSpace α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ ν ρ : Measure α}

/-- Transport an Lᵖ class to a smaller measure. -/
noncomputable def ofMeasureLE (h : μ ≤ ν) : Lp E p ν →L[ℝ] Lp E p μ :=
  LpToLpOfMeasureLeSMul ENNReal.one_ne_top (h.trans_eq (one_smul _ _).symm)

/-- Transport is Mathlib's bounded change of measure with domination constant one. -/
theorem ofMeasureLE_def (h : μ ≤ ν) :
    ofMeasureLE (E := E) (p := p) h =
      LpToLpOfMeasureLeSMul ENNReal.one_ne_top (h.trans_eq (one_smul _ _).symm) := (rfl)

/-- Transport keeps the same representative almost everywhere for the smaller measure. -/
theorem coeFn_ofMeasureLE (h : μ ≤ ν) (f : Lp E p ν) : ofMeasureLE h f =ᵐ[μ] f :=
  coeFn_LpToLpOfMeasureLeSMul _ _ f

/-- Transport commutes with forming the class of an Lᵖ function. -/
@[simp]
theorem ofMeasureLE_toLp (h : μ ≤ ν) {f : α → E} (hf : MemLp f p ν) :
    ofMeasureLE h (hf.toLp f) = (hf.mono_measure h).toLp f := by
  apply Lp.ext
  exact (coeFn_ofMeasureLE h _).trans <|
    (hf.coeFn_toLp.filter_mono (ae_mono h)).trans (hf.mono_measure h).coeFn_toLp.symm

/-- Transport to a smaller measure has operator norm at most one. -/
theorem norm_ofMeasureLE_le (h : μ ≤ ν) : ‖ofMeasureLE (E := E) (p := p) h‖ ≤ 1 := by
  rw [ofMeasureLE_def]
  exact (norm_LpToLpOfMeasureLeSMul_le _ _).trans (by simp)

/-- Passing to a smaller measure cannot increase the Lᵖ norm. -/
theorem norm_ofMeasureLE_apply_le (h : μ ≤ ν) (f : Lp E p ν) :
    ‖ofMeasureLE h f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using (ofMeasureLE h).le_of_opNorm_le (norm_ofMeasureLE_le h) f

/-- Transport along a reflexive inequality is the identity. -/
@[simp]
theorem ofMeasureLE_refl :
    ofMeasureLE (le_refl ν) = ContinuousLinearMap.id ℝ (Lp E p ν) := by
  ext1 f
  exact Lp.ext (coeFn_ofMeasureLE _ f)

/-- Transport along successive inequalities agrees with transport along their composite. -/
@[simp]
theorem ofMeasureLE_ofMeasureLE (h : μ ≤ ν) (k : ρ ≤ μ) (f : Lp E p ν) :
    ofMeasureLE k (ofMeasureLE h f) = ofMeasureLE (k.trans h) f := by
  apply Lp.ext
  exact (coeFn_ofMeasureLE k _).trans <|
    ((coeFn_ofMeasureLE h f).filter_mono (ae_mono k)).trans (coeFn_ofMeasureLE _ f).symm

end MeasureTheory.Lp
