/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The Bochner integral extended to a linear map on all functions

The Bochner integral is linear on integrable functions, but need not be linear on all functions.
It takes the value `0` on every non-integrable function. Over a normed division ring,
the integral on the submodule of integrable functions extends linearly to all functions.

## Main results

* `MeasureTheory.exists_linearMap_eq_integral`: some linear map on all functions `α → E` agrees
  with the Bochner integral on integrable functions.
-/

public section

namespace MeasureTheory

/-- Some linear map on all functions `α → E` agrees with the Bochner integral with respect to `μ`
on every integrable function. Its values on non-integrable functions are not determined. -/
theorem exists_linearMap_eq_integral {α 𝕜 E : Type*} [MeasurableSpace α] (μ : Measure α)
    [NormedDivisionRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E]
    [NormSMulClass 𝕜 E] :
    ∃ L : (α → E) →ₗ[𝕜] E, ∀ f, Integrable f μ → L f = ∫ x, f x ∂μ := by
  have : SMulCommClass ℝ 𝕜 E :=
    ⟨fun r c x ↦ (map_real_smul (smulAddHom 𝕜 E c) (continuous_const.smul continuous_id) r x).symm⟩
  let S : Submodule 𝕜 (α → E) :=
    { carrier := {f | Integrable f μ}
      add_mem' := Integrable.add
      zero_mem' := integrable_zero α E μ
      smul_mem' := fun c _ hf ↦ hf.smul c }
  let I : S →ₗ[𝕜] E :=
    { toFun := fun f ↦ ∫ x, (f : α → E) x ∂μ
      map_add' := fun f g ↦ integral_add f.property g.property
      map_smul' := fun c f ↦ integral_smul c (f : α → E) }
  obtain ⟨L, hL⟩ := LinearMap.exists_extend I
  exact ⟨L, fun f hf ↦ LinearMap.congr_fun hL ⟨f, hf⟩⟩

end MeasureTheory
