/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Almost-everywhere statements along the real coordinates of the plane

The identification `Complex.equivRealProdCLM : ℂ ≃ ℝ × ℝ`, `s + i t ↦ (s, t)`, preserves Lebesgue
measure. So an almost-everywhere statement on a measurable set `S ⊆ ℝ × ℝ` holds almost everywhere
on its preimage `equivRealProdCLM ⁻¹' S ⊆ ℂ`, read through `equivRealProdCLM`
(`Complex.ae_restrict_preimage_equivRealProdCLM`). Finitely many points form a null set, so almost
every point of `ℝ × ℝ`, read in `ℂ`, avoids finitely many given points
(`Complex.ae_forall_equivRealProdCLM_symm_ne`).
-/

public section

open MeasureTheory

namespace Complex

/-- An almost-everywhere statement on a measurable set `S ⊆ ℝ × ℝ` holds almost everywhere on the
preimage of `S` in `ℂ`, read through the measure-preserving map `z ↦ (re z, im z)`. -/
theorem ae_restrict_preimage_equivRealProdCLM {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {P : ℝ × ℝ → Prop} (h : ∀ᵐ z ∂volume.restrict S, P z) :
    ∀ᵐ z ∂volume.restrict (equivRealProdCLM ⁻¹' S), P (equivRealProdCLM z) :=
  ((coe_measurableEquivRealProd_eq_equivRealProdCLM ▸
    volume_preserving_equiv_real_prod).restrict_preimage hS).quasiMeasurePreserving.ae h

/-- Almost every point of `ℝ × ℝ`, read in `ℂ` through `equivRealProdCLM`, avoids finitely many
given points `c i`: the plane minus finitely many points has full measure. -/
theorem ae_forall_equivRealProdCLM_symm_ne {ι : Type*} [Finite ι] (c : ι → ℂ) :
    ∀ᵐ z : ℝ × ℝ, ∀ i, equivRealProdCLM.symm z ≠ c i := by
  refine measure_mono_null (t := Set.range fun i ↦ equivRealProdCLM (c i)) (fun z hz ↦ ?_) ?_
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    exact ⟨i, by beta_reduce; rw [← not_not.1 hi, ContinuousLinearEquiv.apply_symm_apply]⟩
  · rw [Measure.volume_eq_prod]
    exact (Set.finite_range _).measure_zero _

end Complex
