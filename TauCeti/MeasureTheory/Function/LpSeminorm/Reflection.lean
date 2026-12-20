/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Algebra.Module.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Deleting a summand by reflection

If a measure-preserving map fixes `f` and negates `g` almost everywhere, averaging `f + g`
with its composition by that map recovers `f`. The triangle inequality therefore gives
`eLpNorm f p μ ≤ eLpNorm (f + g) p μ` for every `1 ≤ p`, including infinity.
This applies to deleting an independent symmetric component from a Gaussian sum.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- Deleting a summand that changes sign under a measure-preserving symmetry cannot increase
an `Lᵖ` seminorm, for `1 ≤ p`, if the retained summand is fixed by that symmetry almost
everywhere. Neither summand needs to be measurable. -/
theorem eLpNorm_le_eLpNorm_add_of_measurePreserving {α E : Type*} [MeasurableSpace α]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {p : ℝ≥0∞}
    {f g : α → E} {τ : α → α} (hp : 1 ≤ p) (hτ : MeasurePreserving τ μ μ)
    (hf : f ∘ τ =ᵐ[μ] f) (hg : g ∘ τ =ᵐ[μ] -g) :
    eLpNorm f p μ ≤ eLpNorm (f + g) p μ := by
  by_cases hfg : AEStronglyMeasurable (f + g) μ
  · have hreflect := eLpNorm_comp_measurePreserving hfg hτ (p := p)
    have hsum : f =ᵐ[μ] (2⁻¹ : ℝ) • ((f + g) + (f + g) ∘ τ) := by
      filter_upwards [hf, hg] with a ha hb
      simp only [Function.comp_apply, Pi.neg_apply] at ha hb
      simp only [Pi.smul_apply, Pi.add_apply, Function.comp_apply, ha, hb,
        add_add_add_comm, add_neg_cancel, add_zero, inv_two_smul_add_self]
    rw [eLpNorm_congr_ae hsum, eLpNorm_const_smul']
    calc
      _ ≤ ‖(2⁻¹ : ℝ)‖ₑ *
          (eLpNorm (f + g) p μ + eLpNorm ((f + g) ∘ τ) p μ) := by
        gcongr
        exact eLpNorm_add_le hp
      _ = _ := by
        rw [hreflect, ← two_mul, ← mul_assoc, ← ofReal_norm, Real.norm_eq_abs,
          ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
        norm_num
  · rw [eLpNorm_of_not_aestronglyMeasurable hfg]
    exact le_top

end TauCeti
