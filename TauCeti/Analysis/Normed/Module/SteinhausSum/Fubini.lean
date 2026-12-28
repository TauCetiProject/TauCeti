/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.Probability.RandomSums.Bochner

/-!
# Steinhaus moments of Bochner functions

At matching moment and spatial exponents the Steinhaus moment of a family in
Bochner Lᵖ equals the Lᵖ norm of the pointwise Steinhaus moment. This lets estimates
on representatives pass to continuous inequalities on the Banach space itself.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace TauCeti

variable {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {μ : Measure α} {p : ℝ} {n : ℕ}

/-- The Steinhaus moment in Bochner Lᵖ, computed with any representatives of the inputs. -/
theorem ofReal_steinhausMoment_Lp [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Fin n → Lp X (.ofReal p) μ) {g : Fin n → α → X} (hg : ∀ i, ⇑(f i) =ᵐ[μ] g i) :
    ENNReal.ofReal (steinhausMoment p f) =
      eLpNorm (fun x ↦ steinhausMoment p (fun i ↦ g i x)) (.ofReal p) μ := by
  let Ω := Fin n → AddCircle (1 : ℝ)
  let r (i : Fin n) (ω : Ω) := ((ω i).toCircle : ℂ)
  have hr := independentPhases_addCircle (ι := Fin n)
  have hphase : eLpNorm (fun ω ↦ ∑ i, r i ω • f i) (.ofReal p) volume =
      ENNReal.ofReal (steinhausMoment p f) := by
    simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] using
      hr.eLpNorm_sum_smul_eq_ofReal_steinhausMoment (Equiv.refl _) f p
  have hc (i) : Continuous (r i) := by unfold r; fun_prop
  rw [← hphase, eLpNorm_sum_smul_Lp_eq_eLpNorm_eLpNorm
    (a := r) (fun i ↦ (hc i).aestronglyMeasurable) ENNReal.ofReal_ne_top,
    ← eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _)]
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.mpr hg] with x hx
  simp only [hx, Function.comp_apply]
  simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.comp_id] using
    hr.eLpNorm_sum_smul_eq_ofReal_steinhausMoment (Equiv.refl _) (fun i ↦ g i x) p

end TauCeti
