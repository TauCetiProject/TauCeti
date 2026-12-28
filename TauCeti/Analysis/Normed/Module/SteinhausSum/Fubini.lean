/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.SteinhausSum.Lp
import TauCeti.Probability.RandomSums.Bochner
import TauCeti.Probability.RandomSums.CoefficientLaw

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
  rw [← Measure.lawNorm_phaseLaw, Measure.lawNorm_Lp_eq_eLpNorm_lawNorm ENNReal.ofReal_ne_top,
    ← eLpNorm_ofReal _ (.of_forall fun _ ↦ steinhausMoment_nonneg _)]
  apply eLpNorm_congr_ae
  filter_upwards [ae_all_iff.mpr hg] with x hx
  simp only [hx, Measure.lawNorm_phaseLaw, Function.comp_apply]

end TauCeti
