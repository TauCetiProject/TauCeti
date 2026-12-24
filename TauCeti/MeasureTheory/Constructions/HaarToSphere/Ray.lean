/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Integrability along almost every ray

Let `E` be a finite-dimensional real normed space of dimension `d` with an additive Haar measure
`μ`. If `f` is integrable, then for almost every direction `u` of the unit sphere the weighted
restriction `r ↦ r ^ (d - 1) • f (r • u)` is integrable on `(0, ∞)`.

## Main results

* `MeasureTheory.Integrable.ae_toSphere_integrableOn_Ioi_pow_smul`: for an integrable function `f`,
  the weighted restriction `r ↦ r ^ (d - 1) • f (r • u)` to almost every ray is integrable on
  `(0, ∞)`.
-/

public section

open MeasureTheory Metric Set

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Nontrivial E] in
/-- On a finite-dimensional real normed space of dimension `d` with an additive Haar measure, for an
integrable function `f`, the weighted restriction `r ↦ r ^ (d - 1) • f (r • u)` to almost every ray
from the origin is integrable on `(0, ∞)`. -/
theorem _root_.MeasureTheory.Integrable.ae_toSphere_integrableOn_Ioi_pow_smul {f : E → F}
    (hf : Integrable f μ) :
    ∀ᵐ u : sphere (0 : E) 1 ∂μ.toSphere,
      IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • f (r • (u : E))) (Ioi 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ae_of_all _ fun u ↦ absurd (Subsingleton.elim (u : E) 0) (ne_zero_of_mem_unit_sphere u)
  filter_upwards [((integrable_iff_integrable_prod_toSphere f).1 hf).prod_right_ae] with u hu
  refine (integrable_fun_norm_addHaar μ).1 ((integrable_iff_integrable_prod_toSphere _).2 ?_)
  refine (hu.comp_snd μ.toSphere).congr (ae_of_all _ fun p ↦ ?_)
  simp only [norm_smul_of_mem_sphere (le_of_lt p.2.property)]

end TauCeti
