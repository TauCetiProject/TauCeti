/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Measure.Map.Basic

/-!
# Weighted change of variables along a map that is a measurable embedding on a set

Mathlib's `MeasurableEmbedding.lintegral_map`, `MeasurableEmbedding.integrable_map_iff` and
`MeasurableEmbedding.integral_map` change variables along a measurable embedding without asking
the integrand to be measurable. A parametrization such as polar coordinates is a measurable
embedding only on a measurable set `s`, not everywhere, and it comes with a real weight `g`, the
Jacobian. This file gives the three statements in that setting: for a map `φ` whose restriction to
`s` is a measurable embedding, they compute integrals against the image under `φ` of the measure
`μ.restrict s` with density `ENNReal.ofReal ∘ g`. The values of `φ` and `g` outside `s` do not
matter, and the integrand is arbitrary.

## Main results

* `MeasureTheory.Measure.map_restrict_eq_map_comap_domRestrict`: the image of `μ.restrict s` under
  any map `φ` is the image, under the restriction of `φ` to `s`, of the measure that `μ` induces
  on the subtype `s`.
* `MeasurableEmbedding.lintegral_map_withDensity_restrict`,
  `MeasurableEmbedding.integrable_map_withDensity_restrict_iff`,
  `MeasurableEmbedding.integral_map_withDensity_restrict`: the weighted change of variables for
  lower integrals, integrability and Bochner integrals. The last two ask for `0 ≤ g` on `s`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {s : Set α} {φ : α → β}

/-- The image of `μ.restrict s` under a map `φ`, for a measurable set `s`, is the image, under the
restriction of `φ` to `s`, of the measure that `μ` induces on the subtype `s`. The map `φ` need not
be measurable: if it is not almost everywhere measurable on `s`, both sides are the default value
of `Measure.map`. -/
theorem MeasureTheory.Measure.map_restrict_eq_map_comap_domRestrict (μ : Measure α)
    (hs : MeasurableSet s) (φ : α → β) :
    (μ.restrict s).map φ = (μ.comap Subtype.val).map (s.domRestrict φ) := by
  by_cases hφ : AEMeasurable φ (μ.restrict s)
  · rw [← map_comap_subtypeVal hs] at hφ ⊢
    rw [AEMeasurable.map_map_of_aemeasurable hφ measurable_subtypeVal.aemeasurable, domRestrict_eq]
  · exact Measure.map_eq_map_of_not_aemeasurable hφ
      fun h ↦ hφ ((aemeasurable_restrict_iff_comap_subtype hs).2 h)

namespace MeasurableEmbedding

variable {μ : Measure α} {g : α → ℝ}

/-- **Weighted change of variables on a set**, for lower integrals: let `φ` be a measurable
embedding on the measurable set `s`. The lower integral of any function `f`, measurable or not,
against the image under `φ` of `μ.restrict s` with density `ENNReal.ofReal ∘ g` is the lower
integral over `s` of `ENNReal.ofReal (g x) * f (φ x)`. -/
theorem lintegral_map_withDensity_restrict (hφ : MeasurableEmbedding (s.domRestrict φ))
    (hs : MeasurableSet s) (hg : AEMeasurable g (μ.restrict s)) (f : β → ℝ≥0∞) :
    ∫⁻ y, f y ∂((μ.restrict s).withDensity fun x ↦ ENNReal.ofReal (g x)).map φ =
      ∫⁻ x in s, ENNReal.ofReal (g x) * f (φ x) ∂μ := by
  rw [← restrict_withDensity hs, Measure.map_restrict_eq_map_comap_domRestrict _ hs,
    hφ.lintegral_map]
  simp only [domRestrict_apply]
  rw [lintegral_subtype_comap hs fun x ↦ f (φ x),
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ μ hg.ennreal_ofReal _ hs
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weighted change of variables on a set**, for integrability: let `φ` be a measurable embedding
on the measurable set `s`, and let `g` be nonnegative on `s`. A function `f` is integrable against
the image under `φ` of `μ.restrict s` with density `ENNReal.ofReal ∘ g` exactly when `g • (f ∘ φ)`
is integrable on `s`. -/
theorem integrable_map_withDensity_restrict_iff (hφ : MeasurableEmbedding (s.domRestrict φ))
    (hs : MeasurableSet s) (hg : AEMeasurable g (μ.restrict s)) (hg0 : ∀ x ∈ s, 0 ≤ g x)
    {f : β → E} :
    Integrable f (((μ.restrict s).withDensity fun x ↦ ENNReal.ofReal (g x)).map φ) ↔
      IntegrableOn (fun x ↦ g x • f (φ x)) s μ := by
  rw [← restrict_withDensity hs, Measure.map_restrict_eq_map_comap_domRestrict _ hs,
    hφ.integrable_map_iff]
  simp only [Function.comp_def, domRestrict_apply]
  rw [← Function.comp_def (fun x ↦ f (φ x)) Subtype.val, ← integrableOn_iff_comap_subtypeVal hs,
    IntegrableOn, restrict_withDensity hs, integrable_withDensity_iff_integrable_smul₀'
      hg.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integrableOn_congr_fun (fun x hx ↦ by simp only [ENNReal.toReal_ofReal (hg0 x hx)]) hs

/-- **Weighted change of variables on a set**, for Bochner integrals: let `φ` be a measurable
embedding on the measurable set `s`, and let `g` be nonnegative on `s`. The integral of any function
`f`, integrable or not, against the image under `φ` of `μ.restrict s` with density
`ENNReal.ofReal ∘ g` is the integral over `s` of `g x • f (φ x)`. -/
theorem integral_map_withDensity_restrict (hφ : MeasurableEmbedding (s.domRestrict φ))
    (hs : MeasurableSet s) (hg : AEMeasurable g (μ.restrict s)) (hg0 : ∀ x ∈ s, 0 ≤ g x)
    (f : β → E) :
    ∫ y, f y ∂((μ.restrict s).withDensity fun x ↦ ENNReal.ofReal (g x)).map φ =
      ∫ x in s, g x • f (φ x) ∂μ := by
  rw [← restrict_withDensity hs, Measure.map_restrict_eq_map_comap_domRestrict _ hs,
    hφ.integral_map]
  simp only [domRestrict_apply]
  rw [integral_subtype_comap hs fun x ↦ f (φ x),
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hg.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ hs]
  exact setIntegral_congr_fun hs fun x hx ↦ by simp only [ENNReal.toReal_ofReal (hg0 x hx)]

end MeasurableEmbedding
