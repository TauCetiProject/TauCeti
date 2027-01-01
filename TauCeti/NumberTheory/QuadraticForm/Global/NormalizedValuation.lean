/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.QuadraticForm.Global.Localization
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# The normalized valuation of a localized unit

Let `K` be a number field and `v` a finite place. The completion `K_v` is a nonarchimedean local
field, and the normalized valuation of the image `v.unitAtFinitePlace a` of `a ∈ Kˣ` in `K_v` is the
order of `a` at `v`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.toAdd_normalizedValuation_unitAtFinitePlace`: the normalized
  valuation of the image of `a` in `K_v` is the order of `a` at `v`.
* `IsDedekindDomain.HeightOneSpectrum.even_normalizedValuation_unitAtFinitePlace_iff`: it is even
  exactly when the valuation of `a` at `v` is even.

## Implementation notes

These lemmas are not in `TauCeti.NumberTheory.QuadraticForm.Global.Localization`, because that file
is also used for forms over `ℚ`. With the valuative relation on completions in scope, instance
search does not find the module structure of a localized form over `ℚ`.
-/

public section

open NumberField WithZero

namespace IsDedekindDomain.HeightOneSpectrum

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
  [Finite (𝓞 K ⧸ v.asIdeal)] (a : Kˣ)

/-- The normalized valuation of a localized unit is the order of the global element at `v`. -/
theorem toAdd_normalizedValuation_unitAtFinitePlace :
    (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace a)).toAdd =
      (v.valuation K).ord (a : K) := by
  rw [← v.toAdd_normalizedValuation_unitsMap_algebraMap]
  congr 2
  exact Units.ext (by simp)

/-- The normalized valuation of a localized unit is even exactly when the global element has even
valuation at `v`. -/
theorem even_normalizedValuation_unitAtFinitePlace_iff :
    Even (TauCeti.normalizedValuation (v.adicCompletion K) (v.unitAtFinitePlace a)).toAdd ↔
      Even (log (v.valuation K (a : K))) := by
  rw [toAdd_normalizedValuation_unitAtFinitePlace, Valuation.ord_def, even_neg]

end IsDedekindDomain.HeightOneSpectrum
