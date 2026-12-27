/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Trim.Basic

/-!
# Bochner integrals under a density on a sub-σ-algebra

Let `m` be a sub-σ-algebra, let `P` and `Q` be measures, and let `g` be a real function, almost
everywhere measurable and nonnegative `P`-almost everywhere, with
`Q s = ∫⁻ ω in s, ENNReal.ofReal (g ω) ∂P` for every `m`-measurable set `s`. For `m`-measurable
functions `f` with values in a real normed space, integrals for `Q` are then integrals of `g • f`
for `P`. Outside `m` the two measures need not be related. The corresponding statement for lower
integrals is `MeasureTheory.setLIntegral_eq_setLIntegral_mul_of_forall_setLIntegral_eq`.

## Main results

* `MeasureTheory.integrable_iff_integrable_smul_of_forall_setLIntegral_eq`: `f` is integrable for
  `Q` if and only if `g • f` is integrable for `P`.
* `MeasureTheory.setIntegral_eq_setIntegral_smul_of_forall_setLIntegral_eq`: over `m`-measurable
  sets, the integral of `f` for `Q` is the integral of `g • f` for `P`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {P Q : Measure Ω} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {g : Ω → ℝ} {f : Ω → E}

/-- Suppose that `g` is almost everywhere measurable and nonnegative for `P`, and that it is a
density of `Q` with respect to `P` on `m`. An `m`-measurable function `f` is integrable for `Q` if
and only if `g • f` is integrable for `P`. -/
theorem integrable_iff_integrable_smul_of_forall_setLIntegral_eq (hm : m ≤ mΩ)
    (hg : AEMeasurable g P) (hg0 : 0 ≤ᵐ[P] g)
    (h : ∀ s, MeasurableSet[m] s → Q s = ∫⁻ ω in s, ENNReal.ofReal (g ω) ∂P)
    (hf : StronglyMeasurable[m] f) :
    Integrable f Q ↔ Integrable (fun ω ↦ g ω • f ω) P := by
  have htrim (R : Measure Ω) : Integrable f (R.trim hm) ↔ Integrable f R :=
    ⟨integrable_of_integrable_trim hm, fun hi ↦ hi.trim hm hf⟩
  rw [← htrim Q, trim_eq_trim_withDensity_of_forall_setLIntegral_eq hm h, htrim,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hg hg0]

/-- Suppose that `g` is almost everywhere measurable and nonnegative for `P`, and that it is a
density of `Q` with respect to `P` on `m`. For an `m`-measurable function `f` and an `m`-measurable
set `A`, the integral of `f` over `A` for `Q` is the integral of `g • f` over `A` for `P`. No
integrability is assumed. -/
theorem setIntegral_eq_setIntegral_smul_of_forall_setLIntegral_eq (hm : m ≤ mΩ)
    (hg : AEMeasurable g P) (hg0 : 0 ≤ᵐ[P] g)
    (h : ∀ s, MeasurableSet[m] s → Q s = ∫⁻ ω in s, ENNReal.ofReal (g ω) ∂P)
    (hf : StronglyMeasurable[m] f) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫ ω in A, f ω ∂Q = ∫ ω in A, g ω • f ω ∂P := by
  rw [← integral_indicator (hm A hA), ← integral_indicator (hm A hA),
    integral_trim hm (hf.indicator hA), trim_eq_trim_withDensity_of_forall_setLIntegral_eq hm h,
    ← integral_trim hm (hf.indicator hA),
    TauCeti.MeasureTheory.integral_withDensity_ofReal hg hg0, Set.indicator_smul]

end MeasureTheory
