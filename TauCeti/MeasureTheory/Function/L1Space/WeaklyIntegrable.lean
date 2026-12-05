/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Weak integrability

A function `f : S → X` into a normed space is weakly integrable (`TauCeti.WeaklyIntegrable`) if
`s ↦ x' (f s)` is integrable for every continuous linear functional `x'` on `X`. No measurability
of `f` itself is required. Bochner-integrable functions are weakly integrable
(`MeasureTheory.Integrable.weaklyIntegrable`), and weak integrability is preserved by sums,
scalar multiples, multiplication by essentially bounded scalar functions,
almost-everywhere equality, restriction of the measure and bounded linear maps.

The weak, Dunford and weak-star set integrals of weakly integrable functions are developed in
`TauCeti.MeasureTheory.Integral.WeakIntegral`.

## Attribution

The predicate and its basic API continue
[Tau Ceti PR #46825](https://github.com/TauCetiProject/TauCeti/pull/46825) by elorist.

## References

* N. Dunford, J. T. Schwartz, *Linear Operators, Part I*, Interscience, 1958, §III.3.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, §1.2.c.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {𝕜 X W S : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  {mS : MeasurableSpace S} {μ : Measure S}

variable (𝕜) in
/-- A function `f : S → X` is weakly integrable if `s ↦ x' (f s)` is integrable for every
continuous linear functional `x'` on `X`. No measurability of `f` itself is required. -/
def WeaklyIntegrable (f : S → X) (μ : Measure S) : Prop :=
  ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ

variable {f g : S → X}

/-- Weak integrability unfolds to integrability of every scalar test. -/
theorem weaklyIntegrable_iff :
    WeaklyIntegrable 𝕜 f μ ↔ ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ :=
  Iff.rfl

/-- Every scalar test of a weakly integrable function is integrable. -/
theorem WeaklyIntegrable.integrable_apply (hf : WeaklyIntegrable 𝕜 f μ) (x' : StrongDual 𝕜 X) :
    Integrable (fun s ↦ x' (f s)) μ :=
  hf x'

/-- A Bochner-integrable function is weakly integrable. -/
theorem _root_.MeasureTheory.Integrable.weaklyIntegrable (hf : Integrable f μ) :
    WeaklyIntegrable 𝕜 f μ :=
  fun x' ↦ x'.integrable_comp hf

/-- The zero function is weakly integrable. -/
@[simp]
theorem weaklyIntegrable_zero : WeaklyIntegrable 𝕜 (0 : S → X) μ :=
  integrable_zero S X μ |>.weaklyIntegrable

/-- Weak integrability is invariant under almost-everywhere equality. -/
theorem WeaklyIntegrable.congr (hf : WeaklyIntegrable 𝕜 f μ) (hfg : f =ᵐ[μ] g) :
    WeaklyIntegrable 𝕜 g μ :=
  fun x' ↦ (hf x').congr (hfg.mono fun s hs ↦ by simp only [hs])

/-- A sum of weakly integrable functions is weakly integrable. -/
theorem WeaklyIntegrable.add (hf : WeaklyIntegrable 𝕜 f μ) (hg : WeaklyIntegrable 𝕜 g μ) :
    WeaklyIntegrable 𝕜 (f + g) μ :=
  fun x' ↦ by
    simp only [Pi.add_apply, map_add]
    exact (hf x').add (hg x')

/-- A scalar multiple of a weakly integrable function is weakly integrable. -/
theorem WeaklyIntegrable.const_smul (hf : WeaklyIntegrable 𝕜 f μ) (c : 𝕜) :
    WeaklyIntegrable 𝕜 (c • f) μ :=
  fun x' ↦ by simpa using (hf x').const_mul c

/-- Multiplying a weakly integrable function by an essentially bounded scalar function keeps it
weakly integrable. -/
theorem WeaklyIntegrable.smul_of_top_right (hf : WeaklyIntegrable 𝕜 f μ) {φ : S → 𝕜}
    (hφ : MemLp φ ∞ μ) : WeaklyIntegrable 𝕜 (φ • f) μ :=
  fun x' ↦ by
    simp only [Pi.smul_apply', map_smul, smul_eq_mul]
    exact (hf x').mul_of_top_right hφ

/-- A weakly integrable function is weakly integrable for every restriction of the measure. -/
theorem WeaklyIntegrable.restrict (hf : WeaklyIntegrable 𝕜 f μ) (A : Set S) :
    WeaklyIntegrable 𝕜 f (μ.restrict A) :=
  fun x' ↦ (hf x').restrict

/-- The image of a weakly integrable function under a bounded linear map is weakly integrable. -/
theorem _root_.ContinuousLinearMap.weaklyIntegrable_comp (T : X →L[𝕜] W)
    (hf : WeaklyIntegrable 𝕜 f μ) : WeaklyIntegrable 𝕜 (T ∘ f) μ :=
  fun w' ↦ by simpa using hf (w'.comp T)

end TauCeti
