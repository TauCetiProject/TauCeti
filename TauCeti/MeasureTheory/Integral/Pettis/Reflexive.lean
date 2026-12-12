/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Bochner.PointwiseOperator
public import TauCeti.MeasureTheory.Integral.Pettis.Basic

/-!
# Weakly integrable functions with values in a reflexive space are Pettis integrable

Let `X` be a normed space over `𝕜`, for instance `ℝ` or `ℂ`, and let `f : S → X` be *weakly
integrable* (`TauCeti.WeaklyIntegrable`): every scalar test `s ↦ x' (f s)`, for `x'` in the dual
`X⋆`, is integrable. For each set `A`, the scalar integrals `x' ↦ ∫ s in A, x' (f s) ∂μ` form a
linear functional on `X⋆`. By Dunford's lemma this functional is bounded, so it lies in the bidual
`X⋆⋆`: the scalar-evaluation map `x' ↦ [x' ∘ f]` from `X⋆` to `L¹(μ)` is bounded by the closed
graph theorem, and integration is a bounded functional on `L¹(μ)`
(`ContinuousLinearMap.exists_apply_eq_integral`). This bidual element is the Dunford integral of
`f` over `A`, and `f` is Pettis integrable (`TauCeti.PettisIntegrable`) when, for every measurable
`A`, it is represented by a vector of `X`.

When `X` is reflexive, that is, when the canonical embedding `X → X⋆⋆` is onto, every element of
the bidual is represented by a vector. Hence a weakly integrable function with values in a
reflexive space has a weak integral in `X`
(`TauCeti.exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual`), also
for complete scalar fields other than `ℝ` and `ℂ`. Applied to each restriction of the measure, this
shows that over `ℝ` or `ℂ` every weakly integrable function with values in a reflexive space is
Pettis integrable (`TauCeti.pettisIntegrable_of_surjective_inclusionInDoubleDual`). No
measurability of `f` and no σ-finiteness of `μ` is required.

Reflexivity cannot be dropped: without it the Dunford integral can lie outside `X`. For instance,
for `X = c₀`, Lebesgue measure on `[0, 1]` and `f t = (n 𝟙_{(0, 1/n)}(t))ₙ`, every scalar test is
integrable, but the Dunford integral over `[0, 1]` is the constant sequence `(1, 1, …)`, which
is not in `c₀`.

## Main results

* `TauCeti.exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual`: a
  weakly integrable function into a reflexive space has a weak integral in `X`.
* `TauCeti.pettisIntegrable_of_surjective_inclusionInDoubleDual`: over `ℝ` or `ℂ`, a weakly
  integrable function into a reflexive space is Pettis integrable.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter II, §3 (Dunford's lemma and the Pettis integral).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §1.2.c.
-/

public section

open MeasureTheory NormedSpace

namespace TauCeti

section NontriviallyNormedField

variable {𝕜 S X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedSpace ℝ 𝕜]
  [SMulCommClass ℝ 𝕜 𝕜] {mS : MeasurableSpace S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Weak integrals in reflexive spaces.** If `X` is reflexive, every weakly integrable function
`f : S → X` has a weak integral in `X`: a vector `x` with `x' x = ∫ s, x' (f s) ∂μ` for every
`x' ∈ X⋆`. The measure is arbitrary and `f` need not be measurable. -/
theorem exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual
    {μ : Measure S} (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) {f : S → X}
    (hf : WeaklyIntegrable 𝕜 f μ) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, x' (f s) ∂μ := by
  -- Dunford's lemma: `x' ↦ ∫ s, x' (f s) ∂μ` is a bounded functional on `X⋆`, which reflexivity
  -- represents by a vector of `X`.
  obtain ⟨A, hA⟩ := ContinuousLinearMap.exists_apply_eq_integral
    (F := fun s ↦ inclusionInDoubleDual 𝕜 X (f s)) fun x' ↦ by
      simpa only [dual_def] using hf.integrable_apply x'
  obtain ⟨x, rfl⟩ := hX A
  exact ⟨x, fun x' ↦ by simpa only [dual_def] using hA x'⟩

end NontriviallyNormedField

section RCLike

variable {𝕜 S X : Type*} [RCLike 𝕜] {mS : MeasurableSpace S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Pettis integrability in reflexive spaces.** If `X` is a reflexive normed space over `ℝ` or
`ℂ`, every weakly integrable function `f : S → X` is Pettis integrable. The measure is arbitrary
and `f` need not be measurable. -/
theorem pettisIntegrable_of_surjective_inclusionInDoubleDual {μ : Measure S}
    (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) {f : S → X}
    (hf : WeaklyIntegrable 𝕜 f μ) : PettisIntegrable 𝕜 f μ :=
  pettisIntegrable_iff.2 ⟨hf, fun A _ ↦
    exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual hX
      (hf.restrict A)⟩

end RCLike

end TauCeti
