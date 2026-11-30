/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.ScalarEvaluation
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weakly integrable functions with values in a reflexive space are Pettis integrable

Let `X` be a normed space over `𝕜`, for instance `ℝ` or `ℂ`, and let `f : S → X` be *weakly
integrable*: every scalar test `s ↦ x' (f s)`, for `x'` in the dual `X⋆`, is integrable. For each
set `A`, the scalar integrals `x' ↦ ∫ s in A, x' (f s) ∂μ` form a linear functional on `X⋆`. By
Dunford's lemma this functional is bounded, so it lies in the bidual `X⋆⋆`: the scalar-evaluation
map `x' ↦ [x' ∘ f]` from `X⋆` to `L¹(μ)` is bounded by the closed graph theorem
(`TauCeti.scalarEvalLp`), and integration is a bounded functional on `L¹(μ)`. This bidual element
is the Dunford integral of `f` over `A`, and `f` is Pettis integrable when, for every measurable
`A`, it is represented by a vector of `X`.

When `X` is reflexive, that is, when the canonical embedding `X → X⋆⋆` is onto, every element of
the bidual is represented by a vector. Hence every weakly integrable function with values in a
reflexive space is Pettis integrable: for every set `A` there is `x ∈ X` with
`x' x = ∫ s in A, x' (f s) ∂μ` for all `x' ∈ X⋆`
(`TauCeti.exists_forall_strongDual_apply_eq_setIntegral_of_surjective_inclusionInDoubleDual`).
No measurability of `f` or of `A`, and no σ-finiteness of `μ`, is required. Over `ℝ` or `ℂ` the
vector is unique, because by the Hahn–Banach theorem the dual separates the points of `X`
(`SeparatingDual.eq_iff_forall_dual_eq`).

Reflexivity cannot be dropped: without it the Dunford integral can lie outside `X`. For instance,
for `X = c₀`, Lebesgue measure on `[0, 1]` and `f t = (n 𝟙_{(0, 1/n)}(t))ₙ`, every scalar test is
integrable, but the Dunford integral over `[0, 1]` is the constant sequence `(1, 1, …)`, which
is not in `c₀`.

## Main results

* `TauCeti.exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual`: a
  weakly integrable function into a reflexive space has a weak integral in `X`.
* `TauCeti.exists_forall_strongDual_apply_eq_setIntegral_of_surjective_inclusionInDoubleDual`:
  it has a weak set integral in `X` over every set, that is, it is Pettis integrable.

## References

* J. Diestel and J. J. Uhl, Jr., *Vector Measures*, Mathematical Surveys 15, American
  Mathematical Society, 1977, Chapter II, §3 (Dunford's lemma and the Pettis integral).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §1.2.c.
-/

public section

open MeasureTheory NormedSpace

namespace TauCeti

variable {𝕜 S X : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedSpace ℝ 𝕜]
  [SMulCommClass ℝ 𝕜 𝕜] {mS : MeasurableSpace S}
  [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- **Weak integrals in reflexive spaces.** If `X` is reflexive, every function `f : S → X`
whose scalar tests `s ↦ x' (f s)` are all integrable has a weak integral in `X`: a vector `x`
with `x' x = ∫ s, x' (f s) ∂μ` for every `x' ∈ X⋆`. The measure is arbitrary and `f` need not be
measurable. -/
theorem exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual
    {μ : Measure S} (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) {f : S → X}
    (hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s, x' (f s) ∂μ := by
  -- Dunford's lemma: integrating the bounded scalar-evaluation map `X⋆ → L¹(μ)` gives a bounded
  -- functional on `X⋆`, which reflexivity represents by a vector of `X`.
  have hf₁ (x' : StrongDual 𝕜 X) : MemLp (fun s ↦ x' (f s)) 1 μ :=
    memLp_one_iff_integrable.2 (hf x')
  obtain ⟨x, hx⟩ := hX ((L1.integralCLM' 𝕜).comp
    (scalarEvalLp f (ContinuousLinearMap.id 𝕜 (StrongDual 𝕜 X)) hf₁))
  refine ⟨x, fun x' ↦ ?_⟩
  rw [← dual_def 𝕜 X x x', hx, ContinuousLinearMap.comp_apply, ← L1.integral_eq',
    L1.integral_eq_integral]
  exact integral_congr_ae (coeFn_scalarEvalLp x')

/-- **Pettis integrability in reflexive spaces.** If `X` is reflexive, every function
`f : S → X` whose scalar tests `s ↦ x' (f s)` are all integrable has a weak set integral in `X`
over every set `A`: a vector `x` with `x' x = ∫ s in A, x' (f s) ∂μ` for every `x' ∈ X⋆`. That is,
weakly integrable functions with values in a reflexive space are Pettis integrable. -/
theorem exists_forall_strongDual_apply_eq_setIntegral_of_surjective_inclusionInDoubleDual
    {μ : Measure S} (hX : Function.Surjective (inclusionInDoubleDual 𝕜 X)) {f : S → X}
    (hf : ∀ x' : StrongDual 𝕜 X, Integrable (fun s ↦ x' (f s)) μ) (A : Set S) :
    ∃ x : X, ∀ x' : StrongDual 𝕜 X, x' x = ∫ s in A, x' (f s) ∂μ :=
  exists_forall_strongDual_apply_eq_integral_of_surjective_inclusionInDoubleDual hX
    fun x' ↦ (hf x').restrict

end TauCeti
