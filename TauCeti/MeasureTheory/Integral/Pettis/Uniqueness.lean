/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.PiSystem
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.RCLike.Lemmas
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests
import TauCeti.MeasureTheory.Integral.PiSystem

/-!
# Uniqueness of weak set integrals

A function `f : α → X` into a real or complex normed space is determined almost everywhere by its
weak set integrals over a generating π-system, provided it is essentially separably valued: if
two a.e. strongly measurable functions `f` and `g` have integrable scalar evaluations and
`∫ a in s, ℓ (f a) ∂μ = ∫ a in s, ℓ (g a) ∂μ` for every continuous linear functional `ℓ` and every
member `s` of a π-system generating the σ-algebra and containing a countable cover of the space,
then `f = g` almost everywhere (`TauCeti.ae_eq_of_forall_setIntegral_strongDual_apply_eq`). In
particular a Pettis integrable, essentially separably valued function is determined by its
Pettis set integrals. The measure is arbitrary.

For a.e. strongly measurable functions this needs no integrability of `f` itself, only of its
scalar evaluations. Each scalar evaluation is determined almost everywhere by the π-system step
`TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem`, with a null set depending on the
functional; essential separability lets countably many functionals, and hence one null set,
suffice (`TauCeti.ae_eq_of_separating_tests`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Propositions 1.2.42–1.2.45, and Proposition 1.2.14 for the Bochner integral.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {𝕜 α X κ : Type*} [RCLike 𝕜] {mα : MeasurableSpace α} [NormedAddCommGroup X]
  [NormedSpace 𝕜 X] {μ : Measure α} {f g : α → X}

/-- **Uniqueness of weak set integrals.** Let `f` and `g` be a.e. strongly measurable with
integrable scalar evaluations, and let `𝒞` be a π-system generating the σ-algebra whose members
`s i`, for countably many `i`, cover the space. If `f` and `g` have the same weak set integrals
over every member of `𝒞`, then `f = g` almost everywhere. -/
theorem ae_eq_of_forall_setIntegral_strongDual_apply_eq [Countable κ]
    (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hf : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (f a)) μ)
    (hg : ∀ ℓ : StrongDual 𝕜 X, Integrable (fun a ↦ ℓ (g a)) μ)
    {𝒞 : Set (Set α)} (hgen : mα = MeasurableSpace.generateFrom 𝒞) (hpi : IsPiSystem 𝒞)
    (s : κ → Set α) (hs : ∀ i, s i ∈ 𝒞) (hcover : ⋃ i, s i = univ)
    (heq : ∀ t ∈ 𝒞, ∀ ℓ : StrongDual 𝕜 X, ∫ a in t, ℓ (f a) ∂μ = ∫ a in t, ℓ (g a) ∂μ) :
    f =ᵐ[μ] g := by
  -- Each scalar evaluation is determined by its set integrals over `𝒞`.
  have htest (ℓ : StrongDual 𝕜 X) : (fun a ↦ ℓ (f a)) =ᵐ[μ] fun a ↦ ℓ (g a) := by
    have h := ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
      (f := fun a ↦ ℓ (f a) - ℓ (g a)) hgen hpi s hs hcover
      (fun _ ↦ ((hf ℓ).sub (hg ℓ)).integrableOn) fun t ht ↦ by
        rw [integral_sub (hf ℓ).integrableOn (hg ℓ).integrableOn, heq t ht ℓ, sub_self]
    filter_upwards [h] with a ha
    exact sub_eq_zero.1 ha
  -- Both functions take values a.e. in one closed separable subspace.
  obtain ⟨u, hu, hfu⟩ := hfm.isSeparable_ae_range
  obtain ⟨v, hv, hgv⟩ := hgm.isSeparable_ae_range
  let E := (Submodule.span 𝕜 (u ∪ v)).topologicalClosure
  have : ProperSpace 𝕜 := FiniteDimensional.proper_rclike 𝕜 𝕜
  have : SeparableSpace E := ((hu.union hv).span (R := 𝕜)).closure.separableSpace
  have huvE : u ∪ v ⊆ E := Submodule.subset_span.trans (Submodule.le_topologicalClosure _)
  refine ae_eq_of_separating_tests (Y := univ)
    (fun x _ hx ↦ SeparatingDual.eq_zero_of_forall_dual_eq_zero fun ℓ ↦ hx ℓ (mem_univ ℓ))
    (hfu.mono fun _ ha ↦ huvE (Or.inl ha)) (hgv.mono fun _ ha ↦ huvE (Or.inr ha))
    fun ℓ _ ↦ htest ℓ

end TauCeti
