/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Martingale.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.MeasureTheory.Function.StronglyMeasurable.AEScalarTests

/-!
# Scalar tests for vector-valued martingales

An integrable adapted process with values in a Banach space is a martingale as soon as its images
under a family of continuous linear functionals separating the points of the space are martingales.
In a Hilbert space, the coordinates in a Hilbert basis are such a family. Neither the family nor the
basis has to be countable, and the space does not have to be separable: at two given times, the
process and its conditional expectation take almost all their values in a separable subspace, on
which countably many of the functionals suffice.

The converse is `ContinuousLinearMap.martingale_comp`.

## Main statements

* `MeasureTheory.StronglyAdapted.martingale_of_separating_tests`: the criterion for a separating
  family of functionals.
* `MeasureTheory.StronglyAdapted.martingale_of_forall_inner`: the criterion for the coordinates in a
  Hilbert basis.

## Provenance

The criterion in a Hilbert basis is adapted from brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/HilbertSemimartingale/Decomposition.lean` by Rémy Degenne, declaration
`martingale_of_forall_inner`, where the basis is countable.

## References

* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §10.
-/

public section

open MeasureTheory TopologicalSpace

namespace MeasureTheory.StronglyAdapted

variable {ι Ω 𝕜 : Type*} [Preorder ι] [RCLike 𝕜] {m : MeasurableSpace Ω} {μ : Measure Ω}
  {ℱ : Filtration ι m}

/-- **Scalar tests detect martingales.** An integrable adapted process with values in a Banach space
is a martingale if its images under all members of a family of continuous linear functionals
separating the points are martingales. -/
theorem martingale_of_separating_tests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E] {M : ι → Ω → E}
    (hM : StronglyAdapted ℱ M) (hM_int : ∀ t, Integrable (M t) μ) {Y : Set (StrongDual 𝕜 E)}
    (hY : ∀ x : E, (∀ φ ∈ Y, φ x = 0) → x = 0)
    (h : ∀ φ ∈ Y, Martingale (fun t ω ↦ φ (M t ω)) ℱ μ) : Martingale M ℱ μ := by
  refine ⟨hM, fun {s t} hst ↦ ?_⟩
  -- both sides take their values in the separable subspace `S`
  set S : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range (μ[M t | ℱ s]) ∪ Set.range (M s))
  have hS : IsSeparable (S : Set E) :=
    (stronglyMeasurable_condExp.isSeparable_range.union (hM s).isSeparable_range).span
  have : SeparableSpace S := hS.separableSpace
  refine TauCeti.ae_eq_of_separating_tests (E := S) (fun x _ ↦ hY x)
    (.of_forall fun ω ↦ Submodule.subset_span (.inl ⟨ω, rfl⟩))
    (.of_forall fun ω ↦ Submodule.subset_span (.inr ⟨ω, rfl⟩)) fun φ hφ ↦ ?_
  have hφ_comm := (φ.restrictScalars ℝ).comp_condExp_comm (m := ℱ s) (hM_int t)
  simp only [ContinuousLinearMap.coe_restrictScalars', Function.comp_def] at hφ_comm
  exact hφ_comm.trans ((h φ hφ).condExp_ae_eq hst)

/-- An integrable adapted process with values in a Hilbert space is a martingale if its coordinates
in a Hilbert basis are martingales. The basis need not be countable. -/
theorem martingale_of_forall_inner {κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedSpace ℝ H] [IsScalarTower ℝ 𝕜 H] {M : ι → Ω → H}
    (hM : StronglyAdapted ℱ M) (hM_int : ∀ t, Integrable (M t) μ) (b : HilbertBasis κ 𝕜 H)
    (h : ∀ i, Martingale (fun t ω ↦ inner 𝕜 (b i) (M t ω)) ℱ μ) : Martingale M ℱ μ := by
  have := b.completeSpace
  refine hM.martingale_of_separating_tests hM_int (Y := Set.range fun i ↦ innerSL 𝕜 (b i))
    (fun x hx ↦ b.eq_zero_of_forall_inner_eq_zero fun i ↦ inner_eq_zero_symm.1 ?_)
    (Set.forall_mem_range.2 fun i ↦ by simpa only [innerSL_apply_apply] using h i)
  simpa only [innerSL_apply_apply] using hx _ ⟨i, rfl⟩

end MeasureTheory.StronglyAdapted
