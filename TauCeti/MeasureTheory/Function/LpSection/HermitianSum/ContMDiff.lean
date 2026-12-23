/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DirectSum
public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.MeasureTheory.Function.LpSection.HermitianSum

/-!
# Classes of smooth sections in `L²` sections of an orthogonal direct sum

Let `E₁`, `E₂` be smooth complex vector bundles with Hermitian fibres and continuous fibre norms
over a compact manifold, with a finite measure `μ`, and `TauCeti.HermitianSum ℂ E₁ E₂` their
orthogonal direct sum. The unitary `L²(E₁ ⊕ E₂, μ) ≃ₗᵢ L²(E₁, μ) ⊕₂ L²(E₂, μ)`
(`TauCeti.LpSection.hermitianSumEquiv`) sends the class `ContMDiffSection.toLp 2 μ u` of a smooth
section `u` of the sum to the pair of the classes of its components
`TauCeti.HermitianSum.fstLinearMap` and `TauCeti.HermitianSum.sndLinearMap`
(`TauCeti.LpSection.hermitianSumEquiv_toLp`); its inverse sends the pair of classes of smooth
sections `u₁`, `u₂` to the class of `TauCeti.HermitianSum.inlLinearMap u₁ +
TauCeti.HermitianSum.inrLinearMap u₂` (`TauCeti.LpSection.hermitianSumEquiv_symm_toLp_toLp`).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

namespace LpSection

variable {EB HB B : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {I : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B] [T2Space B]
  [CompactSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  {μ : Measure B} [IsFiniteMeasure μ]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
  {E₁ : B → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁]
  [VectorBundle ℂ V₁ E₁] [ContinuousFiberNorm V₁ E₁]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
  {E₂ : B → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂] [ContinuousFiberNorm V₂ E₂]

/-- The unitary `L²(E₁ ⊕ E₂, μ) ≃ L²(E₁, μ) ⊕₂ L²(E₂, μ)` sends the class of a smooth section to
the pair of classes of its components. -/
@[simp]
theorem hermitianSumEquiv_toLp (u : Cₛ^∞⟮I; V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) :
    hermitianSumEquiv (ContMDiffSection.toLp 2 μ u) =
      WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (HermitianSum.fstLinearMap E₁ E₂ V₁ V₂ I ∞ u),
        ContMDiffSection.toLp 2 μ (HermitianSum.sndLinearMap E₁ E₂ V₁ V₂ I ∞ u)) := by
  rw [← LinearIsometryEquiv.eq_symm_apply]
  refine ext _ _ ?_
  filter_upwards [coeFn_hermitianSumEquiv_symm (WithLp.toLp 2
      (ContMDiffSection.toLp 2 μ (HermitianSum.fstLinearMap E₁ E₂ V₁ V₂ I ∞ u),
        ContMDiffSection.toLp 2 μ (HermitianSum.sndLinearMap E₁ E₂ V₁ V₂ I ∞ u))),
    ContMDiffSection.coeFn_toLp 2 μ u,
    ContMDiffSection.coeFn_toLp 2 μ (HermitianSum.fstLinearMap E₁ E₂ V₁ V₂ I ∞ u),
    ContMDiffSection.coeFn_toLp 2 μ (HermitianSum.sndLinearMap E₁ E₂ V₁ V₂ I ∞ u)]
    with x h hu hu₁ hu₂
  rw [h, hu, WithLp.toLp_fst, WithLp.toLp_snd, hu₁, hu₂, HermitianSum.fstLinearMap_apply,
    HermitianSum.sndLinearMap_apply, Prod.mk.eta, LinearEquiv.symm_apply_apply]

/-- The inverse of the unitary `L²(E₁ ⊕ E₂, μ) ≃ L²(E₁, μ) ⊕₂ L²(E₂, μ)` sends the pair of classes
of smooth sections `u₁`, `u₂` to the class of the smooth section `inl u₁ + inr u₂` of the sum. -/
@[simp]
theorem hermitianSumEquiv_symm_toLp_toLp (u₁ : Cₛ^∞⟮I; V₁, E₁⟯) (u₂ : Cₛ^∞⟮I; V₂, E₂⟯) :
    hermitianSumEquiv.symm
        (WithLp.toLp 2 (ContMDiffSection.toLp 2 μ u₁, ContMDiffSection.toLp 2 μ u₂)) =
      ContMDiffSection.toLp 2 μ (HermitianSum.inlLinearMap E₁ E₂ V₁ V₂ I ∞ u₁ +
        HermitianSum.inrLinearMap E₁ E₂ V₁ V₂ I ∞ u₂) := by
  rw [LinearIsometryEquiv.symm_apply_eq, hermitianSumEquiv_toLp]
  simp only [map_add, HermitianSum.fstLinearMap_inlLinearMap,
    HermitianSum.fstLinearMap_inrLinearMap, HermitianSum.sndLinearMap_inlLinearMap,
    HermitianSum.sndLinearMap_inrLinearMap, add_zero, zero_add]

end LpSection

end TauCeti
