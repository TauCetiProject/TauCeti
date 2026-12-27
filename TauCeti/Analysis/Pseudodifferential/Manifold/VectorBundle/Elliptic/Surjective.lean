/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.RealCokernel
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.SmoothDensity
import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.BundleMap
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Surjectivity of real elliptic operators

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), and `D : Γ(V) → Γ(W)` a real elliptic differential
operator between smooth vector bundles. For a smooth Riemannian metric `g` on `W`, given as data,
`D` is surjective on smooth sections exactly when the only smooth section `w` of `W` with

`∫ g(D u, w) dμ = 0` for every smooth section `u` of `V`

is `w = 0` (`TauCeti.IsSectionElliptic.surjective_iff_forall_integral_inner_eq_zero`). The criterion
involves neither a formal adjoint of `D` nor a metric on `V`. In applications the orthogonality
condition is used directly, by testing it on well-chosen sections `u`.

It is the Fredholm alternative
`TauCeti.IsSectionElliptic.isCompl_range_ker_of_isFormalAdjoint` for an auxiliary metric on `V`: the
condition on `w` says that the formal adjoint of `D` kills `w`.

## Main results

* `TauCeti.IsSectionElliptic.surjective_iff_forall_integral_inner_eq_zero`: the criterion.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§9 and 11
  (the range of an elliptic operator on a compact manifold and its orthogonal complement).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  {k : ℕ} {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The criterion below for bundles whose fibres carry the metrics as inner products. -/
private theorem IsSectionElliptic.surjective_iff_of_innerProductSpace
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
    [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
    [ContMDiffVectorBundle ∞ F V I₀] [IsContMDiffRiemannianBundle I₀ ∞ F V]
    {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W I₀] [IsContMDiffRiemannianBundle I₀ ∞ G W]
    {D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; G, W⟯} (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) :
    Function.Surjective D ↔
      ∀ w : Cₛ^∞⟮I₀; G, W⟯, (∀ u, ∫ x, ⟪D u x, w x⟫ ∂μ = 0) → w = 0 := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := F)
    (V := V)
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞) (F := G)
    (V := W)
  have hadj := D.isFormalAdjoint_formalAdjoint_of_hasSmoothPositiveDensity hμ hD
  have hKV (σ : Cₛ^∞⟮I₀; F, V⟯) : IsCompact σ.tsupport :=
    (ContMDiffSection.isClosed_tsupport σ).isCompact
  have hKW (σ : Cₛ^∞⟮I₀; G, W⟯) : IsCompact σ.tsupport :=
    (ContMDiffSection.isClosed_tsupport σ).isCompact
  -- `w` is orthogonal to the range of `D` exactly when the formal adjoint kills it.
  have hker (w : Cₛ^∞⟮I₀; G, W⟯) :
      (∀ u, ∫ x, ⟪D u x, w x⟫ ∂μ = 0) ↔ w ∈ LinearMap.ker (D.formalAdjoint μ) := by
    rw [LinearMap.mem_ker]
    refine ⟨fun h ↦ ContMDiffSection.eq_zero_of_integral_inner_self_eq_zero (μ := μ) (hKV _) ?_,
      fun h u ↦ ?_⟩
    · rw [← hadj.integral_inner_eq (.inr (hKW w)), h]
    · rw [hadj.integral_inner_eq (.inr (hKW w)), h]
      simp
  simp only [hker, ← Submodule.eq_bot_iff, ← LinearMap.range_eq_top]
  have hc := hDe.isCompl_range_ker_of_isFormalAdjoint hμ hD hadj
  exact ⟨fun h ↦ by simpa [h] using hc.inf_eq_bot, fun h ↦ by
    simpa [h] using hc.sup_eq_top⟩

/-- **Surjectivity of a real elliptic operator.** On a compact manifold with a finite measure `μ`
having a smooth positive density, a real elliptic differential operator `D : Γ(V) → Γ(W)` is
surjective on smooth sections exactly when no nonzero smooth section `w` of `W` satisfies
`∫ g(D u, w) dμ = 0` for all smooth `u`. Here `g` is any smooth Riemannian metric on `W`. -/
theorem IsSectionElliptic.surjective_iff_forall_integral_inner_eq_zero
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hDe : IsSectionElliptic ⟨D, hD⟩) (g : ContMDiffRiemannianMetric I₀ ∞ G W) :
    Function.Surjective D ↔
      ∀ w : Cₛ^∞⟮I₀; G, W⟯, (∀ u, ∫ x, g.inner x (D u x) (w x) ∂μ = 0) → w = 0 := by
  have (x : M) : ContinuousConstSMul ℝ (V x) :=
    (VectorBundle.continuousLinearEquivAt ℝ F V x).toHomeomorph.isInducing.continuousConstSMul id
      (by simp)
  obtain ⟨gV⟩ := nonempty_contMDiffRiemannianMetric (IB := I₀) (n := ⊤) (F := F) (E := V)
  let eV := WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
    gV.toContinuousRiemannianMetric
  let eW := WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
    g.toContinuousRiemannianMetric
  -- Read `D` between the copies of `V` and `W` carrying the metrics.
  have h := (((WithFiberMetric.isSectionElliptic_contMDiffSectionEquiv
    g.toContinuousRiemannianMetric).comp hDe).comp
      (WithFiberMetric.isSectionElliptic_contMDiffSectionEquiv_symm
        gV.toContinuousRiemannianMetric)).surjective_iff_of_innerProductSpace hμ _
  have hs : Function.Surjective ((eW.toLinearMap ∘ₗ D) ∘ₗ eV.symm.toLinearMap) ↔
      Function.Surjective D := by
    simp
  rw [← hs, h, eW.surjective.forall]
  refine forall_congr' fun w ↦ ?_
  rw [eV.surjective.forall, LinearEquiv.map_eq_zero_iff]
  simp [eV, eW]

end TauCeti
