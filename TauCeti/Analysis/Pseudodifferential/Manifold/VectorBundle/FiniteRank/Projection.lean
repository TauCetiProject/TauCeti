/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.DensityTranspose
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FiniteRank
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian

/-!
# Smoothing projections onto finite-dimensional spaces of smooth sections

Let `M` be a compact manifold modelled on `ℝⁿ` and `E` a smooth complex vector bundle over `M`
with finite-dimensional model fibre. Every finite-dimensional space `K` of smooth sections of `E`
is the range of a projection `e : Γ(E) → Γ(E)` of order `-∞`: the `L²`-orthogonal projection onto
`K` for a measure with a smooth positive density and a smooth Hermitian metric, which is the
finite-rank operator `u ↦ ∑ₖ ⟪uₖ, u⟫_{L²} uₖ` for an orthonormal basis `uₖ` of `K`. It is its own
formal adjoint, so on distributional sections it kills every distribution orthogonal to `K`.

## Main results

* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_isProj`: every finite-dimensional
  space of smooth sections is the range of a projection of order `-∞`. For a Hermitian metric it can
  be taken `L²`-orthogonal, by
  `exists_mem_sectionSmoothingPseudodifferentialOperators_isProj_forall_integral_inner_eq` in the
  namespace `TauCeti`.
* `TauCeti.BundleTest.exists_isProj_forall_extendBundleDistributionCLM_eq_zero`: for a smooth
  fibre metric invariant under multiplication by `i`, the projection can be chosen to kill, on
  distributional sections, every distribution vanishing at the dual-density tests `⟪v, ·⟫ ρ` of the
  `v ∈ K`, for the Riemannian density `ρ`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

section Hermitian

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-- **The `L²`-orthogonal projection onto finitely many smooth sections has order `-∞`.** On a
compact manifold with a finite measure `μ` having a smooth positive density, let `K` be a
finite-dimensional space of smooth sections of a bundle `E` with a smooth Hermitian metric. There
is an operator `e : Γ(E) → Γ(E)` of order `-∞` which is a projection onto `K` and is its own formal
adjoint, `∫ ⟪e u, v⟫ dμ = ∫ ⟪u, e v⟫ dμ`. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_isProj_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) [FiniteDimensional ℂ K] :
    ∃ e ∈ sectionSmoothingPseudodifferentialOperators (n := n) (V := V) (E := E) (W := V) (F := E),
      LinearMap.IsProj K e ∧ ∀ u v, ∫ x, ⟪e u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, e v x⟫_ℂ ∂μ := by
  have := hμ.isPositiveDensityMeasure.isOpenPosMeasure
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE
  set K' := K.map (ContMDiffSection.toLp 2 μ)
  obtain ⟨e, he, heK⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_toLp_eq_starProjection hμ hE K'
      fun _ ⟨u, _, hu⟩ ↦ ⟨u, hu⟩
  refine ⟨e, he, ⟨fun u ↦ ?_, fun u hu ↦ ContMDiffSection.toLp_injective 2 μ ?_⟩, fun u v ↦ ?_⟩
  · obtain ⟨w, hw, hwu⟩ := K'.starProjection_apply_mem (ContMDiffSection.toLp 2 μ u)
    rwa [ContMDiffSection.toLp_injective 2 μ (hwu.trans (heK u).symm)] at hw
  · rw [heK, K'.starProjection_eq_self_iff.2 ⟨u, hu, rfl⟩]
  · rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp, heK, heK,
      Submodule.inner_starProjection_left_eq_right]

end Hermitian

variable [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [mE : ∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℝ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

/-- **Finite-dimensional spaces of smooth sections have smoothing projections.** On a compact
manifold, every finite-dimensional space `K` of smooth sections of a complex vector bundle `E` is
the range of a projection `e : Γ(E) → Γ(E)` of order `-∞`. No measure or metric is involved in the
statement; `e` is the `L²`-orthogonal projection for some choice of them. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_isProj
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) [FiniteDimensional ℂ K] :
    ∃ e ∈ sectionSmoothingPseudodifferentialOperators (n := n) (V := V) (E := E) (W := V) (F := E),
      LinearMap.IsProj K e := by
  -- The real scalar multiplication of the fibres is the restriction of the complex one.
  obtain rfl : mE = fun x ↦ Module.complexToReal (E x) :=
    funext fun x ↦ Module.ext' _ _ fun r v ↦ (algebraMap_smul ℂ r v).symm
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  borelize M
  obtain ⟨μ, hμ, _⟩ := exists_hasSmoothPositiveDensity (E := CoordinateSpace n) (M := M)
  -- Choose a smooth fibre metric invariant under `i`.
  obtain ⟨g, hg⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let := g.complexInnerProductSpace hg
  obtain ⟨e, he, heK, -⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_isProj_forall_integral_inner_eq hμ
      (g.isContMDiffRiemannianBundle_complexInnerProductSpace hg) K
  exact ⟨e, he, heK⟩

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (gE : ContMDiffRiemannianMetric 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hgE : ∀ x (v w : E x), gE.inner x (Complex.I • v) (Complex.I • w) = gE.inner x v w)

-- A smooth Riemannian metric on `M` is continuous.
local instance : IsContinuousRiemannianBundle (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞)

open BundleTest

include hgE in
/-- **A smoothing projection on distributional sections.** Let `gE` be a smooth
fibre metric of `E` invariant under multiplication by `i`, and `K` a finite-dimensional space of
smooth sections of `E`. There is a projection `e : Γ(E) → Γ(E)` of order `-∞` onto `K` whose action
on distributional sections kills every `u` vanishing at the dual-density tests `⟪v, ·⟫ ρ` of the
`v ∈ K`, for the Riemannian density `ρ`: the `L²`-orthogonal projection. -/
theorem BundleTest.exists_isProj_forall_extendBundleDistributionCLM_eq_zero
    (K : Submodule ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) [FiniteDimensional ℂ K] :
    ∃ e ∈ sectionSmoothingPseudodifferentialOperators (n := n) (V := V) (E := E) (W := V) (F := E),
      LinearMap.IsProj K e ∧
        ∀ {r : ℝ} (he : e ∈ sectionClassicalPseudodifferentialOperators r)
          (u : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E),
          (∀ v ∈ K, u (dualDensityCLE gE riemannianDensitySection_ne_zero
            (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E v)) = 0) →
          (sectionPseudodifferentialCLM e he).extendBundleDistributionCLM u = 0 := by
  -- The real scalar multiplication of the fibres is the restriction of the complex one.
  obtain rfl : mE = fun x ↦ Module.complexToReal (E x) :=
    funext fun x ↦ Module.ext' _ _ fun r v ↦ (algebraMap_smul ℂ r v).symm
  have : ∀ x, ContinuousConstSMul ℂ (E x) := fun x ↦
    have := VectorBundle.continuousSMul ℂ V E x
    inferInstance
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  borelize M
  have hμ := hasSmoothPositiveDensity_riemannianVolume (E := CoordinateSpace n) (M := M)
  -- Install the Hermitian inner products with real part `gE`.
  let : RiemannianBundle E := ⟨gE.toRiemannianMetric⟩
  let := gE.complexInnerProductSpace hgE
  have hE := gE.isContMDiffRiemannianBundle_complexInnerProductSpace hgE
  obtain ⟨e, he, heK, hee⟩ :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_isProj_forall_integral_inner_eq hμ hE K
  refine ⟨e, he, heK, fun he' u hu ↦ ?_⟩
  have hadj := (LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hE hE).2 hee
  let := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
  have := hE
  have hg (x : M) (v w : E x) : gE.inner x v w = inner ℝ v w := by
    rw [real_inner_eq_re_inner ℂ, gE.complexInnerProductSpace_inner hgE]
    simp
  ext Φ
  obtain ⟨t, rfl⟩ := (dualDensityCLE gE riemannianDensitySection_ne_zero).surjective Φ
  obtain ⟨w, rfl⟩ := (ofCompactSpace 𝓘(ℝ, CoordinateSpace n) V E).surjective t
  rw [ContinuousLinearMap.extendBundleDistributionCLM_apply,
    densityTranspose_sectionPseudodifferentialCLM_eq_of_isFormalAdjoint gE gE hg hg he' he' hadj]
  simpa using hu _ (heK.map_mem w)

end Riemannian

end TauCeti
