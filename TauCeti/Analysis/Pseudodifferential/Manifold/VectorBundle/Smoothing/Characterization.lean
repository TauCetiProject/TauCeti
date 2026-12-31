/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing.Distribution
import TauCeti.Analysis.Distribution.SchwartzSpace.Complete
import TauCeti.Analysis.Distribution.SchwartzSpace.ContMDiffMap
import TauCeti.Analysis.Distribution.SchwartzSpace.ContinuousFamily
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.ClosedGraph
import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Smoothing
import TauCeti.Analysis.Sobolev.BesselPotential.Duality
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Barrelled
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ChartPullback
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.ClosedGraph

/-!
# Properly supported smoothing operators are characterized by regularizing distributions

Let `M` be a σ-compact manifold modelled on `ℝⁿ` and let `E`, `F` be smooth complex vector bundles
over `M` with finite-dimensional model fibres. A properly supported smoothing operator
`P : Γ(E) → Γ(F)` extends to a continuous map from the distributional sections of `E` to the smooth
sections of `F` (`TauCeti.continuous_sectionSmoothingExtension`, for `n ≠ 0`). This file proves the
converse: a properly supported linear map with such an extension has order `-∞`. Nothing else is
assumed of `P`: it need not be known to be pseudodifferential, nor to have a transpose.

## The argument

Let `L` be the extension. By
`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry` and
`TauCeti.mem_smoothingPseudodifferentialOperators_of_forall_norm_cutoffPushforwardSchwartz_le` it
suffices that the reading `R (P (J u))` in a chart and in frames satisfies
`‖R (P (J u))‖_{H^s} ≤ C ‖u‖_{H^{-s}}` for Schwartz functions `u` on `ℝⁿ`, where `J u` is `u` pulled
back to a section of `E` supported in a chart.

* The map `T ↦ R (L T)` from the distributional sections to the Schwartz functions is continuous, by
  the closed graph theorem on the barrelled space of distributional sections.
* For a fixed dual-density test `φ` the pairing of `J u` with `φ` is the `L²` pairing of `u` with a
  Schwartz function
  (`TauCeti.BundleDistribution.exists_forall_ofSection_complexCutoffPullback_smul_apply_eq`), so it
  is bounded by `C(φ) ‖u‖_{H^{-s}}`.
* The tests form a barrelled space, so these pointwise bounds imply the norm estimate for the
  continuous map `R ∘ L` (`LinearMap.exists_forall_norm_apply_le_of_barrelledSpace`).

## Main results

* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_forall_continuous_ofSection_apply`: a
  properly supported operator with a weakly continuous extension from distributional to smooth
  sections has order `-∞`.
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_exists_continuous`: the resulting
  equivalence, for the `C^∞` topology on the smooth sections.

Operators without proper support are treated in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.NonproperSupport.Characterization`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2, Theorem 5.2.6 (operators with smooth kernels are those which extend
  continuously from compactly supported distributions to smooth functions).
-/

public section

open Bundle Set TopologicalSpace Topology
open scoped ContDiff Manifold Distributions SchwartzMap

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CoordinateSpace n) M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- Let `L` be a linear map from a barrelled space to the smooth sections of `F` which is weakly
continuous, tested on dual densities. Then the reading in a chart of a cut-off frame coefficient of
`L T` is a Schwartz function depending continuously on `T`, by the closed graph theorem. -/
private theorem exists_continuousLinearMap_eq_cutoffPushforwardSchwartz_cutoffFrameCoeff
    {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [BarrelledSpace ℝ X] {L : X →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hL : ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
      Continuous fun T ↦ BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑(L T)) φ)
    (t : Trivialization W (π W F)) [MemTrivializationAtlas t]
    (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t.baseSet) (ℓ : W →L[ℂ] ℂ)
    {c : OpenPartialHomeomorph M (CoordinateSpace n)}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) :
    ∃ R : X →L[ℝ] 𝓢(CoordinateSpace n, ℂ),
      ∀ T, R T = c.cutoffPushforwardSchwartz hc ψ (t.cutoffFrameCoeff χ hχ ℓ (L T)) := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have hcover (x : M) :
      ∃ y, x ∈ (⟨_, (trivializationAt W F y).open_baseSet⟩ : Opens M) :=
    ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    (fun x : M ↦ trivializationAt W F x) (fun x ↦ ⟨_, (trivializationAt W F x).open_baseSet⟩)
    fun _ ↦ subset_rfl
  have hLc : Continuous L :=
    ContMDiffSection.continuous_of_forall_continuous_ofSection_apply _ _ _ hcover L hL
  let R : X →ₗ[ℝ] 𝓢(CoordinateSpace n, ℂ) :=
    (c.cutoffPushforwardSchwartz hc ψ ∘ₗ t.cutoffFrameCoeff χ hχ ℓ).restrictScalars ℝ ∘ₗ L
  refine ⟨⟨R, ?_⟩, fun T ↦ rfl⟩
  -- It suffices that each value of the Schwartz function is continuous in `T`.
  refine R.continuous_of_injective_comp_of_barrelledSpace (g := fun u y ↦ u y)
    (continuous_pi fun y ↦ ContinuousEvalConst.continuous_eval_const y) DFunLike.coe_injective
    (continuous_pi fun y ↦ ?_)
  have h : Continuous fun T ↦ ℓ (t.continuousLinearMapAt ℂ (c.symm y) (L T (c.symm y))) :=
    (ℓ ∘L t.continuousLinearMapAt ℂ (c.symm y)).continuous.comp
      ((ContMDiffSection.continuous_eval_const _ _ _ hcover (c.symm y)).comp hLc)
  refine ((h.const_smul (χ (c.symm y))).const_smul (ψ y)).congr fun T ↦ ?_
  simp [R]

/-- **Operators regularizing distributions have order `-∞`.** Let `P : Γ(E) → Γ(F)` be a properly
supported linear map which extends to a linear map `L` from the distributional sections of `E` to
the smooth sections of `F`. If `∫ φ (L T)` depends continuously on `T` for each dual-density test
`φ`, then `P` is a smoothing operator. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_forall_continuous_ofSection_apply
    (hP : IsSectionProperlySupported P)
    {L : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hL : ∀ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M W F,
      Continuous fun T ↦ BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) W (⇑(L T)) φ)
    (hLP : ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      L (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑u)) = P u) :
    P ∈ sectionSmoothingPseudodifferentialOperators := by
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  refine mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.2
    ⟨hP, fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_⟩
  refine mem_smoothingPseudodifferentialOperators_of_forall_norm_cutoffPushforwardSchwartz_le
    (hP.sectionEntry t ψ hψ v t' χ hχ ℓ) fun c hc φ θ s ↦ ?_
  obtain ⟨R, hR⟩ :=
    exists_continuousLinearMap_eq_cutoffPushforwardSchwartz_cutoffFrameCoeff hL t' χ hχ ℓ hc φ
  set w := t.cutoffFrameSection ψ hψ v
  -- The distributional section of `((θ u) ∘ c) w`, as a function of `u`.
  let J : 𝓢(CoordinateSpace n, ℂ) →ₗ[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E :=
    BundleDistribution.ofContMDiffSection _ V E ∘ₗ
      (((LinearMap.toSpanSingleton _ _ w).restrictScalars ℂ ∘ₗ c.complexCutoffPullback hc θ ∘ₗ
        SchwartzMap.toContMDiffMapₗ).restrictScalars ℝ)
  have hJ (u : 𝓢(CoordinateSpace n, ℂ)) : J u = BundleDistribution.ofSection _ V
      (⇑(c.complexCutoffPullback hc θ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) • w)) := by
    simp [J]
  have hJb (η : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M V E) :
      ∃ C, ∀ u, ‖J u η‖ ≤ C * ‖SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 u‖ := by
    obtain ⟨b, hb⟩ :=
      BundleDistribution.exists_forall_ofSection_complexCutoffPullback_smul_apply_eq hc θ w η
    refine ⟨‖SchwartzMap.toBesselPotentialSpaceCLM s 2 b‖, fun u ↦ ?_⟩
    rw [hJ, hb, mul_comm]
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa only [ContMDiffMap.coe_ofContDiff] using
      (SchwartzMap.norm_integral_inner_le_norm_toBesselPotentialSpaceCLM_mul_norm s u b)
  obtain ⟨C, hC⟩ := J.exists_forall_norm_apply_le_of_barrelledSpace
    ((SchwartzMap.toBesselPotentialSpaceCLM (-s) 2).toLinearMap.restrictScalars ℝ) hJb
    (((SchwartzMap.toBesselPotentialSpaceCLM s 2).restrictScalars ℝ) ∘L R)
  refine ⟨C, fun u ↦ ?_⟩
  simpa [hJ, hR, hLP, sectionEntry_apply_eq_cutoffFrameCoeff] using hC u

/-- **The properly supported smoothing operators are the properly supported operators which extend
continuously from distributional to smooth sections**, on a σ-compact manifold of positive
dimension. The smooth sections carry the `C^∞` topology of any covering family of frames. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_iff_exists_continuous [NeZero n] {ι : Type*}
    (e : ι → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (e i)] (U : ι → Opens M)
    (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ x, ∃ i, x ∈ U i) :
    letI := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
    P ∈ sectionSmoothingPseudodifferentialOperators ↔ IsSectionProperlySupported P ∧
      ∃ L : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M V E →ₗ[ℝ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯, Continuous L ∧
          ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
            L (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) V (⇑u)) = P u := by
  have : FiniteDimensional ℝ W := FiniteDimensional.complexToReal W
  have (x : M) : IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℝ V E x
  have (x : M) : ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ V E x
  have (x : M) : IsTopologicalAddGroup (F x) := VectorBundle.isTopologicalAddGroup ℝ W F x
  have (x : M) : ContinuousSMul ℝ (F x) := VectorBundle.continuousSMul ℝ W F x
  refine ⟨fun hP ↦ ⟨(mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1 hP).1,
    sectionSmoothingExtension P hP, continuous_sectionSmoothingExtension e U hU hcover hP,
    sectionSmoothingExtension_ofSection hP⟩, fun ⟨hP, L, hL, hLP⟩ ↦
    mem_sectionSmoothingPseudodifferentialOperators_of_forall_continuous_ofSection_apply hP
      (fun φ ↦ ?_) hLP⟩
  let _ := ContMDiffSection.frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e U hU
  exact (BundleDistribution.continuous_ofSection_apply e U hU hcover φ).comp hL

end TauCeti
