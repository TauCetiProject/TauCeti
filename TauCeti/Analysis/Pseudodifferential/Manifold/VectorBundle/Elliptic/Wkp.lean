/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.BesselPotential
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection.SobolevSection
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Wkp
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# The elliptic estimate between bundles on `W^{k,p}` without lower-order term

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`), and `E`, `F` smooth complex vector bundles over `M`
with finite-dimensional model fibres and finite bundle atlases `A` and `B`, the fibres of `E`
carrying a Hermitian metric whose real part is smooth. Let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m` (`TauCeti.IsSectionClassicalElliptic`), and
`1 < p < ∞`. For natural numbers `k`, `l` with `l + m = k`, `P` extends to a bounded operator
`P_k = TauCeti.sectionWkpExtension A B P k l : W^{k,p}(E) → W^{l,p}(F)` between the Sobolev
spaces of sections of `TauCeti.SobolevSection`.

On all of `W^{k,p}(E)` an elliptic estimate needs a lower-order term: on the circle the Laplacian
kills the constant function `1`. This file shows that the lower-order term can be dropped on the
elements orthogonal to the smooth kernel `ker P`: there is `C` with

`‖u‖_{W^{k,p}} ≤ C ‖P_k u‖_{W^{l,p}}` if `∫ ⟪v, s⟫ dμ = 0` for every `v ∈ ker P`,

`s` a section representing `u`. The kernel of `P_k` is the image of the smooth kernel: every
solution `u ∈ W^{k,p}(E)` of `P_k u = 0` is a smooth section. This statement involves neither `μ`
nor the metric, and holds without them: its proof chooses both, as they always exist on a compact
manifold.

The estimate is first proved for smooth sections, in the stronger form
`‖u‖_{W^{k,p}} ≤ C ‖P u‖_{W^{l,p}}` whenever `k ≤ l + m`. It is the estimate
`exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero` (in the namespace
`TauCeti.IsSectionClassicalElliptic`) in the `H^{σ,p}` norms of chart readings, which at integer
orders are comparable with the `W^{k,p}` norms
(`TauCeti.SobolevSection.exists_norm_ofContMDiffSection_le_sum_norm_toBesselPotentialSpaceCLM`
and `TauCeti.SobolevSection.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_ofContMDiffSection`).
It passes to all of `W^{k,p}(E)` through the continuous projection `π` onto the smooth kernel
along its `L²`-orthogonal complement
(`TauCeti.IsSectionClassicalElliptic.isTopCompl_map_ker_ofContMDiffSection_comp_ofLE`). For a
smooth section `u`, `u - π u` is a smooth section orthogonal to the kernel with `P (u - π u) = P u`,
so `‖u - π u‖ ≤ C ‖P_k u‖` holds on the smooth sections; both sides are continuous in `u`, and the
smooth sections are dense in `W^{k,p}(E)`.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_norm_ofContMDiffSection_le_of_integral_inner_eq_zero`:
  `‖u‖_{W^{k,p}} ≤ C ‖P u‖_{W^{l,p}}` for smooth sections `u` orthogonal to the kernel, when
  `k ≤ l + m`.
* `exists_norm_le_mul_norm_sectionWkpExtension_of_integralInnerL_eq_zero`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: `‖u‖_{W^{k,p}} ≤ C ‖P_k u‖_{W^{l,p}}` for every
  `u ∈ W^{k,p}(E)` orthogonal to the kernel, when `l + m = k`.
* `TauCeti.IsSectionClassicalElliptic.ker_sectionWkpExtension`: the kernel of `P_k` is the image of
  the smooth kernel `ker P`, with no measure or metric assumed.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` elliptic estimates).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate on the orthogonal complement of the kernel on a compact manifold).
-/

public section

noncomputable section

open Bundle MeasureTheory
open ContMDiffSection (complexInnerSection)
open scoped ContDiff Manifold SchwartzMap ENNReal RealInnerProductSpace

namespace TauCeti.IsSectionClassicalElliptic

section Metric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContinuousRiemannianBundle V E] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)

include hμ hE

omit [IsContinuousRiemannianBundle V E] [∀ x, IsScalarTower ℝ ℂ (F x)] in
/-- **The elliptic estimate between bundles on `W^{k,p}` for smooth sections orthogonal to the
kernel.** On a compact manifold with a finite measure `μ` having a smooth positive density, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, with `E`
carrying a Hermitian metric whose real part is smooth, and let `1 < p < ∞`. For natural numbers `k`,
`l` with `k ≤ l + m` there is a constant `C` such that every smooth section `u` of `E` with
`∫ ⟪v, u⟫_ℂ dμ = 0` for every smooth solution `v` of `P v = 0` satisfies
`‖u‖_{W^{k,p}(E)} ≤ C ‖P u‖_{W^{l,p}(F)}`, for the Sobolev spaces of the finite bundle atlases `A`
of `E` and `B` of `F`. -/
theorem exists_norm_ofContMDiffSection_le_of_integral_inner_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : k ≤ l + m) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ v, P v = 0 → ∫ x, complexInnerSection v u x ∂μ = 0) →
      ‖SobolevSection.ofContMDiffSection A volume p k
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out u)‖ ≤
        C * ‖SobolevSection.ofContMDiffSection B volume p l
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out (P u))‖ := by
  have := A.compactSpace
  -- Readings of sections of `E` in the charts of `A`, equal to the chart coordinates on the chart
  -- images, bound the `W^{k,p}` norm.
  choose φ χ hφ hχ hχ1 using A.exists_cutoff_eq_one
  obtain ⟨C₁, hC₁⟩ :=
    SobolevSection.exists_norm_ofContMDiffSection_le_sum_norm_toBesselPotentialSpaceCLM
      A hp hp_top k φ hφ χ hχ hχ1 (Module.finBasis ℂ V)
  -- Readings of sections of `F` through a partition subordinate to `B` are bounded by the
  -- `W^{l,p}` norm.
  obtain ⟨ψ, ρ, hψ, hψ1, hρ, hρ1⟩ := B.exists_cutoffs
  have hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((B.chart i).symm y) = 1 :=
    fun i y hy ↦ hρ1 i _ (B.symm_mem_dom (hψ i hy))
  obtain ⟨C₃, hC₃⟩ :=
    SobolevSection.exists_sum_norm_toBesselPotentialSpaceCLM_le_norm_ofContMDiffSection
      B hp hp_top l ψ hψ ρ hρ hρψ fun j ↦ ((Module.finBasis ℂ W).coord j).toContinuousLinearMap
  -- Between these readings, `P` satisfies the estimate without lower-order term from `H^{l,p}` to
  -- `H^{l + m,p}`.
  obtain ⟨C₂, hC₂⟩ := exists_sum_norm_toBesselPotentialSpaceCLM_le_of_integral_inner_eq_zero hμ hE
    (t' := fun i ↦ B.triv i) (hχ := hρ) (Module.finBasis ℂ W) hψ1 hρψ hP hPe
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (A.center i)) φ (fun i ↦ A.triv i) χ hχ
    (fun j ↦ ((Module.finBasis ℂ V).coord j).toContinuousLinearMap) hp hp_top l
  refine ⟨max C₁ 0 * (max C₂ 0 * max C₃ 0), fun u hu ↦ ?_⟩
  -- The source readings in `H^{k,p}` are bounded by those in `H^{l + m,p}`.
  have hY : ∑ i, ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM (k : ℝ) p
      ((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (φ i)
        ((A.triv i).cutoffFrameCoeff (χ i) (hχ i)
          ((Module.finBasis ℂ V).coord j).toContinuousLinearMap u))‖ ≤
      ∑ i, ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM ((l : ℝ) + m) p
      ((A.chart i).cutoffPushforwardSchwartz (IsManifold.chart_mem_maximalAtlas _) (φ i)
        ((A.triv i).cutoffFrameCoeff (χ i) (hχ i)
          ((Module.finBasis ℂ V).coord j).toContinuousLinearMap u))‖ :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hkl]
      exact BesselPotentialSpace.norm_inclusion_apply_le hkl _
  -- Chain `‖u‖_{W^{k,p}} ≤ C₁ X ≤ C₁ Y ≤ C₁ C₂ Z ≤ C₁ C₂ C₃ ‖P u‖_{W^{l,p}}` through the source
  -- readings `X` in `H^{k,p}` and `Y` in `H^{l + m,p}` and the target readings `Z` in `H^{l,p}`,
  -- with the constants made nonnegative.
  have hchain {a X Y Z w : ℝ} (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hw : 0 ≤ w) (h₁ : a ≤ C₁ * X)
      (h₂ : X ≤ Y) (h₃ : Y ≤ C₂ * Z) (h₄ : Z ≤ C₃ * w) :
      a ≤ max C₁ 0 * (max C₂ 0 * max C₃ 0) * w :=
    calc a ≤ max C₁ 0 * X := h₁.trans (by gcongr; exact le_max_left _ _)
      _ ≤ max C₁ 0 * Y := by gcongr
      _ ≤ max C₁ 0 * (max C₂ 0 * Z) := by gcongr; exact h₃.trans (by gcongr; exact le_max_left _ _)
      _ ≤ max C₁ 0 * (max C₂ 0 * (max C₃ 0 * w)) := by
          gcongr
          exact h₄.trans (by gcongr; exact le_max_left _ _)
      _ = max C₁ 0 * (max C₂ 0 * max C₃ 0) * w := by ring
  exact hchain (by positivity) (by positivity) (norm_nonneg _) (hC₁ u) hY (hC₂ u hu) (hC₃ (P u))

/-- The estimate `‖u - π u‖_{W^{k,p}} ≤ C ‖P_k u‖_{W^{l,p}}` on all of `W^{k,p}(E)`, for the
projection `π` onto the smooth kernel along its `L²`-orthogonal complement. It holds on the dense
smooth sections, where `u - π u` is a smooth section orthogonal to the kernel with the same image
under `P`, and both sides are continuous. -/
private theorem exists_norm_sub_projectionL_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    ∃ C, ∀ u : SobolevSection A volume p k,
      ‖u - (((LinearMap.ker P).restrictScalars ℝ).map
          ((SobolevSection.ofContMDiffSection A volume p k).comp
            (ContMDiffSection.ofLE ENat.LEInfty.out))).projectionL _
          (isTopCompl_map_ker_ofContMDiffSection_comp_ofLE hμ.isPositiveDensityMeasure hP hPe) u‖ ≤
        C * ‖sectionWkpExtension A B P k l u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_ofContMDiffSection_le_of_integral_inner_eq_zero A B hμ hE hP hPe hp
    hp_top hkl.ge
  refine ⟨C, fun u ↦ ?_⟩
  refine (SobolevSection.denseRange_ofContMDiffSection_comp_ofLE A volume p k hp_top).induction_on
    u (isClosed_le (continuous_id.sub (Submodule.projectionL _ _ _).continuous).norm
      (continuous_const.mul (sectionWkpExtension A B P k l).continuous.norm)) fun u ↦ ?_
  -- On a smooth section `u`, the projection is the class of the orthogonal projection `w` of `u`
  -- onto the kernel, and `u - w` is orthogonal to the kernel with `P (u - w) = P u`.
  obtain ⟨w, hw, horth, hproj⟩ := exists_projectionL_ofContMDiffSection_ofLE_eq
    hμ.isPositiveDensityMeasure hP hPe hE u (A := A) (μ := volume) (p := p) (k := k)
  rw [LinearMap.comp_apply, hproj, ← map_sub, ← map_sub,
    sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl.le]
  have hPw : P (u - w) = P u := by rw [map_sub, LinearMap.mem_ker.1 hw, sub_zero]
  simpa [hPw] using hC (u - w) fun v hv ↦ horth v hv

/-- **The elliptic estimate between bundles on `W^{k,p}` on the orthogonal complement of the
kernel.** On a compact manifold with a finite measure `μ` having a smooth positive density, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, with `E`
carrying a Hermitian metric whose real part is smooth, and let `1 < p < ∞`. For natural numbers `k`,
`l` with `l + m = k` there is a constant `C` such that every `u ∈ W^{k,p}(E)` with
`∫ ⟪v x, s x⟫ dμ = 0` for every smooth solution `v` of `P v = 0`, where `s` represents `u`,
satisfies `‖u‖_{W^{k,p}(E)} ≤ C ‖P_k u‖_{W^{l,p}(F)}`, for the extension
`P_k : W^{k,p}(E) → W^{l,p}(F)` of `P` (`TauCeti.sectionWkpExtension`). -/
theorem exists_norm_le_mul_norm_sectionWkpExtension_of_integralInnerL_eq_zero
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    ∃ C, ∀ u : SobolevSection A volume p k,
      (∀ v, P v = 0 →
        SobolevSection.integralInnerL A volume p k hμ.isPositiveDensityMeasure v u = 0) →
      ‖u‖ ≤ C * ‖sectionWkpExtension A B P k l u‖ := by
  obtain ⟨C, hC⟩ := exists_norm_sub_projectionL_le A B hμ hE hP hPe hp hp_top hkl
  refine ⟨C, fun u hu ↦ ?_⟩
  have hπ := (Submodule.projectionL_apply_eq_zero_iff
    (isTopCompl_map_ker_ofContMDiffSection_comp_ofLE hμ.isPositiveDensityMeasure hP hPe)).2
    (Submodule.mem_iInf _ |>.2 fun v ↦ hu v v.property)
  simpa [hπ] using hC u

end Metric

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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
  (A : FiniteBundleAtlas (CoordinateSpace n) M V E)
  (B : FiniteBundleAtlas (CoordinateSpace n) M W F)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Elliptic regularity on `W^{k,p}`.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an
elliptic classical pseudodifferential operator of order `m`, and let `1 < p < ∞`. For natural
numbers `k`, `l` with `l + m = k`, the kernel of the extension `P_k : W^{k,p}(E) → W^{l,p}(F)` of
`P` (`TauCeti.sectionWkpExtension`) is the image of the smooth kernel `ker P`: every solution
`u ∈ W^{k,p}(E)` of `P_k u = 0` is a smooth section. No measure on `M` or metric on `E` is
assumed: the proof chooses a finite measure with a smooth positive density and a smooth Hermitian
metric on `E`. -/
theorem ker_sectionWkpExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    (sectionWkpExtension A B P k l).ker =
      ((LinearMap.ker P).restrictScalars ℝ).map
        ((SobolevSection.ofContMDiffSection A volume p k).comp
          (ContMDiffSection.ofLE ENat.LEInfty.out)) := by
  have := A.compactSpace
  -- A finite measure with a smooth positive density.
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, hμ, _⟩ := exists_hasSmoothPositiveDensity (E := CoordinateSpace n) (M := M)
  -- A smooth real fibre metric on `E` invariant under multiplication by `i`, the real part of a
  -- smooth Hermitian metric.
  let : ∀ x, IsTopologicalAddGroup (E x) := VectorBundle.isTopologicalAddGroup ℝ V E
  let : ∀ x, ContinuousSMul ℝ (E x) := VectorBundle.continuousSMul ℝ V E
  let : ∀ x, ContinuousSMul ℂ (E x) := VectorBundle.continuousSMul ℂ V E
  obtain ⟨g, hg⟩ := exists_contMDiffRiemannianMetric_inner_smul_I
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ⊤) (F := V) (V := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  obtain ⟨C, hC⟩ := exists_norm_sub_projectionL_le A B hμ hg hP hPe hp hp_top hkl
  ext u
  refine ⟨fun hu ↦ ?_, ?_⟩
  · -- `‖u - π u‖ ≤ C ‖P_k u‖ = 0`, so `u` is its projection onto the smooth kernel.
    have h := hC u
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hu
    rw [hu, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h ▸ Submodule.projectionL_apply_mem _ u
  · rintro ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.comp_apply,
      sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl.le,
      LinearMap.mem_ker.1 (Submodule.restrictScalars_mem ℝ _ _ |>.1 hv)]
    simp

end TauCeti.IsSectionClassicalElliptic
