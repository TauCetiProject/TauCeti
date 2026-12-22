/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Regularity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.BesselPotential
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.KernelProjection.SobolevSection
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Wkp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Cutoff
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CriticalEmbedding.Infinity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CriticalEmbedding.Smooth
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Elliptic estimates and regularity between bundles on `W^{k,p}`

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
solution `u ∈ W^{k,p}(E)` of `P_k u = 0` is a smooth section. The range of `P_k` is closed: by the
estimate `P_k` is antilipschitz on the closed subspace of elements orthogonal to `ker P`, which
together with the kernel of `P_k` spans `W^{k,p}(E)` (`Submodule.map_eq_range_iff`). These two
statements involve neither `μ` nor the metric, and hold without them: their proofs choose both, as
they always exist on a compact manifold.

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

Solutions in `W^{k,p}(E)` are as regular as the equation allows, in the number of derivatives and
in the integrability exponent:

* if `P_k u` lies in `W^{l+d,p}(F)`, then `u` lies in `W^{k+d,p}(E)`;
* if `u ∈ W^{k,q}(E)` and `P_k u` lies in `W^{l,p}(F)` for `1 < q ≤ p < ∞`, then `u` lies in
  `W^{k,p}(E)`.

Both follow from a parametrix `Q` of order `-m` with `R = Q ∘ P - 1` of order `-∞`
(`exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators`, in the namespace
`TauCeti.IsSectionClassicalElliptic`).
The extensions of `Q`, `P` and `R` to the `W^{k,p}` spaces compose as the operators do, so
`u = Q_l (P_k u) - R_k u`. The first term inherits the regularity of `P_k u`, gaining `m` orders,
and the second lies in `W^{k+r,q}(E)` for every `r`. For `r = n` the critical Sobolev embedding
`W^{n+k,1}(E) ⊆ W^{k,∞}(E)` (`TauCeti.SobolevSection.exists_continuousLinearMap_top_of_finrank_le`)
places it in `W^{k,∞}(E) ⊆ W^{k,p}(E)` for every `p`, on the compact manifold `M`.
Iterating these statements is the bootstrap of nonlinear elliptic equations, in which `P_k u` is a
nonlinear expression in `u` whose regularity improves with that of `u`. Iterated in the number of
derivatives, they show that a solution with smooth `P_k u` is smooth.

The same parametrix makes `P_k` a **Fredholm operator**. The composite `Q_l ∘ P_k - 1` is the
extension of `R`, which maps `W^{k,p}(E)` into `W^{k+1,p}(E)`, followed by the inclusion
`W^{k+1,p}(E) ⊆ W^{k,p}(E)`, which is compact by Rellich's theorem
(`TauCeti.SobolevSection.isCompactOperator_lowerOrdersL`); likewise for `P_k ∘ Q_l - 1`, and
Atkinson's criterion (`ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one`) applies.
Its index is that of `P` on smooth sections, read over `ℝ`: the smooth sections include densely into
the Sobolev spaces, compatibly with `P` and `P_k`, and a solution of `P_k u = f` with `f` smooth is
smooth, so the kernels and the cokernels correspond (`LinearMap.index_eq_of_regularity`). As the
Sobolev spaces are real Banach spaces, the index of `P_k` is `2 * P.index`, whatever `k`, `p` and
the atlases.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_norm_ofContMDiffSection_le_of_integral_inner_eq_zero`:
  `‖u‖_{W^{k,p}} ≤ C ‖P u‖_{W^{l,p}}` for smooth sections `u` orthogonal to the kernel, when
  `k ≤ l + m`.
* `exists_norm_le_mul_norm_sectionWkpExtension_of_integralInnerL_eq_zero`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: `‖u‖_{W^{k,p}} ≤ C ‖P_k u‖_{W^{l,p}}` for every
  `u ∈ W^{k,p}(E)` orthogonal to the kernel, when `l + m = k`.
* `TauCeti.IsSectionClassicalElliptic.ker_sectionWkpExtension`: the kernel of `P_k` is the image of
  the smooth kernel `ker P`, with no measure or metric assumed.
* `TauCeti.IsSectionClassicalElliptic.isClosed_range_sectionWkpExtension`: the range of `P_k` is
  closed, with no measure or metric assumed.
* `exists_lowerOrdersL_eq_of_sectionWkpExtension_eq_lowerOrdersL` and
  `exists_lowerOrderL_eq_of_sectionWkpExtension_eq_lowerOrderL`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: if `P_k u ∈ W^{l+d,p}(F)`, then `u ∈ W^{k+d,p}(E)`.
* `exists_ofExponentLEL_eq_of_sectionWkpExtension_eq_ofExponentLEL`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: if `u ∈ W^{k,q}(E)` and `P_k u ∈ W^{l,p}(F)` for
  `1 < q ≤ p < ∞`, then `u ∈ W^{k,p}(E)`.
* `exists_ofContMDiffSection_eq_of_sectionWkpExtension_eq_ofContMDiffSection`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: if `P_k u` is smooth, then so is `u`.
* `TauCeti.IsSectionClassicalElliptic.isFredholm_sectionWkpExtension`: `P_k` is Fredholm.
* `TauCeti.IsSectionClassicalElliptic.index_sectionWkpExtension`: the index of `P_k` is
  `2 * P.index`, twice the complex index of `P` on smooth sections.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II, (3.1)–(3.8)
  (the `H^{s,p}` elliptic estimates).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 5, §§1 and 9
  (the elliptic estimate on the orthogonal complement of the kernel on a compact manifold).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture II,
  (5.1)–(5.8) (the parametrix bootstrap of regularity for nonlinear elliptic equations).
* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the Fredholm property from a two-sided parametrix, and the
  independence of the index from the Sobolev order).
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

/-- The range of `P_k` is closed, given a measure and a fibre metric on `E`: it is the image of
the elements orthogonal to the smooth kernel of `P`, on which the elliptic estimate holds without
lower-order term. -/
private theorem isClosed_range_sectionWkpExtension_of_metric
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    IsClosed ((sectionWkpExtension (p := p) A B P k l).range :
      Set (SobolevSection B volume p l)) := by
  have hT := isTopCompl_map_ker_ofContMDiffSection_comp_ofLE (A := A) (μ := volume) (p := p)
    (k := k) hμ.isPositiveDensityMeasure hP hPe
  obtain ⟨C, hC⟩ :=
    exists_norm_le_mul_norm_sectionWkpExtension_of_integralInnerL_eq_zero A B hμ hE hP hPe hp hp_top
      hkl
  -- The elements `N` of `W^{k,p}(E)` orthogonal to the smooth kernel form a closed subspace.
  set N := ⨅ v : (LinearMap.ker P).restrictScalars ℝ,
    (SobolevSection.integralInnerL A volume p k hμ.isPositiveDensityMeasure
      (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)).ker
  have : CompleteSpace N := hT.isClosed'.completeSpace_coe
  -- `P_k` is antilipschitz on `N`.
  set L := (sectionWkpExtension (p := p) A B P k l).domRestrict N
  have hL : AntilipschitzWith C.toNNReal L := by
    refine AddMonoidHomClass.antilipschitz_of_bound L fun u ↦ ?_
    have hu := hC u fun v hv ↦ LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 u.property ⟨v, hv⟩)
    exact hu.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (norm_nonneg _))
  -- Its image is the range of `P_k`, since `N` and the smooth kernel, which `P_k` kills, span
  -- `W^{k,p}(E)`.
  have hrange : (L : N →ₗ[ℝ] SobolevSection B volume p l).range =
      (sectionWkpExtension (p := p) A B P k l).range := by
    rw [ContinuousLinearMap.toLinearMap_domRestrict, LinearMap.range_domRestrict,
      Submodule.map_eq_range_iff]
    refine hT.isCompl.codisjoint.symm.mono_right ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.comp_apply,
      sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl.le,
      LinearMap.mem_ker.1 (Submodule.restrictScalars_mem ℝ _ _ |>.1 hv)]
    simp
  rw [← hrange, LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  exact hL.isClosed_range
    ((sectionWkpExtension A B P k l).uniformContinuous.comp uniformContinuous_subtypeVal)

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

/-- Reduces a statement involving neither a measure on `M` nor a metric on `E` to the case of a
finite Borel measure with a smooth positive density and a smooth real fibre metric on `E` invariant
under multiplication by `i`, the real part of a smooth Hermitian metric: on a compact manifold both
exist. -/
private theorem of_forall_metric [CompactSpace M] {motive : Prop}
    (h : ∀ [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ],
      HasSmoothPositiveDensity (CoordinateSpace n) μ →
      ∀ [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)] [RiemannianBundle E]
        [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
        [IsContinuousRiemannianBundle V E],
        (∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫) → motive) :
    motive := by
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
  exact h μ hμ hg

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
  refine of_forall_metric (n := n) (V := V) (E := E) ?_
  intro _ _ μ _ hμ _ _ _ _ _ hg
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

/-- **The range of `P_k` is closed.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m`, and let `1 < p < ∞`. For natural numbers `k`,
`l` with `l + m = k`, the range of the extension `P_k : W^{k,p}(E) → W^{l,p}(F)` of `P`
(`TauCeti.sectionWkpExtension`) is closed. No measure on `M` or metric on `E` is assumed. -/
theorem isClosed_range_sectionWkpExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    IsClosed ((sectionWkpExtension (p := p) A B P k l).range :
      Set (SobolevSection B volume p l)) := by
  have := A.compactSpace
  refine of_forall_metric (n := n) (V := V) (E := E) ?_
  intro _ _ μ _ hμ _ _ _ _ _ hg
  exact isClosed_range_sectionWkpExtension_of_metric A B hμ hg hP hPe hp hp_top hkl


/-- **The parametrix identity on `W^{k,p}`.** Let `Q : Γ(F) → Γ(E)` be a classical
pseudodifferential operator of order `-m` with `R = Q ∘ P - 1` of order `-d`. For `1 < p < ∞` and
`l + m = k`, every `u ∈ W^{k,p}(E)` is `Q_l (P_k u) - R_k u`, where the `W^{k+d,p}` element `R_k u`
is read in `W^{k,p}`. -/
private theorem sectionWkpExtension_sub_lowerOrdersL_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m)) (d : ℕ)
    (hR : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-d))
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) (u : SobolevSection A volume p k) :
    sectionWkpExtension B A Q l k (sectionWkpExtension A B P k l u) -
        A.sectionChartData.lowerOrdersL volume p k d
          (sectionWkpExtension A A (Q ∘ₗ P - LinearMap.id) k (k + d) u) = u := by
  have hQP : Q ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators 0 := by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators hQ hP
  rw [sectionWkpExtension_comp_apply A B A hQ hP hp hp_top hkl.le (by linarith),
    lowerOrdersL_sectionWkpExtension_apply A A hR hp hp_top d (by push_cast; linarith),
    sectionWkpExtension_sub A A hQP id_mem_sectionClassicalPseudodifferentialOperators hp hp_top
      (by simp), sectionWkpExtension_id A hp hp_top]
  simp

/-- **Elliptic regularity on `W^{k,p}`: gaining derivatives.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, let
`1 < p < ∞`, and let `l + m = k` for natural numbers `k`, `l`. If `u ∈ W^{k,p}(E)` and
`P_k u ∈ W^{l,p}(F)` lies in `W^{l+d,p}(F)`, that is, it is `g ∈ W^{l+d,p}(F)` with its `d`
highest derivatives forgotten, then `u` lies in `W^{k+d,p}(E)`: it is some `u' ∈ W^{k+d,p}(E)` with
its `d` highest derivatives forgotten, and `P_{k+d} u' = g`. Here
`P_k : W^{k,p}(E) → W^{l,p}(F)` is the extension of `P` (`TauCeti.sectionWkpExtension`). -/
theorem exists_lowerOrdersL_eq_of_sectionWkpExtension_eq_lowerOrdersL
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) {u : SobolevSection A volume p k}
    (d : ℕ) {g : SobolevSection B volume p (l + d)}
    (hu : sectionWkpExtension A B P k l u = B.sectionChartData.lowerOrdersL volume p l d g) :
    ∃ u' : SobolevSection A volume p (k + d),
      A.sectionChartData.lowerOrdersL volume p k d u' = u ∧
        sectionWkpExtension A B P (k + d) (l + d) u' = g := by
  have := A.compactSpace
  -- A parametrix `Q` with `R = Q ∘ P - 1` of order `-∞`, hence of order `-d`: then
  -- `u = Q_l (P_k u) - R_k u = Q_l g - R_k u` with both terms in `W^{k+d,p}(E)`.
  obtain ⟨Q, hQ, -, hQP⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (-((d : ℕ) : ℝ)) hQP
  have hu' : A.sectionChartData.lowerOrdersL volume p k d
      (sectionWkpExtension B A Q (l + d) (k + d) g -
        sectionWkpExtension A A (Q ∘ₗ P - LinearMap.id) k (k + d) u) = u := by
    rw [map_sub, lowerOrdersL_sectionWkpExtension_apply B A hQ hp hp_top d (by push_cast; linarith),
      ← sectionWkpExtension_lowerOrdersL_apply B A hQ hp hp_top d (by linarith), ← hu]
    exact sectionWkpExtension_sub_lowerOrdersL_eq A B hP hQ d hR hp hp_top hkl u
  refine ⟨_, hu', B.sectionChartData.lowerOrdersL_injective volume p l d ?_⟩
  rw [lowerOrdersL_sectionWkpExtension_apply A B hP hp hp_top d (by push_cast; linarith),
    ← sectionWkpExtension_lowerOrdersL_apply A B hP hp hp_top d hkl.le, hu', hu]

/-- **Elliptic regularity on `W^{k,p}`: gaining one derivative.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, let
`1 < p < ∞`, and let `l + m = k` for natural numbers `k`, `l`. If `u ∈ W^{k,p}(E)` and
`P_k u ∈ W^{l,p}(F)` lies in `W^{l+1,p}(F)`, that is, it is `g ∈ W^{l+1,p}(F)` with its highest
derivative forgotten, then `u` lies in `W^{k+1,p}(E)`: it is some `u' ∈ W^{k+1,p}(E)` with its
highest derivative forgotten, and `P_{k+1} u' = g`. This is the case `d = 1` of
`exists_lowerOrdersL_eq_of_sectionWkpExtension_eq_lowerOrdersL`. -/
theorem exists_lowerOrderL_eq_of_sectionWkpExtension_eq_lowerOrderL
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) {u : SobolevSection A volume p k}
    {g : SobolevSection B volume p (l + 1)}
    (hu : sectionWkpExtension A B P k l u = B.sectionChartData.lowerOrderL volume p l g) :
    ∃ u' : SobolevSection A volume p (k + 1), A.sectionChartData.lowerOrderL volume p k u' = u ∧
      sectionWkpExtension A B P (k + 1) (l + 1) u' = g := by
  rw [← SectionChartData.lowerOrdersL_one] at hu ⊢
  exact exists_lowerOrdersL_eq_of_sectionWkpExtension_eq_lowerOrdersL A B hP hPe hp hp_top hkl 1 hu

/-- **Elliptic regularity on `W^{k,p}`: gaining integrability.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, let
`1 < q ≤ p < ∞`, and let `l + m = k` for natural numbers `k`, `l`. If `u ∈ W^{k,q}(E)` and
`P_k u ∈ W^{l,q}(F)` lies in `W^{l,p}(F)`, that is, it is `g ∈ W^{l,p}(F)` read in `W^{l,q}(F)`,
then `u` lies in `W^{k,p}(E)`: it is some `u' ∈ W^{k,p}(E)` read in `W^{k,q}(E)`, and `P_k u' = g`.
Here `P_k` is the extension of `P` (`TauCeti.sectionWkpExtension`) at the respective exponent. -/
theorem exists_ofExponentLEL_eq_of_sectionWkpExtension_eq_ofExponentLEL
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 < q) (hqp : q ≤ p) (hp_top : p ≠ ⊤) {k l : ℕ}
    (hkl : l + m = k) {u : SobolevSection A volume q k} {g : SobolevSection B volume p l}
    (hu : sectionWkpExtension A B P k l u = B.sectionChartData.ofExponentLEL volume l hqp g) :
    ∃ u' : SobolevSection A volume p k, A.sectionChartData.ofExponentLEL volume k hqp u' = u ∧
      sectionWkpExtension A B P k l u' = g := by
  have := A.compactSpace
  have hq_top : q ≠ ⊤ := ne_top_of_le_ne_top hp_top hqp
  -- A parametrix `Q` with `R = Q ∘ P - 1` of order `-∞`, hence of order `-n`.
  obtain ⟨Q, hQ, -, hQP⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (-((n : ℕ) : ℝ)) hQP
  -- The critical Sobolev embedding gives `W^{k+n,q}(E) ⊆ W^{k,∞}(E) ⊆ W^{k,p}(E)`.
  obtain ⟨S, hS⟩ :=
    SobolevSection.exists_continuousLinearMap_ofExponentLEL_eq_lowerOrdersL_of_finrank_le (A := A)
      (k := n) (by simp) k hqp
  -- `u = Q_l (P_k u) - R_k u = Q_l g - R_k u`, where `R_k u` lies in
  -- `W^{k+n,q}(E) ⊆ W^{k,p}(E)`.
  have hu' : A.sectionChartData.ofExponentLEL volume k hqp
      (sectionWkpExtension B A Q l k g -
        S (sectionWkpExtension A A (Q ∘ₗ P - LinearMap.id) k (k + n) u)) = u := by
    rw [map_sub, hS, ofExponentLEL_sectionWkpExtension_apply B A hQ hq hp_top hqp (by linarith),
      ← hu]
    exact sectionWkpExtension_sub_lowerOrdersL_eq A B hP hQ n hR hq hq_top hkl u
  refine ⟨_, hu', SectionChartData.ofExponentLEL_injective (C := B.sectionChartData) hqp ?_⟩
  rw [ofExponentLEL_sectionWkpExtension_apply A B hP hq hp_top hqp hkl.le, hu', hu]

/-- **Smooth data give smooth solutions on `W^{k,p}`.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, let
`1 < p < ∞`, and let `l + m = k` for natural numbers `k`, `l`. If `u ∈ W^{k,p}(E)` and
`P_k u ∈ W^{l,p}(F)` is the Sobolev class of a smooth section `f` of `F`, then `u` is the Sobolev
class of a smooth section of `E`. Here `P_k` is the extension of `P`
(`TauCeti.sectionWkpExtension`). -/
theorem exists_ofContMDiffSection_eq_of_sectionWkpExtension_eq_ofContMDiffSection
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) {u : SobolevSection A volume p k}
    {f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hu : sectionWkpExtension A B P k l u = SobolevSection.ofContMDiffSection B volume p l
      (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out f)) :
    ∃ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      SobolevSection.ofContMDiffSection A volume p k
        (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out s) = u := by
  -- `u` lifts to every order `k + d`, since `P_k u` lifts to every order `l + d`.
  obtain ⟨s, hs⟩ := (SobolevSection.exists_eq_ofContMDiffSection_iff_forall_exists_lowerOrdersL_eq
    u).2 fun d ↦ by
      obtain ⟨u', hu', -⟩ := exists_lowerOrdersL_eq_of_sectionWkpExtension_eq_lowerOrdersL A B hP
        hPe hp hp_top hkl (u := u) d (g := SobolevSection.ofContMDiffSection B volume p (l + d)
          (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out f)) (by
        rw [hu]
        simp only [ContMDiffSection.ofLE_eq_mk, SobolevSection.lowerOrdersL_ofContMDiffSection,
          ContMDiffSection.coeFn_mk])
      exact ⟨u', hu'⟩
  exact ⟨s, by rw [ContMDiffSection.ofLE_eq_mk, hs]⟩

/-! ### The Fredholm property on `W^{k,p}` -/

/-- **A parametrix inverts the `W^{k,p}` extension up to a compact operator.** Let
`Q : Γ(F) → Γ(E)` be a classical pseudodifferential operator of order `-m` with `Q ∘ P - 1` of
order `-∞`. On a compact manifold, for `1 < p < ∞` and `l + m = k`, the composite
`Q_l ∘ P_k - 1` of the extensions is a compact operator on `W^{k,p}(E)`: it is the extension
`W^{k,p}(E) → W^{k+1,p}(E)` of `Q ∘ P - 1` followed by the inclusion `W^{k+1,p}(E) ⊆ W^{k,p}(E)`,
which is compact by Rellich's theorem. -/
private theorem isCompactOperator_sectionWkpExtension_comp_sub_one
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m))
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionSmoothingPseudodifferentialOperators)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    IsCompactOperator ((sectionWkpExtension B A Q l k).comp (sectionWkpExtension A B P k l) - 1 :
      SobolevSection A volume p k →L[ℝ] SobolevSection A volume p k) := by
  have := A.compactSpace
  have hR :=
    sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (-((1 : ℕ) : ℝ)) hQP
  convert (SobolevSection.isCompactOperator_lowerOrdersL A volume p k 0).comp_clm
    (sectionWkpExtension A A (Q ∘ₗ P - LinearMap.id) k (k + 1)) using 1
  funext u
  -- The parametrix identity `u = Q_l (P_k u) - (Q ∘ P - 1)_k u`.
  have h := sectionWkpExtension_sub_lowerOrdersL_eq A B hP hQ 1 hR hp hp_top hkl u
  simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    Function.comp_apply]
  rw [sub_eq_iff_eq_add]
  exact (sub_eq_iff_eq_add.1 h).trans (add_comm _ _)

/-- **Elliptic operators between bundles are Fredholm on `W^{k,p}`.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, and let
`1 < p < ∞`. For natural numbers `k`, `l` with `l + m = k`, the extension
`P_k : W^{k,p}(E) → W^{l,p}(F)` of `P` (`TauCeti.sectionWkpExtension`) is a Fredholm operator. -/
theorem isFredholm_sectionWkpExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    (sectionWkpExtension A B P k l (p := p)).IsFredholm := by
  have := A.compactSpace
  -- A parametrix `Q` of order `-m`, inverting `P` on both sides up to operators of order `-∞`.
  obtain ⟨Q, hQ, hPQ, hQP⟩ :=
    hPe.exists_comp_sub_id_mem_sectionSmoothingPseudodifferentialOperators hP
  exact .of_isCompactOperator_comp_sub_one
    (isCompactOperator_sectionWkpExtension_comp_sub_one A B hP hQ hQP hp hp_top hkl)
    (isCompactOperator_sectionWkpExtension_comp_sub_one B A hQ (by rwa [neg_neg]) hPQ hp hp_top
      (by linarith))

/-- **The index of an elliptic operator on `W^{k,p}`.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, let
`1 < p < ∞`, and let `l + m = k` for natural numbers `k`, `l`. The index of the extension
`P_k : W^{k,p}(E) → W^{l,p}(F)` of `P` (`TauCeti.sectionWkpExtension`) is twice the index
`dim ker P - dim (Γ(F) ⧸ P Γ(E))` of `P` acting on smooth sections. The factor `2` is
`dim_ℝ ℂ`: the Sobolev spaces are real Banach spaces, so the index of `P_k` counts real
dimensions, while `P.index` counts complex ones. In particular the index of `P_k` does not depend
on `k`, on `p`, nor on the bundle atlases. -/
theorem index_sectionWkpExtension
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ ⊤) {k l : ℕ} (hkl : l + m = k) :
    (sectionWkpExtension A B P k l (p := p)).index = 2 * P.index := by
  rw [ContinuousLinearMap.index_def, ← Nat.cast_two (R := ℤ), ← Complex.finrank_real_complex,
    ← LinearMap.index_restrictScalars ℝ P]
  -- The smooth sections include into the Sobolev spaces, compatibly with `P` and `P_k`; a solution
  -- of `P_k u = f` with `f` smooth is smooth, and the range of the Fredholm operator `P_k` and the
  -- dense smooth sections together span `W^{l,p}(F)`.
  exact (LinearMap.index_eq_of_regularity
    (i := (SobolevSection.ofContMDiffSection A volume p k).comp
      (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out))
    (j := (SobolevSection.ofContMDiffSection B volume p l).comp
      (ContMDiffSection.ofLE (𝕜 := ℝ) ENat.LEInfty.out))
    (sectionWkpExtension_ofContMDiffSection A B hP hp hp_top hkl.le)
    (SobolevSection.ofContMDiffSection_comp_ofLE_injective A volume p k)
    (SobolevSection.ofContMDiffSection_comp_ofLE_injective B volume p l)
    (fun _ _ h ↦ exists_ofContMDiffSection_eq_of_sectionWkpExtension_eq_ofContMDiffSection A B hP
      hPe hp hp_top hkl h)
    ((isFredholm_sectionWkpExtension A B hP hPe hp hp_top hkl).range_sup_range_eq_top
      (SobolevSection.denseRange_ofContMDiffSection_comp_ofLE B volume p l hp_top))).symm

end TauCeti.IsSectionClassicalElliptic
