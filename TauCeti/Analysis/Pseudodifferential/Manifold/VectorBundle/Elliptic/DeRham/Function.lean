/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.L2
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Function

/-!
# The complexified Hodge Laplacian on functions

Let `M` be a compact oriented manifold of positive dimension `m = k + 1`, modelled on `ℝⁿ`, with a
smooth Riemannian metric and its Riemannian volume. The complexified Hodge Laplacian `Δ_ℂ` of
complex-valued functions, the sections of `ℂ ⊗ Λ⁰ T*M`, is a formally self-adjoint elliptic
classical pseudodifferential operator of order `2`, so its realization `A` in `L²(ℂ ⊗ Λ⁰ T*M)` with
domain `H²(M; ℂ ⊗ Λ⁰ T*M)` (`Bundle.ContMDiffRiemannianMetric.complexifiedRealization`) is
self-adjoint with compact resolvent. It has an orthogonal projection `Π_A` onto its kernel and a
Green operator `G_A` (`LinearPMap.greenOperator`), which vanishes on `ker A` and inverts `A` on
`(ker A)ᗮ`. This file identifies these objects of the elliptic theory with those of the Hodge
theory of real functions, in degree `0`, where `Δ = d*d`. The intermediate degrees are treated in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.L2` and
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Green`.

A real function `u` is the complex function `1 ⊗ u` (`Bundle.ContMDiffRiemannianMetric.oneTmulLp`).

**The `L²` realization.** The Hilbert-space realization of `Δ = d*d` on real `L²` functions is
`(d_w)† d_w`, for the weak exterior derivative `d_w` (`TauCeti.L2Form.weakExtDeriv`). It is the
restriction of `A` to real functions: `(u, w)` lies on the graph of `(d_w)† d_w` exactly when
`(1 ⊗ u, 1 ⊗ w)` lies on the graph of `A`
(`TauCeti.L2Form.mem_graph_adjointComp_weakExtDeriv_iff_mem_graph_complexifiedRealization`). So its
domain consists of the real functions of Sobolev class `H²`
(`TauCeti.L2Form.mem_domain_adjointComp_weakExtDeriv_iff`), and the weakly closed functions are the
real part of `ker A`
(`TauCeti.L2Form.oneTmulLp_mem_ker_complexifiedRealization_iff_mem_ker_weakExtDeriv`). This applies
the uniqueness of self-adjoint realizations of real elliptic operators
(`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`) to `(d_w)† d_w`, which is self-adjoint
(`TauCeti.L2Form.isSelfAdjoint_adjointComp_weakExtDeriv`) and agrees with `Δ` on smooth functions
(`TauCeti.L2Form.toLp_mem_graph_adjointComp_weakExtDeriv`).

**The harmonic projection and the Green operator.** The Hodge theory of smooth real functions
consists of the harmonic projection `H` (`TauCeti.harmonicProjectionZero`), onto the locally
constant functions along the coexact ones, and the Green operator `G`
(`TauCeti.greenOperatorZero`), for which `G φ` is the smooth function with `H (G φ) = 0` and
`Δ (G φ) = φ - H φ`. The transfer lemmas
`TauCeti.starProjection_ker_complexifiedRealization_oneTmulLp_of_mem` and
`TauCeti.greenOperator_complexifiedRealization_oneTmulLp`, applied to `(d_w)† d_w`, give:

* `Π_A (1 ⊗ u) = 1 ⊗ Π u` for every real `L²` function `u`, where `Π` is the orthogonal projection
  onto the weakly closed functions
  (`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_zero`), and
  `Π_A (1 ⊗ φ) = 1 ⊗ H φ` for every smooth function `φ`
  (`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form_zero`), since the
  class of `H φ` is the orthogonal projection of the class of `φ`
  (`TauCeti.toL2Form_harmonicProjectionZero`);
* `G_A (1 ⊗ φ) = 1 ⊗ G φ` for every smooth function `φ`
  (`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form_zero`);
* `1 ⊗ φ` lies in `ker A` exactly when the smooth function `φ` is harmonic, that is locally
  constant
  (`TauCeti.L2Form.oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff_mem_harmonicForms`).

So the elliptic theory of `Δ_ℂ` on functions and the Hodge theory of real functions have the same
harmonic functions, harmonic projection and Green operator.

The complexified fibres `ℂ ⊗ Λ⁰ T*M` carry the Hermitian structure of the complexified Gram
metric through local instances of this file, the instances that the `letI`s of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.Real` provide.

## Main results

* `TauCeti.L2Form.mem_graph_adjointComp_weakExtDeriv_iff_mem_graph_complexifiedRealization`: the
  `L²` Hodge Laplacian `(d_w)† d_w` of functions is the restriction to real functions of the
  realization of `Δ_ℂ`.
* `TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form_zero`,
  `TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form_zero`: the kernel
  projection and the Green operator of the realization of `Δ_ℂ` restrict to the harmonic projection
  and the Green operator of smooth functions.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  §§6.8–6.10 (the harmonic projection and the Green operator of the Hodge Laplacian).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter I, §8 (elliptic operators on a compact manifold as self-adjoint operators in `L²`).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct InnerProductSpace Distributions
  TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

local instance instIsContinuousRiemannianBundleTangentSpaceDeRhamFunction :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

namespace L2Form

local notation "gram(" k ")" => alternatingFormRiemannianMetric (CoordinateSpace n) I₀
  (TangentSpace I₀ : M → Type _) ∞ k

/-- The real function `u` as the complex function `1 ⊗ u`, through the smooth Gram metric. -/
local notation "oneTmul(" k ", " u ")" => Bundle.ContMDiffRiemannianMetric.oneTmulLp gram(k)
  (riemannianVolume I₀ M) 2
  (WithFiberMetric.lpSectionCongr (riemannianVolume I₀ M) 2
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞)) u)

/-- The fibres of `ℂ ⊗ Λᵏ T*M` carry the norm of the complexified Gram metric. -/
local instance instNormedAddCommGroupComplexifiedFunction (k : ℕ) (x : M) :
    NormedAddCommGroup (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] ℝ)) :=
  (gram(k)).complexificationNormedAddCommGroup x

/-- The fibres of `ℂ ⊗ Λᵏ T*M` carry the Hermitian inner product of the complexified Gram
metric. -/
local instance instInnerProductSpaceComplexifiedFunction (k : ℕ) (x : M) :
    InnerProductSpace ℂ (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] ℝ)) :=
  (gram(k)).complexificationInnerProductSpace x

/-- The norm of the complexified Gram metric is continuous on the total space of
`ℂ ⊗ Λᵏ T*M`. -/
local instance instContinuousFiberNormComplexifiedFunction (k : ℕ) :
    ContinuousFiberNorm (Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] ℝ)) :=
  (gram(k)).continuousFiberNorm_complexification

variable {m k : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hl : 0 + 1 + k = m) (hl' : 0 + (k + 1) = m)

/-- **The `L²` Hodge Laplacian of functions extends the Hodge Laplacian of smooth sections.** On an
oriented Riemannian manifold of dimension `m = k + 1`, the class in `L²Ω⁰(M)` of a smooth section
`s` of `Λ⁰ T*M` lies in the domain of `(d_w)† d_w`, which sends it to the class of
`Δ s = d* d s`. -/
theorem toLp_mem_graph_adjointComp_weakExtDeriv
    (s : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] ℝ⟯) :
    (WithFiberMetric.toLp (riemannianVolume I₀ M) 2 (formMetric I₀ M 0) s,
      WithFiberMetric.toLp (riemannianVolume I₀ M) 2 (formMetric I₀ M 0)
        (hodgeLaplacianSection o hl' s)) ∈
      (weakExtDeriv o hl).adjointComp.graph := by
  have h := toL2Form_mem_graph_adjointComp_weakExtDeriv_zero o hl hl'
    (compactlySupportedForms.ofCompactSpace I₀ M 0 (SmoothBundleForm.ofContMDiffSection s))
  have hΔ : compactlySupportedForms.hodgeLaplacian o hl'
      (compactlySupportedForms.ofCompactSpace I₀ M 0 (SmoothBundleForm.ofContMDiffSection s)) =
      compactlySupportedForms.ofCompactSpace I₀ M 0
        (SmoothBundleForm.ofContMDiffSection (hodgeLaplacianSection o hl' s)) :=
    Subtype.ext (by rw [compactlySupportedForms.coe_hodgeLaplacian,
      compactlySupportedForms.coe_ofCompactSpace, compactlySupportedForms.coe_ofCompactSpace,
      ofContMDiffSection_hodgeLaplacianSection])
  rwa [hΔ, compactlySupportedForms.toL2Form_ofCompactSpace_ofContMDiffSection,
    compactlySupportedForms.toL2Form_ofCompactSpace_ofContMDiffSection] at h

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ))
    (π (Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ))
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin 0]→L[ℝ] ℝ)))
  [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ (Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ)))
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

/-! ### The `L²` realization -/

/-- **The `L²` Hodge Laplacian of functions is the realization of the complexified Hodge
Laplacian.** On a compact oriented Riemannian manifold of dimension `m = k + 1`, a pair `(u, w)` of
real `L²` functions lies on the graph of `(d_w)† d_w` exactly when `(1 ⊗ u, 1 ⊗ w)` lies on the
graph of the realization of the complexified Hodge Laplacian `Δ_ℂ` on `L²(ℂ ⊗ Λ⁰ T*M)` with domain
`H²(M; ℂ ⊗ Λ⁰ T*M)`. -/
theorem mem_graph_adjointComp_weakExtDeriv_iff_mem_graph_complexifiedRealization
    {u w : L2Form I₀ M 0} :
    (u, w) ∈ (weakExtDeriv o hl).adjointComp.graph ↔
      (oneTmul(0, u), oneTmul(0, w)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hl') zero_le_two).graph :=
  mem_graph_iff_mem_graph_complexifiedRealization
    hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakExtDeriv o hl)
    (toLp_mem_graph_adjointComp_weakExtDeriv o hl hl')

/-- **The domain of the `L²` Hodge Laplacian of functions is `H²`.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, a real `L²` function `u` lies in the domain of
`(d_w)† d_w` exactly when `1 ⊗ u` lies in the Sobolev space `H²(M; ℂ ⊗ Λ⁰ T*M)`, the domain of the
realization of the complexified Hodge Laplacian. -/
theorem mem_domain_adjointComp_weakExtDeriv_iff {u : L2Form I₀ M 0} :
    u ∈ (weakExtDeriv o hl).adjointComp.domain ↔ (oneTmul(0, u)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hl') zero_le_two).domain :=
  mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization
    hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakExtDeriv o hl)
    (toLp_mem_graph_adjointComp_weakExtDeriv o hl hl')

/-- **The weakly closed functions are the real part of the kernel of the realization of `Δ_ℂ`.**
On a compact oriented Riemannian manifold of dimension `m = k + 1`, a real `L²` function `u` is
weakly closed exactly when `1 ⊗ u` lies in the kernel of the realization of the complexified Hodge
Laplacian on `L²(ℂ ⊗ Λ⁰ T*M)`. -/
theorem oneTmulLp_mem_ker_complexifiedRealization_iff_mem_ker_weakExtDeriv
    {u : L2Form I₀ M 0} :
    oneTmul(0, u) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hl') zero_le_two).ker ↔
      u ∈ (weakExtDeriv o hl).ker := by
  rw [← ker_adjointComp_weakExtDeriv o hl]
  exact TauCeti.oneTmulLp_mem_ker_complexifiedRealization_iff
    hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakExtDeriv o hl)
    (toLp_mem_graph_adjointComp_weakExtDeriv o hl hl')

/-! ### The harmonic functions and the harmonic projection -/

/-- **The kernel of the realization of `Δ_ℂ` on smooth real functions.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, the complex function `1 ⊗ φ`, for a smooth real
function `φ`, lies in the kernel of the realization of the complexified Hodge Laplacian on
`L²(ℂ ⊗ Λ⁰ T*M)` exactly when `φ` is harmonic, that is locally constant. -/
theorem oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff_mem_harmonicForms
    (φ : SmoothForm I₀ M ℝ 0) :
    oneTmul(0, compactlySupportedForms.toL2Form I₀ M 0
        (compactlySupportedForms.ofCompactSpace I₀ M 0 φ)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hl') zero_le_two).ker ↔
      φ ∈ harmonicForms o hl' := by
  have hl : 0 + 1 + k = m := by omega
  rw [oneTmulLp_mem_ker_complexifiedRealization_iff_mem_ker_weakExtDeriv o hl hl' he ψ t ρ hρ b hψ
    hρψ, toL2Form_mem_ker_weakExtDeriv_iff_mem_harmonicForms o hl' hl]

/-- **The kernel projection of the realization of `Δ_ℂ` on real functions.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, the orthogonal projection onto the kernel of the
realization of the complexified Hodge Laplacian on `L²(ℂ ⊗ Λ⁰ T*M)` sends `1 ⊗ u`, for a real
`L²` function `u`, to `1 ⊗ Π u`, where `Π` is the orthogonal projection onto the weakly closed
functions, the `L²` harmonic functions. -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_zero (u : L2Form I₀ M 0)
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hl') zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hl') zero_le_two).ker.starProjection (oneTmul(0, u)) =
      oneTmul(0, (weakExtDeriv o hl).ker.starProjection u) := by
  refine starProjection_ker_complexifiedRealization_oneTmulLp_of_mem
    hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakExtDeriv o hl)
    (toLp_mem_graph_adjointComp_weakExtDeriv o hl hl') ?_ ?_ <;>
  rw [ker_adjointComp_weakExtDeriv o hl]
  exacts [(weakExtDeriv o hl).ker.starProjection_apply_mem u,
    (weakExtDeriv o hl).ker.sub_starProjection_mem_orthogonal u]

/-- **The kernel projection of the realization of `Δ_ℂ` is the harmonic projection of functions.**
On a compact oriented Riemannian manifold of dimension `m = k + 1`, the orthogonal projection onto
the kernel of the realization of the complexified Hodge Laplacian on `L²(ℂ ⊗ Λ⁰ T*M)` sends
`1 ⊗ φ`, for a smooth real function `φ`, to `1 ⊗ H φ`, where `H` is the harmonic projection of
smooth functions (`TauCeti.harmonicProjectionZero`). -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form_zero
    (φ : SmoothForm I₀ M ℝ 0)
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hl') zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hl') zero_le_two).ker.starProjection
        (oneTmul(0, compactlySupportedForms.toL2Form I₀ M 0
          (compactlySupportedForms.ofCompactSpace I₀ M 0 φ))) =
      oneTmul(0, compactlySupportedForms.toL2Form I₀ M 0
        (compactlySupportedForms.ofCompactSpace I₀ M 0 (harmonicProjectionZero o hl' φ))) := by
  have hl : 0 + 1 + k = m := by omega
  rw [toL2Form_harmonicProjectionZero o hl' hl]
  exact starProjection_ker_complexifiedRealization_oneTmulLp_zero o hl hl' he ψ t ρ hρ b hψ hρψ _

/-! ### The Green operator -/

/-- **The Green operator of the realization of `Δ_ℂ` on real functions.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, let `w` be a real `L²` function in the domain of the
`L²` Hodge Laplacian `(d_w)† d_w`, orthogonal to the weakly closed functions, such that
`f - (d_w)† d_w w` is weakly closed. Then the Green operator of the realization of the complexified
Hodge Laplacian on `L²(ℂ ⊗ Λ⁰ T*M)` sends `1 ⊗ f` to `1 ⊗ w`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp_zero {f : L2Form I₀ M 0}
    (w : (weakExtDeriv o hl).adjointComp.domain)
    (hw : (w : L2Form I₀ M 0) ∈ (weakExtDeriv o hl).kerᗮ)
    (hf : f - (weakExtDeriv o hl).adjointComp w ∈ (weakExtDeriv o hl).ker)
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hl') zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hl') zero_le_two)) :
    LinearPMap.greenOperator _ hA hc (oneTmul(0, f)) = oneTmul(0, (w : L2Form I₀ M 0)) := by
  rw [← ker_adjointComp_weakExtDeriv o hl] at hw hf
  exact TauCeti.greenOperator_complexifiedRealization_oneTmulLp
    hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakExtDeriv o hl)
    (toLp_mem_graph_adjointComp_weakExtDeriv o hl hl') w hw hf hA hc

/-- **The Green operator of the realization of `Δ_ℂ` is the Green operator of smooth functions.**
On a compact oriented Riemannian manifold of dimension `m = k + 1`, the Green operator of the
realization of the complexified Hodge Laplacian on `L²(ℂ ⊗ Λ⁰ T*M)` sends `1 ⊗ φ`, for a smooth
real function `φ`, to `1 ⊗ G φ`, where `G` is the Green operator of smooth functions
(`TauCeti.greenOperatorZero`): `G φ` is the smooth function with zero harmonic projection and
`Δ (G φ) = φ - H φ`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp_toL2Form_zero
    (φ : SmoothForm I₀ M ℝ 0)
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hl') zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(0) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hl') zero_le_two)) :
    LinearPMap.greenOperator _ hA hc
        (oneTmul(0, compactlySupportedForms.toL2Form I₀ M 0
          (compactlySupportedForms.ofCompactSpace I₀ M 0 φ))) =
      oneTmul(0, compactlySupportedForms.toL2Form I₀ M 0
        (compactlySupportedForms.ofCompactSpace I₀ M 0 (greenOperatorZero o hl' φ))) := by
  have hl : 0 + 1 + k = m := by omega
  have hG := toL2Form_greenOperatorZero_mem_graph_adjointComp_weakExtDeriv o hl' hl φ
  refine greenOperator_complexifiedRealization_oneTmulLp_zero o hl hl' he ψ t ρ hρ b hψ hρψ
    ⟨_, LinearPMap.mem_domain_of_mem_graph hG⟩
    (toL2Form_greenOperatorZero_mem_orthogonal_ker_weakExtDeriv o hl' hl φ) ?_ hA hc
  -- `φ - Δ (G φ)` is the class of the harmonic function `H φ`.
  rw [← (LinearPMap.image_iff _).2 hG, sub_sub_cancel,
    toL2Form_mem_ker_weakExtDeriv_iff_mem_harmonicForms o hl' hl]
  exact (harmonicProjectionZero o hl' φ).property

end L2Form

end TauCeti
