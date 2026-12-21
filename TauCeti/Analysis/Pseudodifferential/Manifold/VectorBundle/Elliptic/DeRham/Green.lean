/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.L2
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.TopDegree

/-!
# The harmonic projection and the Green operator of the complexified Hodge Laplacian

Let `M` be a compact oriented manifold of dimension `m`, modelled on `ℝⁿ`, with a smooth
Riemannian metric and its Riemannian volume, and let `0 < k + 1 ≤ m`. The complexified Hodge
Laplacian `Δ_ℂ` of `(k + 1)`-forms is a formally self-adjoint elliptic classical
pseudodifferential operator of order `2`, so its realization `A` in `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` with domain
`H²(M; ℂ ⊗ Λᵏ⁺¹ T*M)` (`Bundle.ContMDiffRiemannianMetric.complexifiedRealization`) is
self-adjoint with compact resolvent. It therefore has an orthogonal projection `Π_A` onto its
kernel and a Green operator `G_A` (`LinearPMap.greenOperator`), which vanishes on `ker A` and
inverts `A` on `(ker A)ᗮ`.

For `0 < k + 1 < m`, the Hodge theory of real forms has the same two objects, built without
pseudodifferential operators: the orthogonal projection onto the `L²` harmonic space `ℋᵏ⁺¹` of
weakly closed and weakly coclosed forms (`TauCeti.L2Form.harmonicSpace`), and, on smooth forms, the
harmonic projection `H` (`TauCeti.harmonicProjection`) and the Green operator `G`
(`TauCeti.greenOperator`), for which `G φ` is the smooth form with `H (G φ) = 0` and
`Δ (G φ) = φ - H φ`. This file shows that `Π_A` and `G_A` restrict to these on real forms, a real
form `u` being the complex form `1 ⊗ u` (`Bundle.ContMDiffRiemannianMetric.oneTmulLp`):

* `Π_A (1 ⊗ u) = 1 ⊗ Π u` for every real `L²` form `u`, where `Π` is the orthogonal projection
  onto `ℋᵏ⁺¹` (`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp`), and so
  `Π_A (1 ⊗ φ) = 1 ⊗ H φ` for every smooth form `φ`
  (`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form`);
* `G_A (1 ⊗ f) = 1 ⊗ w` whenever the real form `w` lies in the domain of the `L²` Hodge Laplacian
  `Δ` (`TauCeti.L2Form.hodgeLaplacian`), is orthogonal to `ℋᵏ⁺¹`, and solves `Δ w = f` up to an
  element of `ℋᵏ⁺¹`
  (`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp`), and so
  `G_A (1 ⊗ φ) = 1 ⊗ G φ` for every smooth form `φ`
  (`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form`).

In these degrees, the kernel of `A` contains `1 ⊗ φ`, for a smooth form `φ`, exactly when `φ` is
harmonic (`TauCeti.L2Form.oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff`). So the elliptic
theory of `Δ_ℂ` and the Hodge theory of real forms have the same harmonic forms, harmonic projection
and Green operator.

In these degrees, the proofs apply the transfer lemmas
`TauCeti.starProjection_ker_complexifiedRealization_oneTmulLp_of_mem` and
`TauCeti.greenOperator_complexifiedRealization_oneTmulLp` to the `L²` Hodge Laplacian, which is the
restriction of `A` to real forms
(`TauCeti.L2Form.mem_graph_hodgeLaplacian_iff_mem_graph_complexifiedRealization`), and whose kernel
is `ℋᵏ⁺¹` (`TauCeti.L2Form.ker_hodgeLaplacian`). For smooth forms, the `L²` class of `H φ` is the
orthogonal projection of the class of `φ` onto `ℋᵏ⁺¹` (`TauCeti.toL2Form_harmonicProjection`), and
the class of `w = G φ` satisfies the hypotheses on `w`: it is orthogonal to `ℋᵏ⁺¹`
(`TauCeti.toL2Form_greenOperator_mem_orthogonal_harmonicSpace`), and `Δ` sends it to the class of
`φ - H φ` (`TauCeti.toL2Form_greenOperator_mem_graph_hodgeLaplacian`).

**The top degree.** In the top degree `m = k + 1` every form is closed, and the Hodge theory of
real forms consists of the harmonic projection `H` (`TauCeti.harmonicProjectionTop`) and the Green
operator `G` (`TauCeti.greenOperatorTop`) of top forms, with `Δ = d d*`. The `L²` realization of
`Δ` is `(d*_w)† d*_w`, for the weak codifferential `d*_w`, whose kernel consists of the weakly
coclosed forms (`TauCeti.L2Form.ker_adjointComp_weakCodifferential`). The same transfer gives:

* `Π_A (1 ⊗ u) = 1 ⊗ Π u` for every real `L²` top form `u`, where `Π` is the orthogonal projection
  onto the weakly coclosed forms
  (`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_top`), and
  `Π_A (1 ⊗ φ) = 1 ⊗ H φ` for every smooth top form `φ`
  (`TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form_top`), since the
  class of `H φ` is the orthogonal projection of the class of `φ`
  (`TauCeti.toL2Form_harmonicProjectionTop`);
* `G_A (1 ⊗ φ) = 1 ⊗ G φ` for every smooth top form `φ`
  (`TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form_top`);
* `1 ⊗ φ` lies in `ker A` exactly when the smooth top form `φ` is harmonic
  (`TauCeti.L2Form.oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff_top`).

Degree `0` is not treated in this file: the comparison of `Π_A` and `G_A` with the harmonic
projection and the Green operator of smooth functions (`TauCeti.greenOperatorZero`), through the
`L²` realization `(d_w)† d_w`, is not done here.

The complexified fibres `ℂ ⊗ Λᵏ T*M` carry the Hermitian structure of the complexified Gram
metric through local instances of this file, the instances that the `letI`s of
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.Real` provide.

## Main results

* `TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp`,
  `TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form`: the projection
  onto the kernel of the realization of `Δ_ℂ` restricts to the orthogonal projection onto the `L²`
  harmonic space, and to the harmonic projection of smooth forms.
* `TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp`,
  `TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form`: its Green operator
  sends `1 ⊗ f` to `1 ⊗ w` for the solution `w ⊥ ℋᵏ⁺¹` of `Δ w = f - Π f`, and restricts to the
  Green operator of smooth forms.
* `TauCeti.L2Form.oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff`: its kernel contains a
  smooth real form exactly when the form is harmonic.
* `TauCeti.L2Form.starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form_top`,
  `TauCeti.L2Form.greenOperator_complexifiedRealization_oneTmulLp_toL2Form_top`: in the top degree,
  the kernel projection and the Green operator restrict to the harmonic projection and the Green
  operator of smooth top forms.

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

local instance instIsContinuousRiemannianBundleTangentSpaceDeRhamGreen :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

namespace L2Form

local notation "gram(" k ")" => alternatingFormRiemannianMetric (CoordinateSpace n) I₀
  (TangentSpace I₀ : M → Type _) ∞ k

/-- The real form `u` as the complex form `1 ⊗ u`, through the smooth Gram metric. -/
local notation "oneTmul(" k ", " u ")" => Bundle.ContMDiffRiemannianMetric.oneTmulLp gram(k)
  (riemannianVolume I₀ M) 2
  (WithFiberMetric.lpSectionCongr (riemannianVolume I₀ M) 2
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞)) u)

/-- The fibres of `ℂ ⊗ Λᵏ T*M` carry the norm of the complexified Gram metric. -/
local instance instNormedAddCommGroupComplexifiedForm (k : ℕ) (x : M) :
    NormedAddCommGroup (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] ℝ)) :=
  (gram(k)).complexificationNormedAddCommGroup x

/-- The fibres of `ℂ ⊗ Λᵏ T*M` carry the Hermitian inner product of the complexified Gram
metric. -/
local instance instInnerProductSpaceComplexifiedForm (k : ℕ) (x : M) :
    InnerProductSpace ℂ (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] ℝ)) :=
  (gram(k)).complexificationInnerProductSpace x

/-- The norm of the complexified Gram metric is continuous on the total space of
`ℂ ⊗ Λᵏ T*M`. -/
local instance instContinuousFiberNormComplexifiedForm (k : ℕ) :
    ContinuousFiberNorm (Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] ℝ)) :=
  (gram(k)).continuousFiberNorm_complexification

variable {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m)
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ))
    (π (Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ))
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ)))
  [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ (Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ)))
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)

/-! ### The harmonic forms and the harmonic projection -/

/-- **The kernel of the realization of `Δ_ℂ` on smooth real forms.** On a compact oriented
Riemannian manifold of dimension `m = k + 2 + l`, the complex form `1 ⊗ φ`, for a smooth real
`(k + 1)`-form `φ`, lies in the kernel of the realization of the complexified Hodge Laplacian on
`L²(ℂ ⊗ Λᵏ⁺¹ T*M)` exactly when `φ` is harmonic. -/
theorem oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff
    (φ : SmoothForm I₀ M ℝ (k + 1)) :
    oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two).ker ↔
      φ ∈ harmonicForms o hkl' := by
  have hkl : k + 1 + 1 + l = m := by omega
  rw [oneTmulLp_mem_ker_complexifiedRealization_iff o hkl he ψ t ρ hρ b hψ hρψ,
    toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl',
    compactlySupportedForms.coe_ofCompactSpace]

omit [CompactSpace M] in
/-- The `L²` harmonic space lies in the kernel of the `L²` Hodge Laplacian. -/
private theorem mem_ker_hodgeLaplacian {u : L2Form I₀ M (k + 1)}
    (hu : u ∈ harmonicSpace o hkl) : u ∈ (hodgeLaplacian o hkl).ker :=
  (ker_hodgeLaplacian o hkl).symm ▸ hu

omit [CompactSpace M] in
/-- Forms orthogonal to the `L²` harmonic space are orthogonal to the kernel of the `L²` Hodge
Laplacian. -/
private theorem mem_orthogonal_ker_hodgeLaplacian {u : L2Form I₀ M (k + 1)}
    (hu : u ∈ (harmonicSpace o hkl)ᗮ) : u ∈ (hodgeLaplacian o hkl).kerᗮ :=
  (ker_hodgeLaplacian o hkl).symm ▸ hu

/-- **The kernel projection of the realization of `Δ_ℂ` on real forms.** On a compact oriented
Riemannian manifold of dimension `m = k + 2 + l`, the orthogonal projection onto the kernel of the
realization of the complexified Hodge Laplacian on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` sends `1 ⊗ u`, for a real
`L²` `(k + 1)`-form `u`, to `1 ⊗ Π u`, where `Π` is the orthogonal projection onto the `L²`
harmonic space of weakly closed and weakly coclosed forms. -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp (u : L2Form I₀ M (k + 1))
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hkl') zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two).ker.starProjection (oneTmul(k + 1, u)) =
      oneTmul(k + 1, (harmonicSpace o hkl).starProjection u) :=
  starProjection_ker_complexifiedRealization_oneTmulLp_of_mem
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_hodgeLaplacian o hkl) (toLp_mem_graph_hodgeLaplacian o hkl)
    (mem_ker_hodgeLaplacian o hkl ((harmonicSpace o hkl).starProjection_apply_mem u))
    (mem_orthogonal_ker_hodgeLaplacian o hkl
      ((harmonicSpace o hkl).sub_starProjection_mem_orthogonal u))

/-- **The kernel projection of the realization of `Δ_ℂ` is the harmonic projection.** On a compact
oriented Riemannian manifold of dimension `m = k + 2 + l`, the orthogonal projection onto the
kernel of the realization of the complexified Hodge Laplacian on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` sends `1 ⊗ φ`,
for a smooth real `(k + 1)`-form `φ`, to `1 ⊗ H φ`, where `H` is the harmonic projection of smooth
forms (`TauCeti.harmonicProjection`). -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form
    (φ : SmoothForm I₀ M ℝ (k + 1))
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hkl') zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two).ker.starProjection
        (oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
          (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ))) =
      oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1)
          (harmonicProjection o hkl hkl' φ))) := by
  rw [toL2Form_harmonicProjection]
  exact starProjection_ker_complexifiedRealization_oneTmulLp o hkl hkl' he ψ t ρ hρ b hψ hρψ _

/-! ### The Green operator -/

/-- **The Green operator of the realization of `Δ_ℂ` on real forms.** On a compact oriented
Riemannian manifold of dimension `m = k + 2 + l`, let `w` be a real `L²` `(k + 1)`-form in the
domain of the `L²` Hodge Laplacian `Δ`, orthogonal to the `L²` harmonic space `ℋᵏ⁺¹`, with
`f - Δ w ∈ ℋᵏ⁺¹`; equivalently `Δ w = f - Π f` for the orthogonal projection `Π` onto `ℋᵏ⁺¹`. Then
the Green operator of the realization of the complexified Hodge Laplacian on
`L²(ℂ ⊗ Λᵏ⁺¹ T*M)` sends `1 ⊗ f` to `1 ⊗ w`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp {f : L2Form I₀ M (k + 1)}
    (w : (hodgeLaplacian o hkl).domain) (hw : (w : L2Form I₀ M (k + 1)) ∈ (harmonicSpace o hkl)ᗮ)
    (hf : f - hodgeLaplacian o hkl w ∈ harmonicSpace o hkl)
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hkl') zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two)) :
    LinearPMap.greenOperator _ hA hc (oneTmul(k + 1, f)) =
      oneTmul(k + 1, (w : L2Form I₀ M (k + 1))) :=
  TauCeti.greenOperator_complexifiedRealization_oneTmulLp
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_hodgeLaplacian o hkl) (toLp_mem_graph_hodgeLaplacian o hkl) w
    (mem_orthogonal_ker_hodgeLaplacian o hkl hw) (mem_ker_hodgeLaplacian o hkl hf) hA hc

/-- **The Green operator of the realization of `Δ_ℂ` is the Green operator of smooth forms.** On a
compact oriented Riemannian manifold of dimension `m = k + 2 + l`, the Green operator of the
realization of the complexified Hodge Laplacian on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` sends `1 ⊗ φ`, for a smooth
real `(k + 1)`-form `φ`, to `1 ⊗ G φ`, where `G` is the Green operator of smooth forms
(`TauCeti.greenOperator`): `G φ` is the smooth form with zero harmonic projection and
`Δ (G φ) = φ - H φ`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp_toL2Form
    (φ : SmoothForm I₀ M ℝ (k + 1))
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hkl') zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hkl') zero_le_two)) :
    LinearPMap.greenOperator _ hA hc
        (oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
          (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ))) =
      oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) (greenOperator o hkl hkl' φ))) := by
  have hG := toL2Form_greenOperator_mem_graph_hodgeLaplacian o hkl hkl' φ
  refine greenOperator_complexifiedRealization_oneTmulLp o hkl hkl' he ψ t ρ hρ b hψ hρψ
    ⟨_, LinearPMap.mem_domain_of_mem_graph hG⟩
    (toL2Form_greenOperator_mem_orthogonal_harmonicSpace o hkl hkl' φ) ?_ hA hc
  -- `φ - Δ (G φ)` is the class of the harmonic form `H φ`.
  rw [← (LinearPMap.image_iff _).2 hG, sub_sub_cancel,
    toL2Form_mem_harmonicSpace_iff_mem_harmonicForms o hkl hkl',
    compactlySupportedForms.coe_ofCompactSpace]
  exact (harmonicProjection o hkl hkl' φ).property

/-! ### The top degree -/

section Top

variable (hk : k + 1 + 0 = m)

/-- **The kernel of the realization of `Δ_ℂ` on smooth real top forms.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, the complex form `1 ⊗ φ`, for a smooth real top form
`φ`, lies in the kernel of the realization of the complexified Hodge Laplacian on
`L²(ℂ ⊗ Λᵏ⁺¹ T*M)` exactly when `φ` is harmonic. -/
theorem oneTmulLp_toL2Form_mem_ker_complexifiedRealization_iff_top
    (φ : SmoothForm I₀ M ℝ (k + 1)) :
    oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two).ker ↔
      φ ∈ harmonicForms o hk := by
  rw [oneTmulLp_mem_ker_complexifiedRealization_iff_mem_ker_weakCodifferential o he ψ t ρ hρ b hψ
    hρψ hk, toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms o hk]

/-- **The kernel projection of the realization of `Δ_ℂ` on real top forms.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, the orthogonal projection onto the kernel of the
realization of the complexified Hodge Laplacian on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` sends `1 ⊗ u`, for a real
`L²` top form `u`, to `1 ⊗ Π u`, where `Π` is the orthogonal projection onto the weakly coclosed
top forms, the `L²` harmonic top forms. -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_top (u : L2Form I₀ M (k + 1))
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hk) zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two).ker.starProjection (oneTmul(k + 1, u)) =
      oneTmul(k + 1, (weakCodifferential I₀ M k).ker.starProjection u) := by
  refine starProjection_ker_complexifiedRealization_oneTmulLp_of_mem
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakCodifferential o hk)
    (toLp_mem_graph_adjointComp_weakCodifferential o hk) ?_ ?_ <;>
  rw [ker_adjointComp_weakCodifferential o hk]
  exacts [(weakCodifferential I₀ M k).ker.starProjection_apply_mem u,
    (weakCodifferential I₀ M k).ker.sub_starProjection_mem_orthogonal u]

/-- **The kernel projection of the realization of `Δ_ℂ` is the harmonic projection of top
forms.** On a compact oriented Riemannian manifold of dimension `m = k + 1`, the orthogonal
projection onto the kernel of the realization of the complexified Hodge Laplacian on
`L²(ℂ ⊗ Λᵏ⁺¹ T*M)` sends `1 ⊗ φ`, for a smooth real top form `φ`, to `1 ⊗ H φ`, where `H` is the
harmonic projection of smooth top forms (`TauCeti.harmonicProjectionTop`). -/
theorem starProjection_ker_complexifiedRealization_oneTmulLp_toL2Form_top
    (φ : SmoothForm I₀ M ℝ (k + 1))
    [(Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hk) zero_le_two).ker.HasOrthogonalProjection] :
    (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two).ker.starProjection
        (oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
          (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ))) =
      oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1)
          (harmonicProjectionTop o hk φ))) := by
  rw [toL2Form_harmonicProjectionTop]
  exact starProjection_ker_complexifiedRealization_oneTmulLp_top o he ψ t ρ hρ b hψ hρψ hk _

/-- **The Green operator of the realization of `Δ_ℂ` on real top forms.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, let `w` be a real `L²` top form in the domain of the
`L²` Hodge Laplacian `(d*_w)† d*_w`, orthogonal to the weakly coclosed forms, such that
`f - (d*_w)† d*_w w` is weakly coclosed. Then the Green operator of the realization of the
complexified Hodge Laplacian on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` sends `1 ⊗ f` to `1 ⊗ w`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp_top {f : L2Form I₀ M (k + 1)}
    (w : (weakCodifferential I₀ M k).adjointComp.domain)
    (hw : (w : L2Form I₀ M (k + 1)) ∈ (weakCodifferential I₀ M k).kerᗮ)
    (hf : f - (weakCodifferential I₀ M k).adjointComp w ∈ (weakCodifferential I₀ M k).ker)
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hk) zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two)) :
    LinearPMap.greenOperator _ hA hc (oneTmul(k + 1, f)) =
      oneTmul(k + 1, (w : L2Form I₀ M (k + 1))) := by
  rw [← ker_adjointComp_weakCodifferential o hk] at hw hf
  exact TauCeti.greenOperator_complexifiedRealization_oneTmulLp
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakCodifferential o hk)
    (toLp_mem_graph_adjointComp_weakCodifferential o hk) w hw hf hA hc

/-- **The Green operator of the realization of `Δ_ℂ` is the Green operator of smooth top forms.**
On a compact oriented Riemannian manifold of dimension `m = k + 1`, the Green operator of the
realization of the complexified Hodge Laplacian on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` sends `1 ⊗ φ`, for a smooth
real top form `φ`, to `1 ⊗ G φ`, where `G` is the Green operator of smooth top forms
(`TauCeti.greenOperatorTop`): `G φ` is the smooth top form with zero harmonic projection and
`Δ (G φ) = φ - H φ`. -/
theorem greenOperator_complexifiedRealization_oneTmulLp_toL2Form_top
    (φ : SmoothForm I₀ M ℝ (k + 1))
    (hA : IsSelfAdjoint (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
      hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
      (hodgeLaplacianSection o hk) zero_le_two))
    (hc : LinearPMap.HasCompactResolvent
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two)) :
    LinearPMap.greenOperator _ hA hc
        (oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
          (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) φ))) =
      oneTmul(k + 1, compactlySupportedForms.toL2Form I₀ M (k + 1)
        (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) (greenOperatorTop o hk φ))) := by
  have hG := toL2Form_greenOperatorTop_mem_graph_adjointComp_weakCodifferential o hk φ
  refine greenOperator_complexifiedRealization_oneTmulLp_top o he ψ t ρ hρ b hψ hρψ hk
    ⟨_, LinearPMap.mem_domain_of_mem_graph hG⟩
    (toL2Form_greenOperatorTop_mem_orthogonal_ker_weakCodifferential o hk φ) ?_ hA hc
  -- `φ - Δ (G φ)` is the class of the harmonic form `H φ`.
  rw [← (LinearPMap.image_iff _).2 hG, sub_sub_cancel,
    toL2Form_mem_ker_weakCodifferential_iff_mem_harmonicForms o hk]
  exact (harmonicProjectionTop o hk φ).property

end Top

end L2Form

end TauCeti
