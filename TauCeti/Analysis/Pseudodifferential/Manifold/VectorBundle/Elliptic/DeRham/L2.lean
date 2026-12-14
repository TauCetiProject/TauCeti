/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2.Real
public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Laplacian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity

/-!
# The `L²` Hodge Laplacian is the realization of the complexified Hodge Laplacian

Let `M` be a compact oriented manifold of dimension `m`, modelled on `ℝⁿ`, with a smooth
Riemannian metric and its Riemannian volume. This file concerns real `(k + 1)`-forms with
`0 < k + 1 ≤ m`; the top degree `m = k + 1` is treated at the end. For `0 < k + 1 < m`, the Hodge
Laplacian `Δ = d d* + d* d` of real `(k + 1)`-forms has two self-adjoint realizations:

* the **Hilbert-complex realization** `TauCeti.L2Form.hodgeLaplacian` on the real space
  `L²Ωᵏ⁺¹(M)` of square-integrable forms, the Laplacian `(d*_w)† d*_w + (d_w)† d_w` of the
  Hilbert complex of the weak exterior derivative, defined without any regularity theory;
* the **pseudodifferential realization** of the complexified Hodge Laplacian `Δ_ℂ`
  (`Bundle.ContMDiffRiemannianMetric.complexifiedRealization`) on the complex space
  `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` of square-integrable complex-valued forms, for the Hermitian metric of the
  Gram metric of forms, with domain the Sobolev space `H²(M; ℂ ⊗ Λᵏ⁺¹ T*M)` of chart and frame
  data; it is self-adjoint since `Δ_ℂ` is a formally self-adjoint elliptic classical
  pseudodifferential operator of order `2`
  (`TauCeti.isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection`).

A real form `u` is the complex form `1 ⊗ u` (`Bundle.ContMDiffRiemannianMetric.oneTmulLp`). This
file shows that the two realizations are the same operator: a pair `(u, w)` of real `L²` forms lies
on the graph of the Hilbert-complex realization exactly when `(1 ⊗ u, 1 ⊗ w)` lies on the graph of
the pseudodifferential one
(`TauCeti.L2Form.mem_graph_hodgeLaplacian_iff_mem_graph_complexifiedRealization`). In particular
the domain of the Hilbert-complex realization consists exactly of the real forms `u` with `1 ⊗ u`
of Sobolev class `H²` (`TauCeti.L2Form.mem_domain_hodgeLaplacian_iff`,
`Bundle.ContMDiffRiemannianMetric.mem_domain_complexifiedRealization_iff`), and there it takes the
values of the pseudodifferential realization (`TauCeti.L2Form.oneTmulLp_hodgeLaplacian`). Its
kernel, the `L²` harmonic space of weakly closed and weakly coclosed forms, is the real part of the
kernel of the pseudodifferential realization
(`TauCeti.L2Form.oneTmulLp_mem_ker_complexifiedRealization_iff`). So the `L²` Hodge theory of forms
and the elliptic theory of `Δ_ℂ` concern the same analytic object.

In the top degree `m = k + 1` the Hilbert-complex realization of `Δ = d d*` is `(d*_w)† d*_w`, for
the weak codifferential `d*_w`, and the same holds: it is the restriction to real forms of the
realization of `Δ_ℂ`
(`TauCeti.L2Form.mem_graph_adjointComp_weakCodifferential_iff_mem_graph_complexifiedRealization`),
its domain consists of the real top forms of class `H²`
(`TauCeti.L2Form.mem_domain_adjointComp_weakCodifferential_iff`), and the weakly coclosed top
forms are the real part of the kernel of the realization of `Δ_ℂ`
(`TauCeti.L2Form.oneTmulLp_mem_ker_complexifiedRealization_iff_mem_ker_weakCodifferential`).

The proof applies the uniqueness of self-adjoint realizations of real elliptic operators
(`TauCeti.mem_graph_iff_mem_graph_complexifiedRealization`): the Hilbert-complex realization is
self-adjoint (`TauCeti.L2Form.isSelfAdjoint_hodgeLaplacian`), and it agrees with the Hodge Laplacian
of smooth sections on their classes (`TauCeti.L2Form.toLp_mem_graph_hodgeLaplacian`), by its
agreement with `Δ` on smooth forms (`TauCeti.L2Form.toL2Form_mem_graph_hodgeLaplacian`).

## Main results

* `TauCeti.L2Form.mem_graph_hodgeLaplacian_iff_mem_graph_complexifiedRealization`: the
  Hilbert-complex Hodge Laplacian is the restriction to real forms of the realization of `Δ_ℂ`.
* `TauCeti.L2Form.mem_domain_hodgeLaplacian_iff`: its domain is the space of real forms of class
  `H²`.
* `TauCeti.L2Form.oneTmulLp_hodgeLaplacian`: on its domain it takes the values of the realization
  of `Δ_ℂ`.
* `TauCeti.L2Form.oneTmulLp_mem_ker_complexifiedRealization_iff`: the `L²` harmonic space is the
  real part of the kernel of the realization of `Δ_ℂ`.
* `TauCeti.L2Form.mem_graph_adjointComp_weakCodifferential_iff_mem_graph_complexifiedRealization`:
  the same for the Hilbert-complex Hodge Laplacian `(d*_w)† d*_w` of top forms.

## References

* M. P. Gaffney, *Hilbert space methods in the theory of harmonic integrals*, Trans. Amer. Math.
  Soc. 78 (1955), 426–444.
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  Chapter 6 (the Hodge theorem and elliptic regularity of the Hodge Laplacian).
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

local instance instIsContinuousRiemannianBundleTangentSpaceDeRhamL2 :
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

/-- **The `L²` Hodge Laplacian extends the Hodge Laplacian of smooth sections.** On a compact
oriented Riemannian manifold of dimension `m = k + 2 + l`, the class in `L²Ωᵏ⁺¹(M)` of a smooth
section `s` of the bundle of `(k + 1)`-forms lies in the domain of the Hilbert-complex Hodge
Laplacian, which sends it to the class of `Δ s`. -/
theorem toLp_mem_graph_hodgeLaplacian {m k l : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m)) (hkl : k + 1 + 1 + l = m)
    (s : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] ℝ⟯) :
    (WithFiberMetric.toLp (riemannianVolume I₀ M) 2 (formMetric I₀ M (k + 1)) s,
      WithFiberMetric.toLp (riemannianVolume I₀ M) 2 (formMetric I₀ M (k + 1))
        (hodgeLaplacianSection o (by omega : k + 1 + (l + 1) = m) s)) ∈
      (hodgeLaplacian o hkl).graph := by
  have hkl' : k + 1 + (l + 1) = m := by omega
  have h := toL2Form_mem_graph_hodgeLaplacian o hkl hkl'
    (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) (SmoothBundleForm.ofContMDiffSection s))
  have hΔ : compactlySupportedForms.hodgeLaplacian o hkl'
      (compactlySupportedForms.ofCompactSpace I₀ M (k + 1)
        (SmoothBundleForm.ofContMDiffSection s)) =
      compactlySupportedForms.ofCompactSpace I₀ M (k + 1)
        (SmoothBundleForm.ofContMDiffSection (hodgeLaplacianSection o hkl' s)) :=
    Subtype.ext (by rw [compactlySupportedForms.coe_hodgeLaplacian,
      compactlySupportedForms.coe_ofCompactSpace, compactlySupportedForms.coe_ofCompactSpace,
      ofContMDiffSection_hodgeLaplacianSection])
  rwa [hΔ, compactlySupportedForms.toL2Form_ofCompactSpace_ofContMDiffSection,
    compactlySupportedForms.toL2Form_ofCompactSpace_ofContMDiffSection] at h

variable {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))
  (hkl : k + 1 + 1 + l = m)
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

/-- **The `L²` Hodge Laplacian is the realization of the complexified Hodge Laplacian.** On a
compact oriented Riemannian manifold of dimension `m = k + 2 + l`, a pair `(u, w)` of real `L²`
`(k + 1)`-forms lies on the graph of the Hilbert-complex Hodge Laplacian
`TauCeti.L2Form.hodgeLaplacian` exactly when `(1 ⊗ u, 1 ⊗ w)` lies on the graph of the realization
of the complexified Hodge Laplacian `Δ_ℂ` on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` with domain
`H²(M; ℂ ⊗ Λᵏ⁺¹ T*M)`, for the Hermitian metric of the Gram metric of forms. -/
theorem mem_graph_hodgeLaplacian_iff_mem_graph_complexifiedRealization
    {u w : L2Form I₀ M (k + 1)} :
    (u, w) ∈ (hodgeLaplacian o hkl).graph ↔
      (oneTmul(k + 1, u), oneTmul(k + 1, w)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o (by omega : k + 1 + (l + 1) = m)) zero_le_two).graph :=
  mem_graph_iff_mem_graph_complexifiedRealization
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_hodgeLaplacian o hkl) (toLp_mem_graph_hodgeLaplacian o hkl)

/-- **The domain of the `L²` Hodge Laplacian is `H²`.** On a compact oriented Riemannian manifold
of dimension `m = k + 2 + l`, a real `L²` `(k + 1)`-form `u` lies in the domain of the
Hilbert-complex Hodge Laplacian exactly when `1 ⊗ u` lies in the domain of the realization of the
complexified Hodge Laplacian, the Sobolev space `H²(M; ℂ ⊗ Λᵏ⁺¹ T*M)`
(`Bundle.ContMDiffRiemannianMetric.mem_domain_complexifiedRealization_iff`). -/
theorem mem_domain_hodgeLaplacian_iff {u : L2Form I₀ M (k + 1)} :
    u ∈ (hodgeLaplacian o hkl).domain ↔ (oneTmul(k + 1, u)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o (by omega : k + 1 + (l + 1) = m)) zero_le_two).domain :=
  mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_hodgeLaplacian o hkl) (toLp_mem_graph_hodgeLaplacian o hkl)

/-- **On its domain, the `L²` Hodge Laplacian is the complexified Hodge Laplacian.** For `u` in
the domain of the Hilbert-complex Hodge Laplacian on `L²Ωᵏ⁺¹(M)`, `1 ⊗ Δ u` is the realization of
the complexified Hodge Laplacian at `1 ⊗ u`. -/
theorem oneTmulLp_hodgeLaplacian (u : (hodgeLaplacian o hkl).domain)
    (hu : (oneTmul(k + 1, (u : L2Form I₀ M (k + 1)))) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o (by omega : k + 1 + (l + 1) = m)) zero_le_two).domain) :
    (oneTmul(k + 1, hodgeLaplacian o hkl u)) =
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o (by omega : k + 1 + (l + 1) = m)) zero_le_two) ⟨_, hu⟩ :=
  oneTmulLp_apply_eq_complexifiedRealization
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_hodgeLaplacian o hkl) (toLp_mem_graph_hodgeLaplacian o hkl) u hu

/-- **The kernel of the `L²` Hodge Laplacian is the real part of the kernel of the realization of
`Δ_ℂ`.** On a compact oriented Riemannian manifold of dimension `m = k + 2 + l`, a real `L²`
`(k + 1)`-form `u` is weakly closed and weakly coclosed exactly when `1 ⊗ u` lies in the kernel of
the realization of the complexified Hodge Laplacian on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)`. -/
theorem oneTmulLp_mem_ker_complexifiedRealization_iff {u : L2Form I₀ M (k + 1)} :
    oneTmul(k + 1, u) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o (by omega : k + 1 + (l + 1) = m)) zero_le_two).ker ↔
      u ∈ harmonicSpace o hkl := by
  rw [← ker_hodgeLaplacian o hkl]
  exact TauCeti.oneTmulLp_mem_ker_complexifiedRealization_iff
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_hodgeLaplacian o hkl) (toLp_mem_graph_hodgeLaplacian o hkl)

/-! ### The top degree

In the top degree `m = k + 1` the Hilbert-complex realization of the Hodge Laplacian `d d*` is
`(d*_w)† d*_w`, for the weak codifferential `d*_w`, and its kernel consists of the weakly coclosed
forms (`TauCeti.L2Form.ker_adjointComp_weakCodifferential`). -/

section Top

variable (hk : k + 1 + 0 = m)

/-- **The `L²` Hodge Laplacian of top forms extends the Hodge Laplacian of smooth sections.** On a
compact oriented Riemannian manifold of dimension `m = k + 1`, the class in `L²Ωᵏ⁺¹(M)` of a smooth
section `s` of the bundle of top forms lies in the domain of `(d*_w)† d*_w`, which sends it to the
class of `Δ s = d d* s`. -/
theorem toLp_mem_graph_adjointComp_weakCodifferential
    (s : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] ℝ⟯) :
    (WithFiberMetric.toLp (riemannianVolume I₀ M) 2 (formMetric I₀ M (k + 1)) s,
      WithFiberMetric.toLp (riemannianVolume I₀ M) 2 (formMetric I₀ M (k + 1))
        (hodgeLaplacianSection o hk s)) ∈
      (weakCodifferential I₀ M k).adjointComp.graph := by
  have h := toL2Form_mem_graph_adjointComp_weakCodifferential_top o hk
    (compactlySupportedForms.ofCompactSpace I₀ M (k + 1) (SmoothBundleForm.ofContMDiffSection s))
  have hΔ : compactlySupportedForms.hodgeLaplacian o hk
      (compactlySupportedForms.ofCompactSpace I₀ M (k + 1)
        (SmoothBundleForm.ofContMDiffSection s)) =
      compactlySupportedForms.ofCompactSpace I₀ M (k + 1)
        (SmoothBundleForm.ofContMDiffSection (hodgeLaplacianSection o hk s)) :=
    Subtype.ext (by rw [compactlySupportedForms.coe_hodgeLaplacian,
      compactlySupportedForms.coe_ofCompactSpace, compactlySupportedForms.coe_ofCompactSpace,
      ofContMDiffSection_hodgeLaplacianSection])
  rwa [hΔ, compactlySupportedForms.toL2Form_ofCompactSpace_ofContMDiffSection,
    compactlySupportedForms.toL2Form_ofCompactSpace_ofContMDiffSection] at h

/-- **The `L²` Hodge Laplacian of top forms is the realization of the complexified Hodge
Laplacian.** On a compact oriented Riemannian manifold of dimension `m = k + 1`, a pair `(u, w)` of
real `L²` top forms lies on the graph of `(d*_w)† d*_w` exactly when `(1 ⊗ u, 1 ⊗ w)` lies on the
graph of the realization of the complexified Hodge Laplacian `Δ_ℂ` on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)` with
domain `H²(M; ℂ ⊗ Λᵏ⁺¹ T*M)`. -/
theorem mem_graph_adjointComp_weakCodifferential_iff_mem_graph_complexifiedRealization
    {u w : L2Form I₀ M (k + 1)} :
    (u, w) ∈ (weakCodifferential I₀ M k).adjointComp.graph ↔
      (oneTmul(k + 1, u), oneTmul(k + 1, w)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two).graph :=
  mem_graph_iff_mem_graph_complexifiedRealization
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakCodifferential o hk)
    (toLp_mem_graph_adjointComp_weakCodifferential o hk)

/-- **The domain of the `L²` Hodge Laplacian of top forms is `H²`.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, a real `L²` top form `u` lies in the domain of
`(d*_w)† d*_w` exactly when `1 ⊗ u` lies in the Sobolev space `H²(M; ℂ ⊗ Λᵏ⁺¹ T*M)`, the domain of
the realization of the complexified Hodge Laplacian. -/
theorem mem_domain_adjointComp_weakCodifferential_iff {u : L2Form I₀ M (k + 1)} :
    u ∈ (weakCodifferential I₀ M k).adjointComp.domain ↔ (oneTmul(k + 1, u)) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two).domain :=
  mem_domain_iff_oneTmulLp_mem_domain_complexifiedRealization
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakCodifferential o hk)
    (toLp_mem_graph_adjointComp_weakCodifferential o hk)

/-- **The weakly coclosed top forms are the real part of the kernel of the realization of
`Δ_ℂ`.** On a compact oriented Riemannian manifold of dimension `m = k + 1`, a real `L²` top form
`u` is weakly coclosed exactly when `1 ⊗ u` lies in the kernel of the realization of the
complexified Hodge Laplacian on `L²(ℂ ⊗ Λᵏ⁺¹ T*M)`. -/
theorem oneTmulLp_mem_ker_complexifiedRealization_iff_mem_ker_weakCodifferential
    {u : L2Form I₀ M (k + 1)} :
    oneTmul(k + 1, u) ∈
      (Bundle.ContMDiffRiemannianMetric.complexifiedRealization
        hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ
        (hodgeLaplacianSection o hk) zero_le_two).ker ↔
      u ∈ (weakCodifferential I₀ M k).ker := by
  rw [← ker_adjointComp_weakCodifferential o hk]
  exact TauCeti.oneTmulLp_mem_ker_complexifiedRealization_iff
    hasSmoothPositiveDensity_riemannianVolume gram(k + 1) he ψ t ρ hρ b hψ hρψ zero_le_two
    (formMetric_eq_toContinuousRiemannianMetric (n := ∞))
    (complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o _)
    (isFormalAdjoint_hodgeLaplacianSection_alternatingFormRiemannianMetric o _)
    (isSelfAdjoint_adjointComp_weakCodifferential o hk)
    (toLp_mem_graph_adjointComp_weakCodifferential o hk)

end Top

end L2Form

end TauCeti
