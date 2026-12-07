/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem
import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity

/-!
# The Hodge theory of the complexified de Rham complex

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a
smooth metric, of dimension `m`. The complexification `d_ℂ` of the exterior derivative is an
elliptic complex of classical pseudodifferential operators of order `1` on the bundles
`ℂ ⊗ Λᵏ T*M` of complex-valued forms
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic`), with
Laplacian the complexified Hodge Laplacian `Δ_ℂ = d_ℂ d*_ℂ + d*_ℂ d_ℂ`. This file identifies the
Hodge theory of this elliptic complex with the Hodge theory of real differential forms
(`TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem`), in every intermediate degree
`0 < k + 1 < m`.

* **Harmonic sections.** A smooth section of `Λᵏ⁺¹ T*M` is killed by `d*` and `d` exactly when it is
  a harmonic form (`TauCeti.mem_ker_codifferentialSection_inf_ker_mextDerivSection_iff`), so these
  sections have the dimension of the harmonic forms
  (`TauCeti.finrank_ker_codifferentialSection_inf_ker_mextDerivSection`). A section of
  `ℂ ⊗ Λᵏ⁺¹ T*M` is a harmonic section of the complexified complex, killed by `d*_ℂ` and `d_ℂ`,
  exactly when its real and imaginary parts are harmonic forms
  (`TauCeti.mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff`).
* **Cohomology.** The smooth cohomology `ker d_ℂ ⧸ range d_ℂ` of the complexified de Rham complex
  in degree `k + 1` has complex dimension the real dimension of the de Rham cohomology
  `H^{k + 1}(M)` (`TauCeti.finrank_ker_complexifyLinearMap_mextDerivSection_quotient_range`). The
  Hodge theory of the complexifications of real elliptic complexes
  (`TauCeti.IsSectionClassicalElliptic.finrank_ker_quotient_range_complexifyLinearMap`), for the
  Gram metrics of forms and the Riemannian volume, for which `d*` is the formal adjoint of `d`
  (`TauCeti.isFormalAdjoint_mextDerivSection_codifferentialSection`), gives this cohomology the
  dimension of the real harmonic sections, that is of the harmonic forms, which represent the de
  Rham cohomology (`TauCeti.harmonicFormsEquivDeRhamCohomology`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and the de Rham complex).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  §§6.8–6.11 (the Hodge theorem).
-/

public section

noncomputable section

open Bundle MeasureTheory ContMDiffSection Module
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-! ### Harmonic sections -/

/-- **Harmonic forms are the harmonic sections.** A smooth section of `Λᵏ⁺¹ T*M` is killed by the
codifferential and the exterior derivative exactly when the corresponding smooth form is
harmonic. -/
theorem mem_ker_codifferentialSection_inf_ker_mextDerivSection_iff (hkl : k + 1 + l = m)
    (s : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    s ∈ LinearMap.ker (codifferentialSection o hkl) ⊓
        LinearMap.ker (mextDerivSection I₀ M (k + 1)) ↔
      SmoothBundleForm.ofContMDiffSection s ∈ harmonicForms o hkl := by
  rw [mem_harmonicForms_add_one_iff, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker,
    ← ofContMDiffSection_mextDerivSection, ← ofContMDiffSection_codifferentialSection, and_comm]
  simp only [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, LinearEquiv.map_eq_zero_iff]

/-- The smooth sections of `Λᵏ⁺¹ T*M` killed by the codifferential and the exterior derivative
have the dimension of the harmonic `(k + 1)`-forms. -/
theorem finrank_ker_codifferentialSection_inf_ker_mextDerivSection (hkl : k + 1 + l = m) :
    finrank ℝ ↥(LinearMap.ker (codifferentialSection o hkl) ⊓
      LinearMap.ker (mextDerivSection I₀ M (k + 1))) = finrank ℝ (harmonicForms o hkl) := by
  refine (LinearEquiv.ofSubmodules
    (SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial M ℝ) (k + 1)).symm _ _ ?_).finrank_eq
  ext α
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm,
    mem_ker_codifferentialSection_inf_ker_mextDerivSection_iff]
  simp

/-- **The harmonic sections of the complexified de Rham complex.** A smooth section of the
complexified bundle `ℂ ⊗ Λᵏ⁺¹ T*M` is killed by the complexified codifferential and exterior
derivative exactly when its real and imaginary parts are harmonic forms. -/
theorem mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff (hkl : k + 1 + l = m)
    (s : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    s ∈ LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) ↔
      SmoothBundleForm.ofContMDiffSection (realPartLinearMap I₀ _ ∞ _ s) ∈ harmonicForms o hkl ∧
        SmoothBundleForm.ofContMDiffSection (imaginaryPartLinearMap I₀ _ ∞ _ s) ∈
          harmonicForms o hkl := by
  simp only [← mem_ker_codifferentialSection_inf_ker_mextDerivSection_iff, Submodule.mem_inf,
    mem_ker_complexifyLinearMap_iff]
  tauto

/-! ### Cohomology -/

/-- The Gram metric of forms needs only a continuous metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceDeRhamHodge :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := CoordinateSpace n)
    (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

include o in
/-- **The cohomology of the complexified de Rham complex.** On a compact oriented Riemannian
manifold without boundary, of dimension `m`, the smooth cohomology `ker d_ℂ ⧸ range d_ℂ` of the
complexified de Rham complex in an intermediate degree `0 < k + 1 < m`, where the de Rham complex
is an elliptic complex of classical pseudodifferential operators, has complex dimension the real
dimension of the de Rham cohomology `H^{k + 1}(M)`. -/
theorem finrank_ker_complexifyLinearMap_mextDerivSection_quotient_range
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) :
    finrank ℂ (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) ⧸
        (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))).comap
          (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).subtype) =
      finrank ℝ (deRhamCohomology I₀ M (k + 1)) := by
  borelize M
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  -- `d*` is the formal adjoint of `d` for the Gram metrics of forms and the Riemannian volume.
  have hPP' := isFormalAdjoint_mextDerivSection_codifferentialSection o hkl
  have hQQ' := isFormalAdjoint_mextDerivSection_codifferentialSection o hkl'
  rw [← toContinuousRiemannianMetric_alternatingFormRiemannianMetric (n := ∞),
    ← toContinuousRiemannianMetric_alternatingFormRiemannianMetric (n := ∞)] at hPP' hQQ'
  -- The Laplacian `d d* + d* d` of the complex is the Hodge Laplacian.
  have hΔ : mextDerivSection I₀ M k ∘ₗ codifferentialSection o hkl +
      codifferentialSection o hkl' ∘ₗ mextDerivSection I₀ M (k + 1) =
        hodgeLaplacianSection o hkl :=
    ((hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl hkl').trans (add_comm _ _)).symm
  have hΔe := isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o hkl
  have hΔr :=
    complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators o hkl
  rw [← hΔ] at hΔe hΔr
  rw [hΔe.finrank_ker_quotient_range_complexifyLinearMap hasSmoothPositiveDensity_riemannianVolume
      hΔr hPP' hQQ' mextDerivSection_comp_mextDerivSection,
    finrank_ker_codifferentialSection_inf_ker_mextDerivSection,
    (harmonicFormsEquivDeRhamCohomology o hkl).finrank_eq]

end TauCeti
