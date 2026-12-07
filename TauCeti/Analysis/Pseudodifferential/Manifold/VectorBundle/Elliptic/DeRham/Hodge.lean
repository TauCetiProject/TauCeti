/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge
import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification

/-!
# The Hodge theory of the complexified de Rham complex as an elliptic complex

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a
smooth metric, of dimension `m`. The complexified exterior derivatives
`d_ℂ : Γ(ℂ ⊗ Λʲ T*M) → Γ(ℂ ⊗ Λʲ⁺¹ T*M)` form an elliptic complex of classical
pseudodifferential operators of order `1`, whose formal adjoints are the complexified
codifferentials `d*_ℂ` and whose Laplacian is the complexified Hodge Laplacian
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic`). This file
applies to it the smooth Hodge theory of elliptic complexes
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge`), and identifies
the resulting harmonic sections and cohomology with the harmonic forms and the de Rham cohomology
of `M` (`TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem`).

The fibres of `ℂ ⊗ Λʲ T*M` carry the Hermitian metric complexifying the Gram metric of
`j`-forms (`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`), for which
`d*_ℂ` is the formal adjoint of `d_ℂ` with respect to the Riemannian volume, since `d*` is the
formal adjoint of `d` (`TauCeti.isFormalAdjoint_mextDerivSection_codifferentialSection`,
`LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq`). In every degree
`k + 1` with `0 < k + 1 < m`:

* the smooth sections `h` of `ℂ ⊗ Λᵏ⁺¹ T*M` with `d_ℂ h = 0` and `d*_ℂ h = 0`, the **harmonic
  sections**, form a finite-dimensional space
  (`TauCeti.finiteDimensional_ker_complexifyLinearMap_codifferentialSection_inf_ker`);
* every smooth section is `d_ℂ α + h + d*_ℂ β` with `h` harmonic, the **Hodge decomposition**
  (`TauCeti.range_complexifyLinearMap_mextDerivSection_sup_ker_inf_ker_sup_range_eq_top`), and a
  section killed by `d_ℂ` is `d_ℂ α + h`
  (`TauCeti.ker_complexifyLinearMap_mextDerivSection_eq_range_sup_ker_inf_ker`), where `d_ℂ α` and
  `h` are unique since exact sections are orthogonal to those killed by `d*_ℂ`
  (`TauCeti.disjoint_range_complexifyLinearMap_mextDerivSection_ker`);
* the cohomology `ker d_ℂ ⧸ range d_ℂ` of the complex of smooth sections is isomorphic to the space
  of harmonic sections (`TauCeti.complexifiedDeRhamCohomologyEquivHarmonic`), which sends a class
  to a harmonic representative, so it is finite-dimensional
  (`TauCeti.finiteDimensional_complexifiedDeRhamCohomology`).

**Comparison with the harmonic forms.** A smooth section of `ℂ ⊗ Λᵏ⁺¹ T*M` is harmonic in the
above sense exactly when its real and imaginary parts, read as smooth forms, are harmonic forms,
in the kernel of the Hodge Laplacian (`TauCeti.harmonicForms`)
(`TauCeti.mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff`). So the complex dimension
of the harmonic sections is the real dimension of the harmonic forms
(`TauCeti.finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms`),
and by
the Hodge theorem for de Rham cohomology (`TauCeti.harmonicFormsEquivDeRhamCohomology`) the
cohomology of the complexified complex of smooth sections has complex dimension the Betti number
`dim H^{k+1}_{dR}(M)`
(`TauCeti.finrank_complexifiedDeRhamCohomology_eq_finrank_deRhamCohomology`). The Hodge theory
of elliptic complexes and the Hodge theory of the Hodge Laplacian on forms thus describe the same
objects.

## Main results

* `TauCeti.finiteDimensional_ker_complexifyLinearMap_codifferentialSection_inf_ker`: the harmonic
  sections are finite-dimensional.
* `TauCeti.range_complexifyLinearMap_mextDerivSection_sup_ker_inf_ker_sup_range_eq_top`: the
  smooth Hodge decomposition.
* `TauCeti.ker_complexifyLinearMap_mextDerivSection_eq_range_sup_ker_inf_ker`: closed sections are
  exact up to harmonic ones.
* `TauCeti.complexifiedDeRhamCohomologyEquivHarmonic`,
  `TauCeti.sub_complexifiedDeRhamCohomologyEquivHarmonic_mk_mem_range`: the cohomology of the
  complexified de Rham complex of smooth sections is represented by the harmonic sections.
* `TauCeti.mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff`: harmonic sections are
  complexified harmonic forms.
* `TauCeti.finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms`,
  `TauCeti.finrank_complexifiedDeRhamCohomology_eq_finrank_deRhamCohomology`: the harmonic sections
  have the dimension of the harmonic forms, and the cohomology of the complexified complex that of
  the de Rham cohomology.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, the de Rham complex and its cohomology).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  Chapter 6 (the Hodge theorem).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory Module
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {k l m : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- The Riemannian volume, the codifferential and its formal adjointness need only a continuous
metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceDeRhamHodge :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)
    (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace I₀ x)

/-! ### The Hermitian metrics of the complexified form bundles -/

section Metric

variable (M) in
/-- The Gram metric of `j`-forms, as a smooth Riemannian metric on `Λʲ T*M`. Its complexification
is the Hermitian metric of `ℂ ⊗ Λʲ T*M` used in this file. -/
private abbrev gramMetric (j : ℕ) :
    ContMDiffRiemannianMetric I₀ ∞ (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ) :=
  alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (fun x : M ↦ TangentSpace I₀ x) ∞ j

omit [T2Space M] [CompactSpace M] in
/-- The real part of the Hermitian metric of `ℂ ⊗ Λʲ T*M` is the smooth complexified Gram metric.
This is stated with the real structure of the fibres read off their complex structure, the form in
which the elliptic theory of complex bundles takes it. -/
private theorem isContMDiffRiemannianBundle_rclikeToReal_gramMetric (j : ℕ) :
    letI := fun x ↦ (gramMetric (n := n) M j).complexificationNormedAddCommGroup x
    letI := fun x ↦ (gramMetric (n := n) M j).complexificationInnerProductSpace x
    letI : ∀ x : M, Module ℝ (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ)) := fun x ↦
      (NormedSpace.complexToReal (E := ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ))).toModule
    haveI : VectorBundle ℝ (Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
        (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ)) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI := (fun x : M ↦ InnerProductSpace.rclikeToReal ℂ
      (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ)))
    IsContMDiffRiemannianBundle I₀ ∞ (Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ)) := by
  let := fun x ↦ (gramMetric (n := n) M j).complexificationNormedAddCommGroup x
  let := fun x ↦ (gramMetric (n := n) M j).complexificationInnerProductSpace x
  let : ∀ x : M, Module ℝ (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ)) := fun x ↦
    (NormedSpace.complexToReal (E := ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ))).toModule
  have : VectorBundle ℝ (Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ)) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let := fun x : M ↦ InnerProductSpace.rclikeToReal ℂ
    (ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ))
  refine ⟨⟨(gramMetric (n := n) M j).complexification.inner,
    (gramMetric (n := n) M j).complexification.contMDiff, fun x v w ↦ ?_⟩⟩
  rw [real_inner_eq_re_inner ℂ,
    (gramMetric (n := n) M j).complexificationInnerProductSpace_inner_eq_complexification]
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_self, add_zero]
  -- the two sides differ only in the real module structure of the fibre, read off its complex
  -- structure on the left, which is the one of `ℂ ⊗[ℝ] Λʲ T*ₓM` definitionally
  rfl

/-- **The complexified codifferential is the Hermitian formal adjoint of the complexified exterior
derivative** for the Riemannian volume and the complexified Gram metrics. -/
private theorem integral_inner_complexifyLinearMap_mextDerivSection [MeasurableSpace M]
    [BorelSpace M] (hkl : k + 1 + l = m) :
    letI := fun x ↦ (gramMetric (n := n) M k).complexificationNormedAddCommGroup x
    letI := fun x ↦ (gramMetric (n := n) M k).complexificationInnerProductSpace x
    letI := fun x ↦ (gramMetric (n := n) M (k + 1)).complexificationNormedAddCommGroup x
    letI := fun x ↦ (gramMetric (n := n) M (k + 1)).complexificationInnerProductSpace x
    ∀ u v, ∫ x, ⟪complexifyLinearMap (mextDerivSection I₀ M k) u x, v x⟫_ℂ
        ∂riemannianVolume I₀ M =
      ∫ x, ⟪u x, complexifyLinearMap (codifferentialSection o hkl) v x⟫_ℂ
        ∂riemannianVolume I₀ M := by
  have h := isFormalAdjoint_mextDerivSection_codifferentialSection o hkl
  rw [← alternatingFormRiemannianMetric_toContinuousRiemannianMetric (n := ∞),
    ← alternatingFormRiemannianMetric_toContinuousRiemannianMetric (n := ∞)] at h
  exact LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1 h

omit [CompactSpace M] in
/-- The Laplacian `d_ℂ d*_ℂ + d*_ℂ d_ℂ` of the complexified de Rham complex at `ℂ ⊗ Λᵏ⁺¹ T*M`, the
complexified Hodge Laplacian, is elliptic of order `2 * 1`. -/
private theorem isSectionClassicalElliptic_complexifiedDeRhamLaplacian
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) :
    IsSectionClassicalElliptic (2 * 1)
      (complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
          complexifyLinearMap (codifferentialSection o hkl) +
        complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
          complexifyLinearMap (mextDerivSection I₀ M (k + 1))) := by
  rw [mul_one, add_comm (complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ _),
    ← complexifyLinearMap_hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl hkl']
  exact isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o hkl

omit [CompactSpace M] in
/-- The operators `d_ℂ` and `d*_ℂ` around `ℂ ⊗ Λᵏ⁺¹ T*M` are classical pseudodifferential operators
of order `1`. -/
private theorem mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) :
    complexifyLinearMap (mextDerivSection I₀ M k) ∈ sectionClassicalPseudodifferentialOperators 1 ∧
      complexifyLinearMap (codifferentialSection o hkl) ∈
        sectionClassicalPseudodifferentialOperators 1 ∧
      complexifyLinearMap (mextDerivSection I₀ M (k + 1)) ∈
        sectionClassicalPseudodifferentialOperators 1 ∧
      complexifyLinearMap (codifferentialSection o hkl') ∈
        sectionClassicalPseudodifferentialOperators 1 :=
  ⟨complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k,
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl,
    complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M (k + 1),
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl'⟩

end Metric

/-- Puts the complexified de Rham complex of `M` (written `M` and `n` in the arguments) into the
setting of the elliptic theory of complex bundles: gives `M` its Borel σ-algebra, and the fibres of
every `ℂ ⊗ Λʲ T*M` the Hermitian metric of the complexified Gram metric. The elliptic theory reads
the real structure of a fibre off its complex structure. That is the real structure of
`ℂ ⊗[ℝ] Λʲ T*ₓM` definitionally, but instance search does not see this, so the real module
structure and the bundle structures that depend on it are installed again in that form. Each
application of the elliptic theory below runs in its own declaration, as the definitional
unfolding it triggers is expensive. -/
local macro "complexified_gram_metrics " n:term:max M:term:max : tactic => `(tactic| (
  let _ : MeasurableSpace $M := borel $M
  have _ : BorelSpace $M := ⟨rfl⟩
  have _ := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace $n) $M
  have _ := (hasSmoothPositiveDensity_riemannianVolume (E := CoordinateSpace $n)
    (M := $M)).isPositiveDensityMeasure.isOpenPosMeasure
  have hCM (j : ℕ) :
      ContMDiffVectorBundle ∞ (Complexification (CoordinateSpace $n [⋀^Fin j]→L[ℝ] ℝ))
        (fun x : $M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ))
        𝓘(ℝ, CoordinateSpace $n) := inferInstance
  let _ := fun j x ↦ (gramMetric (n := $n) $M j).complexificationNormedAddCommGroup x
  let _ := fun j x ↦ (gramMetric (n := $n) $M j).complexificationInnerProductSpace x
  let _ : ∀ j (x : $M),
      Module ℝ (ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ)) :=
    fun j x ↦ (NormedSpace.complexToReal
      (E := ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ))).toModule
  have _ (j : ℕ) : VectorBundle ℝ (Complexification (CoordinateSpace $n [⋀^Fin j]→L[ℝ] ℝ))
      (fun x : $M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ)) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have _ (j : ℕ) :
      ContMDiffVectorBundle ∞ (Complexification (CoordinateSpace $n [⋀^Fin j]→L[ℝ] ℝ))
        (fun x : $M ↦ ℂ ⊗[ℝ] (TangentSpace 𝓘(ℝ, CoordinateSpace $n) x [⋀^Fin j]→L[ℝ] ℝ))
        𝓘(ℝ, CoordinateSpace $n) := hCM j
  have _ (j : ℕ) := (gramMetric (n := $n) $M j).continuousFiberNorm_complexification))

/-! ### The smooth Hodge theory of the complexified de Rham complex -/

section Hodge

/-- **The harmonic sections of the complexified de Rham complex are finite-dimensional.** On a
compact oriented Riemannian manifold of dimension `m`, in a degree `k + 1` with
`0 < k + 1 < m`, the smooth sections `h` of `ℂ ⊗ Λᵏ⁺¹ T*M` with `d*_ℂ h = 0` and `d_ℂ h = 0` form a
finite-dimensional complex vector space. -/
theorem finiteDimensional_ker_complexifyLinearMap_codifferentialSection_inf_ker
    (hkl : k + 1 + (l + 1) = m) :
    FiniteDimensional ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
      LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  have hΔ := isSectionClassicalElliptic_complexifiedDeRhamLaplacian o hkl hkl'
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
  complexified_gram_metrics n M
  exact hΔ.finiteDimensional_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (isContMDiffRiemannianBundle_rclikeToReal_gramMetric (k + 1)) hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl') one_pos

/-- **Closed complex forms are exact up to harmonic ones.** On a compact oriented Riemannian
manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, a smooth section of
`ℂ ⊗ Λᵏ⁺¹ T*M` killed by `d_ℂ` is the sum of an element of the range of `d_ℂ` and a harmonic
section, killed by `d*_ℂ` and `d_ℂ`. -/
theorem ker_complexifyLinearMap_mextDerivSection_eq_range_sup_ker_inf_ker
    (hkl : k + 1 + (l + 1) = m) :
    LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) =
      LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)) ⊔
        (LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
          LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  have hΔ := isSectionClassicalElliptic_complexifiedDeRhamLaplacian o hkl hkl'
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
  complexified_gram_metrics n M
  exact hΔ.ker_eq_range_sup_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (isContMDiffRiemannianBundle_rclikeToReal_gramMetric (k + 1)) hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl')
    (complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection M k) one_pos

/-- **The smooth Hodge decomposition of complex forms.** On a compact oriented Riemannian manifold
of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, every smooth section of
`ℂ ⊗ Λᵏ⁺¹ T*M` is the sum of an element of the range of `d_ℂ`, a harmonic section, killed by
`d*_ℂ` and `d_ℂ`, and an element of the range of `d*_ℂ`. -/
theorem range_complexifyLinearMap_mextDerivSection_sup_ker_inf_ker_sup_range_eq_top
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) :
    LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)) ⊔
        (LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
          LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) ⊔
        LinearMap.range (complexifyLinearMap (codifferentialSection o hkl')) = ⊤ := by
  have hΔ := isSectionClassicalElliptic_complexifiedDeRhamLaplacian o hkl hkl'
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
  complexified_gram_metrics n M
  exact hΔ.range_sup_ker_inf_ker_sup_range_eq_top hasSmoothPositiveDensity_riemannianVolume
    (isContMDiffRiemannianBundle_rclikeToReal_gramMetric (k + 1)) hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl') one_pos

/-- **Exact complex forms meet coclosed ones trivially.** On a compact oriented Riemannian manifold
of dimension `m = k + 1 + l`, a smooth section of `ℂ ⊗ Λᵏ⁺¹ T*M` in the range of `d_ℂ` and killed by
`d*_ℂ` vanishes, since `d*_ℂ` is the formal adjoint of `d_ℂ`. -/
theorem disjoint_range_complexifyLinearMap_mextDerivSection_ker (hkl : k + 1 + l = m) :
    Disjoint (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)))
      (LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl))) := by
  complexified_gram_metrics n M
  exact ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)

/-- Inside the closed sections of `ℂ ⊗ Λᵏ⁺¹ T*M`, the exact ones and the harmonic ones are
complementary. -/
private theorem isCompl_comap_range_comap_ker_inf_ker (hkl : k + 1 + (l + 1) = m) :
    IsCompl ((LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))).comap
        (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).subtype)
      ((LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
          LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).comap
        (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).subtype) := by
  have hker := ker_complexifyLinearMap_mextDerivSection_eq_range_sup_ker_inf_ker o hkl
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' ↦ Subtype.ext ?_, codisjoint_iff.2 ?_⟩
  · exact Submodule.disjoint_def.1 (disjoint_range_complexifyLinearMap_mextDerivSection_ker o hkl)
      _ hx hx'.1
  · refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hker.le x.property)
    have hy' := LinearMap.range_le_ker_iff.2
      (complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection (n := n) M k)
      hy
    exact Submodule.mem_sup.2 ⟨⟨y, hy'⟩, hy, ⟨z, hz.2⟩, hz, Subtype.ext hyz⟩

/-- **The cohomology of the complexified de Rham complex is represented by harmonic sections.** On a
compact oriented Riemannian manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`,
the cohomology `ker d_ℂ ⧸ range d_ℂ` at `ℂ ⊗ Λᵏ⁺¹ T*M` of the complex of smooth sections is
isomorphic to the space of harmonic sections, killed by `d*_ℂ` and `d_ℂ`. The inverse sends a
harmonic section to its class
(`TauCeti.complexifiedDeRhamCohomologyEquivHarmonic_symm_apply`). -/
noncomputable def complexifiedDeRhamCohomologyEquivHarmonic (hkl : k + 1 + (l + 1) = m) :
    (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) ⧸
        (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))).comap
          (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).subtype) ≃ₗ[ℂ]
      ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) :=
  (Submodule.quotientEquivOfIsCompl _ _ (isCompl_comap_range_comap_ker_inf_ker o hkl)).trans
    (Submodule.comapSubtypeEquivOfLe inf_le_right)

/-- The isomorphism `TauCeti.complexifiedDeRhamCohomologyEquivHarmonic` sends the class of a
harmonic section to itself. -/
@[simp]
theorem complexifiedDeRhamCohomologyEquivHarmonic_symm_apply (hkl : k + 1 + (l + 1) = m)
    (h : ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
      LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))))) :
    (complexifiedDeRhamCohomologyEquivHarmonic o hkl).symm h =
      Submodule.Quotient.mk (⟨h, (Submodule.mem_inf.1 h.property).2⟩ :
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) := by
  delta complexifiedDeRhamCohomologyEquivHarmonic
  rw [LinearEquiv.symm_trans_apply, Submodule.quotientEquivOfIsCompl_symm_apply,
    Submodule.comapSubtypeEquivOfLe_symm_apply]

/-- **The harmonic representative of a complex de Rham class.** The isomorphism
`TauCeti.complexifiedDeRhamCohomologyEquivHarmonic` sends the class of a smooth section `f` of
`ℂ ⊗ Λᵏ⁺¹ T*M` with `d_ℂ f = 0` to a harmonic section differing from `f` by an element of the range
of `d_ℂ`. -/
theorem sub_complexifiedDeRhamCohomologyEquivHarmonic_mk_mem_range (hkl : k + 1 + (l + 1) = m)
    (f : LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) :
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) -
        (complexifiedDeRhamCohomologyEquivHarmonic o hkl (Submodule.Quotient.mk f) :
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∈
      LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)) := by
  have h := (complexifiedDeRhamCohomologyEquivHarmonic o hkl).symm_apply_apply
    (Submodule.Quotient.mk f)
  rw [complexifiedDeRhamCohomologyEquivHarmonic_symm_apply, eq_comm, Submodule.Quotient.eq] at h
  exact h

include o in
/-- **The cohomology of the complexified de Rham complex is finite-dimensional** in every degree
`k + 1` with `0 < k + 1 < m`. -/
theorem finiteDimensional_complexifiedDeRhamCohomology (hkl : k + 1 + (l + 1) = m) :
    FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) ⧸
      (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))).comap
        (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).subtype) :=
  have := finiteDimensional_ker_complexifyLinearMap_codifferentialSection_inf_ker o hkl
  (complexifiedDeRhamCohomologyEquivHarmonic o hkl).symm.finiteDimensional

end Hodge

/-! ### Comparison with the harmonic forms and the de Rham cohomology -/

section HarmonicForms

omit [CompactSpace M] in
/-- A real smooth `(k + 1)`-form, read as a section of `Λᵏ⁺¹ T*M`, is harmonic exactly when it is
killed by the codifferential and the exterior derivative. -/
private theorem ofContMDiffSection_mem_harmonicForms_iff [CompactSpace M]
    (hkl : k + 1 + (l + 1) = m)
    (s : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
      fun x : M ↦ TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) :
    SmoothBundleForm.ofContMDiffSection s ∈ harmonicForms o hkl ↔
      s ∈ LinearMap.ker (codifferentialSection o hkl) ⊓
        LinearMap.ker (mextDerivSection I₀ M (k + 1)) := by
  rw [mem_harmonicForms_add_one_iff, ← ofContMDiffSection_mextDerivSection,
    ← ofContMDiffSection_codifferentialSection, and_comm, Submodule.mem_inf, LinearMap.mem_ker,
    LinearMap.mem_ker]
  simp only [← SmoothBundleForm.toContMDiffSectionEquiv_symm_apply, LinearEquiv.map_eq_zero_iff]

/-- **Harmonic complex sections are complexified harmonic forms.** On a compact oriented Riemannian
manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, a smooth section of
`ℂ ⊗ Λᵏ⁺¹ T*M` is killed by `d*_ℂ` and `d_ℂ` exactly when its real and imaginary parts, read as
smooth `(k + 1)`-forms, are harmonic forms, in the kernel of the Hodge Laplacian. -/
theorem mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff
    (hkl : k + 1 + (l + 1) = m)
    (u : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    u ∈ LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) ↔
      SmoothBundleForm.ofContMDiffSection (realPartLinearMap I₀ _ ∞ _ u) ∈ harmonicForms o hkl ∧
        SmoothBundleForm.ofContMDiffSection (imaginaryPartLinearMap I₀ _ ∞ _ u) ∈
          harmonicForms o hkl := by
  simp only [ofContMDiffSection_mem_harmonicForms_iff, Submodule.mem_inf,
    mem_ker_complexifyLinearMap_iff]
  tauto

/-- **The harmonic complex sections have the dimension of the harmonic forms.** On a compact
oriented Riemannian manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, the complex
dimension of the space of smooth sections of `ℂ ⊗ Λᵏ⁺¹ T*M` killed by `d*_ℂ` and `d_ℂ` is the real
dimension of the space of harmonic `(k + 1)`-forms. -/
theorem finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms
    (hkl : k + 1 + (l + 1) = m) :
    finrank ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) =
      finrank ℝ (harmonicForms o hkl) := by
  set e := SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial M ℝ) (k + 1)
  rw [← e.finrank_map_eq]
  refine finrank_eq_finrank_of_forall_mem_iff fun u ↦ ?_
  rw [mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff, Submodule.mem_map_equiv,
    Submodule.mem_map_equiv, SmoothBundleForm.toContMDiffSectionEquiv_symm_apply,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply]

include o in
/-- **The cohomology of the complexified de Rham complex has the dimension of the de Rham
cohomology.** On a compact oriented Riemannian manifold of dimension `m`, in a degree `k + 1` with
`0 < k + 1 < m`, the cohomology `ker d_ℂ ⧸ range d_ℂ` at `ℂ ⊗ Λᵏ⁺¹ T*M` of the complex of smooth
sections has complex dimension the Betti number `dim H^{k+1}_{dR}(M)`. -/
theorem finrank_complexifiedDeRhamCohomology_eq_finrank_deRhamCohomology
    (hkl : k + 1 + (l + 1) = m) :
    finrank ℂ (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) ⧸
        (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))).comap
          (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).subtype) =
      finrank ℝ (deRhamCohomology I₀ M (k + 1)) := by
  rw [(complexifiedDeRhamCohomologyEquivHarmonic o hkl).finrank_eq,
    finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms,
    (harmonicFormsEquivDeRhamCohomology o hkl).finrank_eq]

end HarmonicForms

end TauCeti
