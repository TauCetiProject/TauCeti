/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
public import TauCeti.Geometry.Manifold.Riemannian.FormMetric
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity

/-!
# The Hodge theorem for complex-valued differential forms

Let `M` be a compact oriented manifold of dimension `m`, modelled on `ℝⁿ`, with a smooth
Riemannian metric. The complex-valued `k`-forms are the smooth sections of the complexified bundle
`ℂ ⊗ Λᵏ T*M`, on which act the complexified exterior derivative `d_ℂ`, codifferential `d*_ℂ` and
Hodge Laplacian `Δ_ℂ = d*_ℂ d_ℂ + d_ℂ d*_ℂ`
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic`). Strictly
between degree `0` and the top degree `m`, this file proves the Hodge theorem for these forms, by
applying the smooth Hodge theory of complexified elliptic complexes
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Complexification`)
to the de Rham complex

`Γ(ℂ ⊗ Λᵏ T*M) --d_ℂ--> Γ(ℂ ⊗ Λᵏ⁺¹ T*M) --d_ℂ--> Γ(ℂ ⊗ Λᵏ⁺² T*M)`.

Its operators are classical pseudodifferential operators of order `1`, the codifferential is the
formal adjoint of the exterior derivative for the Riemannian volume and the Gram metrics on forms
(`TauCeti.isFormalAdjoint_mextDerivSection_codifferentialSection`), and the Laplacian is the
complexified Hodge Laplacian, elliptic of order `2`
(`TauCeti.isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection`). Call a complex
`(k + 1)`-form `h` *harmonic* if `d_ℂ h = 0` and `d*_ℂ h = 0`. Then:

* every complex `(k + 1)`-form `f` is `Δ_ℂ w + h` for a complex `(k + 1)`-form `w` and a harmonic
  form `h`
  (`TauCeti.exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_inf_ker`);
* the harmonic `(k + 1)`-forms form a finite-dimensional space
  (`TauCeti.finiteDimensional_ker_complexifyLinearMap_codifferentialSection_inf_ker`);
* every closed complex `(k + 1)`-form is the sum of an exact form and a harmonic form
  (`TauCeti.ker_complexifyLinearMap_mextDerivSection_eq_range_sup_ker_inf_ker`);
* the de Rham cohomology `ker d_ℂ ⧸ range d_ℂ` of the smooth complex forms in degree `k + 1` is
  finite dimensional
  (`TauCeti.finiteDimensional_ker_complexifyLinearMap_mextDerivSection_quotient_range`), of the
  dimension of the space of harmonic `(k + 1)`-forms
  (`TauCeti.finrank_ker_complexifyLinearMap_mextDerivSection_quotient_range`).

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  Chapter 6 (the Hodge theorem).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (the de Rham complex as an elliptic complex).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

local instance instIsContinuousRiemannianBundleTangentSpaceDeRhamHodge :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

/-- The codifferential is a formal adjoint of the exterior derivative for the smooth Gram metrics
`TauCeti.alternatingFormRiemannianMetric` on forms. -/
private theorem isFormalAdjoint_alternatingFormRiemannianMetric (hkl : k + 1 + l = m) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        (alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (TangentSpace I₀ : M → Type _) ∞
          (k + 1)).toContinuousRiemannianMetric).toLinearMap ∘ₗ mextDerivSection I₀ M k ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        (alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (TangentSpace I₀ : M → Type _) ∞
          k).toContinuousRiemannianMetric).symm.toLinearMap).IsFormalAdjoint
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        (alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (TangentSpace I₀ : M → Type _) ∞
          k).toContinuousRiemannianMetric).toLinearMap ∘ₗ codifferentialSection o hkl ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        (alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (TangentSpace I₀ : M → Type _) ∞
          (k + 1)).toContinuousRiemannianMetric).symm.toLinearMap)
      (riemannianVolume I₀ M) := by
  have h := isFormalAdjoint_mextDerivSection_codifferentialSection o hkl
  rwa [formMetric_eq_toContinuousRiemannianMetric (n := ∞),
    formMetric_eq_toContinuousRiemannianMetric (n := ∞)] at h

omit [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- Strictly between degree `0` and the top degree, the complexified Hodge Laplacian is
`d_ℂ d*_ℂ + d*_ℂ d_ℂ`. -/
private theorem comp_add_comp_eq_complexifyLinearMap_hodgeLaplacianSection
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) :
    complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
        complexifyLinearMap (codifferentialSection o hkl) +
      complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
        complexifyLinearMap (mextDerivSection I₀ M (k + 1)) =
      complexifyLinearMap (hodgeLaplacianSection o hkl) := by
  rw [complexifyLinearMap_hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl hkl']
  exact add_comm _ _

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- The Laplacian `d_ℂ d*_ℂ + d*_ℂ d_ℂ` of the complexified de Rham complex is elliptic of
order `2`. -/
private theorem isSectionClassicalElliptic_comp_add_comp
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) :
    IsSectionClassicalElliptic (2 * 1)
      (complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
          complexifyLinearMap (codifferentialSection o hkl) +
        complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
          complexifyLinearMap (mextDerivSection I₀ M (k + 1))) := by
  rw [comp_add_comp_eq_complexifyLinearMap_hodgeLaplacianSection o hkl hkl', mul_one]
  exact isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o hkl

/-- **The Hodge decomposition of complex-valued forms.** On a compact oriented Riemannian manifold
of dimension `m`, strictly between degree `0` and the top degree, every smooth complex
`(k + 1)`-form `f` is `Δ_ℂ w + h` for a smooth complex `(k + 1)`-form `w` and a harmonic form `h`,
with `d*_ℂ h = 0` and `d_ℂ h = 0`. -/
theorem exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_inf_ker
    (hkl : k + 1 + (l + 1) = m)
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    ∃ w, f - complexifyLinearMap (hodgeLaplacianSection o hkl) w ∈
      LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  rw [← comp_add_comp_eq_complexifyLinearMap_hodgeLaplacianSection o hkl hkl']
  exact (isSectionClassicalElliptic_comp_add_comp o hkl hkl'
    ).exists_sub_mem_ker_inf_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M _)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl') one_pos f

/-- **Harmonic complex-valued forms form a finite-dimensional space.** On a compact oriented
Riemannian manifold of dimension `m`, strictly between degree `0` and the top degree, the smooth
complex `(k + 1)`-forms `h` with `d*_ℂ h = 0` and `d_ℂ h = 0` form a finite-dimensional complex
vector space. -/
theorem finiteDimensional_ker_complexifyLinearMap_codifferentialSection_inf_ker
    (hkl : k + 1 + (l + 1) = m) :
    FiniteDimensional ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
      LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  exact (isSectionClassicalElliptic_comp_add_comp o hkl hkl'
    ).finiteDimensional_ker_inf_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M _)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl') one_pos

/-- **Closed complex-valued forms are exact up to harmonic forms.** On a compact oriented
Riemannian manifold of dimension `m`, strictly between degree `0` and the top degree, every smooth
complex `(k + 1)`-form `f` with `d_ℂ f = 0` is `d_ℂ u + h` for a smooth complex `k`-form `u` and a
harmonic `(k + 1)`-form `h`, with `d*_ℂ h = 0` and `d_ℂ h = 0`. -/
theorem ker_complexifyLinearMap_mextDerivSection_eq_range_sup_ker_inf_ker
    (hkl : k + 1 + (l + 1) = m) :
    LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) =
      LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)) ⊔
        (LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
          LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  exact (isSectionClassicalElliptic_comp_add_comp o hkl hkl'
    ).ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M _)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl')
    mextDerivSection_comp_mextDerivSection one_pos

include o in
/-- **The de Rham cohomology of complex-valued forms is finite dimensional.** On a compact oriented
Riemannian manifold of dimension `m`, strictly between degree `0` and the top degree, the de Rham
cohomology `ker d_ℂ ⧸ range d_ℂ` of the smooth complex forms in degree `k + 1` is finite
dimensional. -/
theorem finiteDimensional_ker_complexifyLinearMap_mextDerivSection_quotient_range
    (hkl : k + 1 + (l + 1) = m) :
    FiniteDimensional ℂ (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) ⧸
      (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))).comap
        (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).subtype) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  exact (isSectionClassicalElliptic_comp_add_comp o hkl hkl'
    ).finiteDimensional_ker_quotient_range_of_isFormalAdjoint
    hasSmoothPositiveDensity_riemannianVolume
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M _)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl')
    mextDerivSection_comp_mextDerivSection one_pos

/-- **Harmonic representatives of de Rham cohomology.** On a compact oriented Riemannian manifold
of dimension `m`, strictly between degree `0` and the top degree, the de Rham cohomology
`ker d_ℂ ⧸ range d_ℂ` of the smooth complex forms in degree `k + 1` has the dimension of the space
of harmonic `(k + 1)`-forms `h`, with `d*_ℂ h = 0` and `d_ℂ h = 0`. -/
theorem finrank_ker_complexifyLinearMap_mextDerivSection_quotient_range
    (hkl : k + 1 + (l + 1) = m) :
    Module.finrank ℂ (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) ⧸
      (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))).comap
        (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).subtype) =
      Module.finrank ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  exact (isSectionClassicalElliptic_comp_add_comp o hkl hkl'
    ).finrank_ker_quotient_range_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M _)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_alternatingFormRiemannianMetric o hkl')
    mextDerivSection_comp_mextDerivSection one_pos

end TauCeti
