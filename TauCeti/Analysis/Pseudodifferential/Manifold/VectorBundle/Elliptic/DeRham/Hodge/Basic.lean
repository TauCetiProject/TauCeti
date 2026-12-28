/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Defs
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative.Complexification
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
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic`) in the
intermediate degrees, and identifies the resulting harmonic sections with the harmonic forms of `M`
(`TauCeti.Geometry.Manifold.DeRham.Harmonic`).

The fibres of `ℂ ⊗ Λʲ T*M` carry the Hermitian metric complexifying the Gram metric of
`j`-forms (`Bundle.ContMDiffRiemannianMetric.complexificationInnerProductSpace`), for which
`d*_ℂ` is the formal adjoint of `d_ℂ` with respect to the Riemannian volume, since `d*` is the
formal adjoint of `d` (`TauCeti.integral_inner_complexifyLinearMap_mextDerivSection`). In every
degree `k + 1` with `0 < k + 1 < m`:

* the smooth sections `h` of `ℂ ⊗ Λᵏ⁺¹ T*M` with `d_ℂ h = 0` and `d*_ℂ h = 0`, the **harmonic
  sections**, form a finite-dimensional space
  (`TauCeti.finiteDimensional_ker_complexifyLinearMap_codifferentialSection_inf_ker`);
* every smooth section `f` of `ℂ ⊗ Λᵏ⁺¹ T*M` is `Δ_ℂ w + h` with `h` harmonic
  (`TauCeti.exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_inf_ker`);
* every smooth section is `d_ℂ α + h + d*_ℂ β` with `h` harmonic, the **Hodge decomposition**
  (`TauCeti.range_complexifyLinearMap_mextDerivSection_sup_ker_inf_ker_sup_range_eq_top`), and a
  section killed by `d_ℂ` is `d_ℂ α + h`
  (`TauCeti.ker_complexifyLinearMap_mextDerivSection_eq_range_sup_ker_inf_ker`), where `d_ℂ α` and
  `h` are unique since exact sections are orthogonal to those killed by `d*_ℂ`, see
`disjoint_range_complexifyLinearMap_mextDerivSection_ker_complexifyLinearMap_codifferentialSection`.

**Comparison with the harmonic forms.** In every positive degree `k + 1 ≤ m`, a smooth section of
`ℂ ⊗ Λᵏ⁺¹ T*M` is killed by `d*_ℂ` and `d_ℂ` exactly when its real and imaginary parts, read as
smooth forms, are harmonic forms, in the kernel of the Hodge Laplacian (`TauCeti.harmonicForms`)
(`TauCeti.mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff`). So the complex dimension
of these sections is the real dimension of the harmonic forms
(`TauCeti.finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms`).

The rest of the theory is split over sibling files, which compile in parallel:

* `...Elliptic.DeRham.Hodge.Defs`: the common setup, and the disjointness of exact and coclosed
  sections;
* `...Elliptic.DeRham.Hodge.Cohomology`: the cohomology `TauCeti.complexifiedDeRhamCohomologySucc`
  of the complex of smooth sections and its harmonic representatives;
* `...Elliptic.DeRham.Hodge.Ends`: degree `0` and the top degree, where one of `d_ℂ` and `d*_ℂ` is
  replaced by the zero operator;
* `...Elliptic.DeRham.Hodge.Green`: the complexified Green operator and primitive selector as
  classical pseudodifferential operators.

## Main results

* `TauCeti.finiteDimensional_ker_complexifyLinearMap_codifferentialSection_inf_ker`: the harmonic
  sections are finite-dimensional.
* `TauCeti.range_complexifyLinearMap_mextDerivSection_sup_ker_inf_ker_sup_range_eq_top`: the
  smooth Hodge decomposition.
* `TauCeti.exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_inf_ker`: every section is
  `Δ_ℂ w + h` with `h` harmonic.
* `TauCeti.ker_complexifyLinearMap_mextDerivSection_eq_range_sup_ker_inf_ker`: closed sections are
  exact up to harmonic ones.
* `TauCeti.mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff`: harmonic sections are
  complexified harmonic forms.
* `TauCeti.finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms`:
  the harmonic sections have the dimension of the harmonic forms.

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

open DeRhamHodge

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
  have hP := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M k
  have hP' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl
  have hQ := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M (k + 1)
  have hQ' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl'
  complexified_gram_metrics n M
  exact hΔ.finiteDimensional_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl') one_pos

/-- **The Hodge decomposition of complex forms by the Laplacian.** On a compact oriented Riemannian
manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, every smooth section `f` of
`ℂ ⊗ Λᵏ⁺¹ T*M` is `Δ_ℂ w + h` for a smooth section `w` of `ℂ ⊗ Λᵏ⁺¹ T*M` and a harmonic section
`h`, with `d*_ℂ h = 0` and `d_ℂ h = 0`. -/
theorem exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_inf_ker
    (hkl : k + 1 + (l + 1) = m)
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    ∃ w, f - complexifyLinearMap (hodgeLaplacianSection o hkl) w ∈
      LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) := by
  have hkl' : k + 1 + 1 + l = m := by omega
  rw [(complexifyLinearMap_hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl
    hkl').trans (add_comm _ _)]
  have hΔ := isSectionClassicalElliptic_complexifiedDeRhamLaplacian o hkl hkl'
  have hP := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M k
  have hP' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl
  have hQ := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M (k + 1)
  have hQ' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl'
  complexified_gram_metrics n M
  exact hΔ.exists_sub_mem_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl') one_pos f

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
  have hP := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M k
  have hP' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl
  have hQ := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M (k + 1)
  have hQ' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl'
  complexified_gram_metrics n M
  exact hΔ.ker_eq_range_sup_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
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
  have hP := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M k
  have hP' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl
  have hQ := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M (k + 1)
  have hQ' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl'
  complexified_gram_metrics n M
  exact hΔ.range_sup_ker_inf_ker_sup_range_eq_top hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl') one_pos

end Hodge

/-! ### Comparison with the harmonic forms -/

section HarmonicForms

/-- **Harmonic complex sections are complexified harmonic forms.** On a compact oriented Riemannian
manifold of dimension `m = k + 1 + l`, a smooth section of `ℂ ⊗ Λᵏ⁺¹ T*M` is killed by `d*_ℂ` and
`d_ℂ` exactly when its real and imaginary parts, read as smooth `(k + 1)`-forms, are harmonic
forms, in the kernel of the Hodge Laplacian. -/
theorem mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff
    (hkl : k + 1 + l = m)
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
oriented Riemannian manifold of dimension `m = k + 1 + l`, the complex dimension of the space of
smooth sections of `ℂ ⊗ Λᵏ⁺¹ T*M` killed by `d*_ℂ` and `d_ℂ` is the real dimension of the space of
harmonic `(k + 1)`-forms. -/
theorem finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms
    (hkl : k + 1 + l = m) :
    finrank ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) =
      finrank ℝ (harmonicForms o hkl) :=
  finrank_eq_finrank_of_forall_mem_iff_ofContMDiffSection
    (mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff o hkl)

end HarmonicForms

end TauCeti
