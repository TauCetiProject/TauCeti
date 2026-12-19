/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Defs
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification

/-!
# The cohomology of the complexified de Rham complex and harmonic sections

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a
smooth metric, of dimension `m`. In every degree `k + 1` with `0 < k + 1 < m`, the cohomology
`ker d_ℂ ⧸ range d_ℂ` at `ℂ ⊗ Λᵏ⁺¹ T*M` of the complexified de Rham complex of smooth sections
(`TauCeti.complexifiedDeRhamCohomologySucc`) is isomorphic to the space of harmonic sections, killed
by `d*_ℂ` and `d_ℂ` (`TauCeti.complexifiedDeRhamCohomologySuccEquivHarmonic`, an instance of
`TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv`), which sends a class to a harmonic
representative (`TauCeti.sub_complexifiedDeRhamCohomologySuccEquivHarmonic_mk_mem_range`). So it is
finite-dimensional (`TauCeti.finiteDimensional_complexifiedDeRhamCohomologySucc`), of the dimension
of the harmonic sections (`TauCeti.finrank_complexifiedDeRhamCohomologySucc`).

The setting is in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Defs`, and the
Hodge decomposition in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Basic`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes, the de Rham complex and its cohomology).
* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes).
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

/-- **The cohomology of the complexified de Rham complex is represented by harmonic sections.** On a
compact oriented Riemannian manifold of dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`,
the cohomology `ker d_ℂ ⧸ range d_ℂ` at `ℂ ⊗ Λᵏ⁺¹ T*M` of the complex of smooth sections is
isomorphic to the space of harmonic sections, killed by `d*_ℂ` and `d_ℂ`. The inverse sends a
harmonic section to its class
(`TauCeti.complexifiedDeRhamCohomologySuccEquivHarmonic_symm_apply`). This is
`TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv` for the complexified de Rham complex. -/
noncomputable def complexifiedDeRhamCohomologySuccEquivHarmonic (hkl : k + 1 + (l + 1) = m) :
    complexifiedDeRhamCohomologySucc n M k ≃ₗ[ℂ]
      ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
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
  exact hΔ.kerQuotientRangeEquiv hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl')
    (complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection M k) one_pos

/-- The isomorphism `TauCeti.complexifiedDeRhamCohomologySuccEquivHarmonic` sends the class of a
harmonic section to itself. -/
@[simp]
theorem complexifiedDeRhamCohomologySuccEquivHarmonic_symm_apply (hkl : k + 1 + (l + 1) = m)
    (h : ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
      LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))))) :
    (complexifiedDeRhamCohomologySuccEquivHarmonic o hkl).symm h =
      Submodule.Quotient.mk (⟨h, (Submodule.mem_inf.1 h.property).2⟩ :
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
  exact hΔ.kerQuotientRangeEquiv_symm_apply hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl')
    (complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection M k) one_pos h

/-- **The harmonic representative of a complex de Rham class.** The isomorphism
`TauCeti.complexifiedDeRhamCohomologySuccEquivHarmonic` sends the class of a smooth section `f` of
`ℂ ⊗ Λᵏ⁺¹ T*M` with `d_ℂ f = 0` to a harmonic section differing from `f` by an element of the range
of `d_ℂ`. -/
theorem sub_complexifiedDeRhamCohomologySuccEquivHarmonic_mk_mem_range (hkl : k + 1 + (l + 1) = m)
    (f : LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) :
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) -
        (complexifiedDeRhamCohomologySuccEquivHarmonic o hkl (Submodule.Quotient.mk f) :
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∈
      LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)) := by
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
  exact hΔ.sub_kerQuotientRangeEquiv_mk_mem_range hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl')
    (complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection M k) one_pos f

include o in
/-- **The cohomology of the complexified de Rham complex is finite-dimensional** in every degree
`k + 1` with `0 < k + 1 < m`. -/
theorem finiteDimensional_complexifiedDeRhamCohomologySucc (hkl : k + 1 + (l + 1) = m) :
    FiniteDimensional ℂ (complexifiedDeRhamCohomologySucc n M k) := by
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
  exact hΔ.finiteDimensional_ker_quotient_range hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl')
    (complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection M k) one_pos

/-- **The cohomology of the complexified de Rham complex has the dimension of the harmonic
sections.** On a compact oriented Riemannian manifold of dimension `m`, in a degree `k + 1` with
`0 < k + 1 < m`, the cohomology `ker d_ℂ ⧸ range d_ℂ` at `ℂ ⊗ Λᵏ⁺¹ T*M` of the complex of smooth
sections has the complex dimension of the space of harmonic sections, killed by `d*_ℂ` and
`d_ℂ`. -/
theorem finrank_complexifiedDeRhamCohomologySucc (hkl : k + 1 + (l + 1) = m) :
    finrank ℂ (complexifiedDeRhamCohomologySucc n M k) =
      finrank ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))) :=
  (complexifiedDeRhamCohomologySuccEquivHarmonic o hkl).finrank_eq

end TauCeti
