/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Defs
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Green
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
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic`), and
identifies the resulting harmonic sections with the harmonic forms of `M`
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
`disjoint_range_complexifyLinearMap_mextDerivSection_ker_complexifyLinearMap_codifferentialSection`;
* the cohomology `ker d_ℂ ⧸ range d_ℂ` of the complex of smooth sections
  (`TauCeti.complexifiedDeRhamCohomologySucc`) is isomorphic to the space of harmonic sections
  (`TauCeti.complexifiedDeRhamCohomologySuccEquivHarmonic`, an instance of
  `TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv`), which sends a class
  to a harmonic representative, so it is finite-dimensional
  (`TauCeti.finiteDimensional_complexifiedDeRhamCohomologySucc`), of the dimension of the harmonic
  sections (`TauCeti.finrank_complexifiedDeRhamCohomologySucc`).

**Comparison with the harmonic forms.** In every positive degree `k + 1 ≤ m`, a smooth section of
`ℂ ⊗ Λᵏ⁺¹ T*M` is killed by `d*_ℂ` and `d_ℂ` exactly when its real and imaginary parts, read as
smooth forms, are harmonic forms, in the kernel of the Hodge Laplacian (`TauCeti.harmonicForms`)
(`TauCeti.mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff`). So the complex dimension
of these sections is the real dimension of the harmonic forms
(`TauCeti.finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms`).
In every degree the cohomology of the complexified complex of smooth sections is the de Rham
cohomology with complex coefficients
(`TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative.Complexification`), so it has
complex dimension the Betti number: in every positive degree `k + 1`, `dim H^{k+1}_{dR}(M)`
(`finrank_ker_quotient_range_complexifyLinearMap_mextDerivSection_eq_finrank_deRhamCohomology`),
in degree `0`, `dim H^0_{dR}(M)`
(`TauCeti.finrank_ker_complexifyLinearMap_mextDerivSection_zero_eq_finrank_deRhamCohomology`), and
in the top degree, where it is the quotient of all sections by the range of `d_ℂ`, the same
(`TauCeti.finrank_quotient_range_complexifyLinearMap_mextDerivSection_eq_finrank_deRhamCohomology`).
The Hodge theory of elliptic complexes and the Hodge theory of the Hodge Laplacian on forms thus
describe the same objects.

At the two ends of the complex only one of `d_ℂ` and `d*_ℂ` acts nontrivially: the Hodge Laplacian
is `Δ_ℂ = d*_ℂ d_ℂ` on functions and `Δ_ℂ = d_ℂ d*_ℂ` on `m`-forms, and the same theory applies
with the zero operator in place of the missing neighbour. In positive dimension, the harmonic
functions are those with `d_ℂ h = 0`, which also make up the de Rham cohomology in degree `0`:

* every complex function `f` is `Δ_ℂ w + h` with `d_ℂ h = 0`
  (`TauCeti.exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_mextDerivSection`);
* the complex functions with `d_ℂ h = 0` form a finite-dimensional space
  (`TauCeti.finiteDimensional_ker_complexifyLinearMap_mextDerivSection_zero`).

In every dimension, a complex function has `d_ℂ h = 0` exactly when its real and imaginary parts are
harmonic functions (`TauCeti.mem_ker_complexifyLinearMap_mextDerivSection_zero_iff`), so these
functions have complex dimension the real dimension of the harmonic functions
(`TauCeti.finrank_ker_complexifyLinearMap_mextDerivSection_zero_eq_finrank_harmonicForms`).

Every `m`-form is closed, the harmonic `m`-forms are those with `d*_ℂ h = 0`, and the de Rham
cohomology in degree `m` is the quotient `Γ(ℂ ⊗ Λᵐ T*M) ⧸ range d_ℂ`:

* every complex `m`-form `f` is `Δ_ℂ w + h` with `d*_ℂ h = 0`
  (`TauCeti.exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_codifferentialSection`);
* the harmonic `m`-forms form a finite-dimensional space
  (`TauCeti.finiteDimensional_ker_complexifyLinearMap_codifferentialSection`);
* every complex `m`-form is the sum of an exact form and a harmonic form
  (`TauCeti.range_complexifyLinearMap_mextDerivSection_sup_ker_codifferentialSection_eq_top`);
* the de Rham cohomology in degree `m` is finite dimensional
  (`TauCeti.finiteDimensional_quotient_range_complexifyLinearMap_mextDerivSection`), of the
  dimension of the space of harmonic `m`-forms
  (`TauCeti.finrank_quotient_range_complexifyLinearMap_mextDerivSection`);
* a complex `m`-form has `d*_ℂ h = 0` exactly when its real and imaginary parts are harmonic
  `m`-forms (`TauCeti.mem_ker_complexifyLinearMap_codifferentialSection_iff`), so these forms have
  complex dimension the real dimension of the harmonic `m`-forms
  (`TauCeti.finrank_ker_complexifyLinearMap_codifferentialSection_eq_finrank_harmonicForms`).

**The Green operator and the primitive selector.** In an intermediate degree `0 < k + 1 < m`, the
Green operator `G` of smooth `(k + 1)`-forms, read on sections (`TauCeti.greenOperatorSection`),
commutes with the Hodge Laplacian and satisfies `Δ G Δ = Δ` and `G Δ G = G`; complexification
preserves composition, so the complexification `G_ℂ` satisfies the same identities with `Δ_ℂ`. These
identities characterize the group inverse, so `G_ℂ = Δ_ℂ^#`
(`TauCeti.groupInverse_complexifyLinearMap_hodgeLaplacianSection`). The group inverse of the
elliptic Laplacian of an elliptic complex of order `1` is a classical pseudodifferential operator
of order `-2`, hence so is `G_ℂ`
(`complexifyLinearMap_greenOperatorSection_mem_sectionClassicalPseudodifferentialOperators`
in the namespace `TauCeti`), and composing with the codifferential, of order `1`, the
complexified primitive selector `S_ℂ = d*_ℂ G_ℂ` (`TauCeti.primitiveSelectorSection`) has order `-1`
(`complexifyLinearMap_primitiveSelectorSection_mem_sectionClassicalPseudodifferentialOperators`, in
the namespace `TauCeti`).

The results are split over several files, which compile in parallel: this file proves the
finiteness of the harmonic sections and the Hodge decompositions in intermediate degrees and the
comparison with the harmonic forms; the cohomology `TauCeti.complexifiedDeRhamCohomologySucc` and
its harmonic representatives are in `...Elliptic.DeRham.Hodge.Cohomology`, degree `0` and the top
degree in `...Elliptic.DeRham.Hodge.Ends`, and the Green operator and the primitive selector in
`...Elliptic.DeRham.Hodge.Green`. The common setup, and the disjointness of exact and coclosed
sections, are in `...Elliptic.DeRham.Hodge.Defs`.

## Main results

* `TauCeti.finiteDimensional_ker_complexifyLinearMap_codifferentialSection_inf_ker`: the harmonic
  sections are finite-dimensional.
* `TauCeti.range_complexifyLinearMap_mextDerivSection_sup_ker_inf_ker_sup_range_eq_top`: the
  smooth Hodge decomposition.
* `TauCeti.exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_inf_ker`: every section is
  `Δ_ℂ w + h` with `h` harmonic.
* `TauCeti.ker_complexifyLinearMap_mextDerivSection_eq_range_sup_ker_inf_ker`: closed sections are
  exact up to harmonic ones.
* `TauCeti.complexifiedDeRhamCohomologySuccEquivHarmonic`,
  `TauCeti.sub_complexifiedDeRhamCohomologySuccEquivHarmonic_mk_mem_range`: the cohomology of the
  complexified de Rham complex of smooth sections is represented by the harmonic sections.
* `TauCeti.finrank_complexifiedDeRhamCohomologySucc`: it has the dimension of the harmonic
  sections.
* `TauCeti.mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff`: harmonic sections are
  complexified harmonic forms.
* `TauCeti.finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms`:
  the harmonic sections have the dimension of the harmonic forms.
* `TauCeti.finrank_ker_complexifyLinearMap_mextDerivSection_zero_eq_finrank_harmonicForms`,
  `TauCeti.finrank_ker_complexifyLinearMap_codifferentialSection_eq_finrank_harmonicForms`: the
  same in degree `0` and in the top degree.
* `TauCeti.groupInverse_complexifyLinearMap_hodgeLaplacianSection`: the complexified Green
  operator is the group inverse of the complexified Hodge Laplacian.
* `complexifyLinearMap_greenOperatorSection_mem_sectionClassicalPseudodifferentialOperators`,
  `complexifyLinearMap_primitiveSelectorSection_mem_sectionClassicalPseudodifferentialOperators`, in
  the namespace `TauCeti`: the complexified Green operator and primitive selector are classical
  pseudodifferential operators of orders `-2` and `-1`.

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
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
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
  rw [← comp_add_comp_eq_complexifyLinearMap_hodgeLaplacianSection o hkl hkl']
  have hΔ := isSectionClassicalElliptic_complexifiedDeRhamLaplacian o hkl hkl'
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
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
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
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
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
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
