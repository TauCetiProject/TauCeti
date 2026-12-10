/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.Harmonic
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Green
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
the namespace `TauCeti`). So `S` gains one derivative in the Sobolev scales of the form bundles, the
input to the estimates that make the primitives chosen by `S` depend smoothly on a parameter.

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
  rw [comp_add_comp_eq_complexifyLinearMap_hodgeLaplacianSection o hkl hkl', mul_one]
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

/-- **Exact complex forms meet coclosed ones trivially.** On a compact oriented Riemannian manifold
of dimension `m = k + 1 + l`, a smooth section of `ℂ ⊗ Λᵏ⁺¹ T*M` in the range of `d_ℂ` and killed by
`d*_ℂ` vanishes, since `d*_ℂ` is the formal adjoint of `d_ℂ`. -/
theorem
  disjoint_range_complexifyLinearMap_mextDerivSection_ker_complexifyLinearMap_codifferentialSection
    (hkl : k + 1 + l = m) :
    Disjoint (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)))
      (LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl))) := by
  complexified_gram_metrics n M
  exact ContMDiffSection.disjoint_range_ker_of_forall_integral_inner_eq
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)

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
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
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
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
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
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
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
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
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

end Hodge

/-! ### Comparison with the harmonic forms -/

section HarmonicForms

omit [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x)] in
/-- **A complex subspace of complex sections read through real and imaginary parts.** If a smooth
section of `ℂ ⊗ Λʲ T*M` lies in `K` exactly when its real and imaginary parts, read as smooth
`j`-forms, lie in `H`, then the complex dimension of `K` is the real dimension of `H`. -/
private theorem finrank_eq_finrank_of_forall_mem_iff_ofContMDiffSection {j : ℕ}
    {K : Submodule ℂ Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)⟯}
    {H : Submodule ℝ (SmoothForm I₀ M ℝ j)}
    (h : ∀ u, u ∈ K ↔
      SmoothBundleForm.ofContMDiffSection (realPartLinearMap I₀ _ ∞ _ u) ∈ H ∧
        SmoothBundleForm.ofContMDiffSection (imaginaryPartLinearMap I₀ _ ∞ _ u) ∈ H) :
    finrank ℂ K = finrank ℝ H := by
  set e := SmoothBundleForm.toContMDiffSectionEquiv I₀ ℝ (Trivial M ℝ) j
  rw [← e.finrank_map_eq]
  refine finrank_eq_finrank_of_forall_mem_iff fun u ↦ ?_
  rw [h, Submodule.mem_map_equiv, Submodule.mem_map_equiv,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply,
    SmoothBundleForm.toContMDiffSectionEquiv_symm_apply]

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

/-! ### Degree `0` and the top degree

At the two ends of the de Rham complex only one of `d_ℂ` and `d*_ℂ` acts nontrivially, and the
Hodge Laplacian is `Δ_ℂ = d*_ℂ d_ℂ` on functions and `Δ_ℂ = d_ℂ d*_ℂ` on top forms. The smooth
Hodge theory of elliptic complexes applies with the zero operator in place of the missing
neighbour. -/

section Ends

omit [T2Space M] [CompactSpace M] in
/-- The zero operator on the smooth sections of `ℂ ⊗ Λʲ T*M`, read with the complexified Gram
metric, is formally self-adjoint for every measure. -/
private theorem integral_inner_zero_complexifiedGramMetric {_ : MeasurableSpace M} (μ : Measure M)
    (j : ℕ) :
    letI := (gramMetric (n := n) M j).complexificationNormedAddCommGroup
    letI := (gramMetric (n := n) M j).complexificationInnerProductSpace
    ∀ u v, ∫ x, ⟪(0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)⟯) u x, v x⟫_ℂ ∂μ =
        ∫ x, ⟪u x, (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x)⟯) v x⟫_ℂ ∂μ := by
  intro u v
  let := (gramMetric (n := n) M j).complexificationNormedAddCommGroup
  let := (gramMetric (n := n) M j).complexificationInnerProductSpace
  simp only [LinearMap.zero_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  exact integral_congr_ae (.of_forall fun x ↦ (inner_zero_left _).trans (inner_zero_right _).symm)

omit [CompactSpace M] in
/-- On functions, the Laplacian `0 + d*_ℂ d_ℂ` of the complexified de Rham complex, extended by
the zero operator on the left, is elliptic of order `2 * 1`. -/
private theorem isSectionClassicalElliptic_zero_add_comp (hkl : 0 + (l + 1) = m)
    (hkl' : 0 + 1 + l = m) :
    IsSectionClassicalElliptic (2 * 1)
      ((0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) ∘ₗ 0 +
        complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
          complexifyLinearMap (mextDerivSection I₀ M 0)) := by
  rw [LinearMap.zero_comp, zero_add,
    ← complexifyLinearMap_hodgeLaplacianSection_zero_add_one_eq_comp o hkl hkl', mul_one]
  exact isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o hkl

omit [CompactSpace M] in
/-- In the top degree, the Laplacian `d_ℂ d*_ℂ + 0` of the complexified de Rham complex, extended
by the zero operator on the right, is elliptic of order `2 * 1`. -/
private theorem isSectionClassicalElliptic_comp_add_zero (hkl : k + 1 + 0 = m) :
    IsSectionClassicalElliptic (2 * 1)
      (complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
          complexifyLinearMap (codifferentialSection o hkl) +
        (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
            Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
              fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∘ₗ
          0) := by
  rw [LinearMap.zero_comp, add_zero,
    ← complexifyLinearMap_hodgeLaplacianSection_add_one_zero_eq_comp o hkl, mul_one]
  exact isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o hkl

/-- The elliptic-complex form of
`TauCeti.exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_mextDerivSection`. -/
private theorem exists_sub_zero_comp_add_comp_mem_ker_inf_ker
    (hkl : 0 + (l + 1) = m) (hkl' : 0 + 1 + l = m)
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) :
    ∃ w, f - ((0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
        Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) ∘ₗ 0 +
        complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
          complexifyLinearMap (mextDerivSection I₀ M 0) :
        _ →ₗ[ℂ] Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) w ∈
      LinearMap.ker (0 : _ →ₗ[ℂ] Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M 0)) := by
  have hΔ := isSectionClassicalElliptic_zero_add_comp o hkl hkl'
  have h0 : (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) ∈
      sectionClassicalPseudodifferentialOperators 1 := zero_mem _
  complexified_gram_metrics n M
  exact hΔ.exists_sub_mem_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M 0).isContMDiffRiemannianBundle_rclikeToReal_complexification h0 h0
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M 0)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl') (integral_inner_zero_complexifiedGramMetric _ 0)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl') one_pos f

/-- **The Hodge decomposition of complex-valued functions.** On a compact oriented Riemannian
manifold of positive dimension `m`, every smooth complex-valued function, read as a complex
`0`-form `f`, is `Δ_ℂ w + h` for a smooth complex `0`-form `w` and a `0`-form `h` with
`d_ℂ h = 0`. -/
theorem exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_mextDerivSection
    (hkl : 0 + (l + 1) = m)
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) :
    ∃ w, f - complexifyLinearMap (hodgeLaplacianSection o hkl) w ∈
      LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M 0)) := by
  have hkl' : 0 + 1 + l = m := by omega
  obtain ⟨w, hw⟩ := exists_sub_zero_comp_add_comp_mem_ker_inf_ker o hkl hkl' f
  rw [LinearMap.zero_comp, zero_add (complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
    complexifyLinearMap (mextDerivSection I₀ M 0))] at hw
  refine ⟨w, ?_⟩
  rw [complexifyLinearMap_hodgeLaplacianSection_zero_add_one_eq_comp o hkl hkl']
  exact (Submodule.mem_inf.1 hw).2

include o in
/-- **Complex-valued functions with vanishing differential form a finite-dimensional space.** On
a compact oriented Riemannian manifold of positive dimension `m`, the smooth complex `0`-forms `h`
with `d_ℂ h = 0`, which are the harmonic `0`-forms and the de Rham cohomology of the complex forms
in degree `0`, form a finite-dimensional complex vector space. -/
theorem finiteDimensional_ker_complexifyLinearMap_mextDerivSection_zero (hkl : 0 + (l + 1) = m) :
    FiniteDimensional ℂ ↥(LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M 0))) := by
  have hkl' : 0 + 1 + l = m := by omega
  have hΔ := isSectionClassicalElliptic_zero_add_comp o hkl hkl'
  have h0 : (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) ∈
      sectionClassicalPseudodifferentialOperators 1 := zero_mem _
  suffices h : FiniteDimensional ℂ
      ↥(LinearMap.ker (0 : _ →ₗ[ℂ]
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) ⊓
        LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M 0))) by
    rwa [LinearMap.ker_zero, top_inf_eq] at h
  complexified_gram_metrics n M
  exact hΔ.finiteDimensional_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M 0).isContMDiffRiemannianBundle_rclikeToReal_complexification h0 h0
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M 0)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl') (integral_inner_zero_complexifiedGramMetric _ 0)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl') one_pos

/-- The elliptic-complex form of
`TauCeti.exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_codifferentialSection`. -/
private theorem exists_sub_comp_add_zero_comp_mem_ker_inf_ker
    (hkl : k + 1 + 0 = m)
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    ∃ w, f - (complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
          complexifyLinearMap (codifferentialSection o hkl) +
        (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
        Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∘ₗ 0 :
        _ →ₗ[ℂ] Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) w ∈
      LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (0 : _ →ₗ[ℂ]
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) := by
  have hΔ := isSectionClassicalElliptic_comp_add_zero o hkl
  have h0 : (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∈
      sectionClassicalPseudodifferentialOperators 1 := zero_mem _
  complexified_gram_metrics n M
  exact hΔ.exists_sub_mem_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl) h0 h0 (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_zero_complexifiedGramMetric _ (k + 1)) one_pos f

/-- **The Hodge decomposition of complex-valued top forms.** On a compact oriented Riemannian
manifold of dimension `m = k + 1`, every smooth complex `m`-form `f` is `Δ_ℂ w + h` for a smooth
complex `m`-form `w` and an `m`-form `h` with `d*_ℂ h = 0`. -/
theorem exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_codifferentialSection
    (hkl : k + 1 + 0 = m)
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    ∃ w, f - complexifyLinearMap (hodgeLaplacianSection o hkl) w ∈
      LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) := by
  obtain ⟨w, hw⟩ := exists_sub_comp_add_zero_comp_mem_ker_inf_ker o hkl f
  rw [LinearMap.zero_comp, add_zero (complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
    complexifyLinearMap (codifferentialSection o hkl))] at hw
  refine ⟨w, ?_⟩
  rw [complexifyLinearMap_hodgeLaplacianSection_add_one_zero_eq_comp o hkl]
  exact (Submodule.mem_inf.1 hw).1

/-- **Harmonic complex-valued top forms form a finite-dimensional space.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, the smooth complex `m`-forms `h` with `d*_ℂ h = 0`
form a finite-dimensional complex vector space. -/
theorem finiteDimensional_ker_complexifyLinearMap_codifferentialSection (hkl : k + 1 + 0 = m) :
    FiniteDimensional ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl))) := by
  have hΔ := isSectionClassicalElliptic_comp_add_zero o hkl
  have h0 : (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∈
      sectionClassicalPseudodifferentialOperators 1 := zero_mem _
  suffices h : FiniteDimensional ℂ
      ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓
        LinearMap.ker (0 : _ →ₗ[ℂ]
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯)) by
    rwa [LinearMap.ker_zero, inf_top_eq] at h
  complexified_gram_metrics n M
  exact hΔ.finiteDimensional_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl) h0 h0 (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_zero_complexifiedGramMetric _ (k + 1)) one_pos

/-- **Complex-valued top forms are exact up to harmonic forms.** On a compact oriented Riemannian
manifold of dimension `m = k + 1`, every smooth complex `m`-form is `d_ℂ u + h` for a smooth
complex `k`-form `u` and an `m`-form `h` with `d*_ℂ h = 0`. -/
theorem range_complexifyLinearMap_mextDerivSection_sup_ker_codifferentialSection_eq_top
    (hkl : k + 1 + 0 = m) :
    LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)) ⊔
        LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) = ⊤ := by
  have hΔ := isSectionClassicalElliptic_comp_add_zero o hkl
  have h0 : (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∈
      sectionClassicalPseudodifferentialOperators 1 := zero_mem _
  suffices h : LinearMap.ker (0 : _ →ₗ[ℂ]
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) =
      LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)) ⊔
        (LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ⊓ LinearMap.ker 0) by
    rw [LinearMap.ker_zero, inf_top_eq] at h
    exact h.symm
  complexified_gram_metrics n M
  exact hΔ.ker_eq_range_sup_ker_inf_ker hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl) h0 h0 (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_zero_complexifiedGramMetric _ (k + 1)) (LinearMap.zero_comp _) one_pos

/-- In the top degree, the exact complex `m`-forms and the harmonic ones, killed by `d*_ℂ`, are
complementary subspaces of the smooth complex `m`-forms. -/
private theorem isCompl_range_complexifyLinearMap_mextDerivSection_ker_codifferentialSection
    (hkl : k + 1 + 0 = m) :
    IsCompl (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)))
      (LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl))) :=
  ⟨disjoint_range_complexifyLinearMap_mextDerivSection_ker_complexifyLinearMap_codifferentialSection
      o hkl,
    codisjoint_iff.2
      (range_complexifyLinearMap_mextDerivSection_sup_ker_codifferentialSection_eq_top o hkl)⟩

include o in
/-- **The top-degree de Rham cohomology of complex-valued forms is finite dimensional.** On a
compact oriented Riemannian manifold of dimension `m = k + 1`, the de Rham cohomology
`Γ(ℂ ⊗ Λᵐ T*M) ⧸ range d_ℂ` of the smooth complex forms in the top degree, where every form is
closed, is finite dimensional. -/
theorem finiteDimensional_quotient_range_complexifyLinearMap_mextDerivSection
    (hkl : k + 1 + 0 = m) :
    FiniteDimensional ℂ
      (Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ ⧸
        LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))) :=
  have := finiteDimensional_ker_complexifyLinearMap_codifferentialSection o hkl
  (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_range_complexifyLinearMap_mextDerivSection_ker_codifferentialSection o hkl)
    ).symm.finiteDimensional

/-- **The top-degree de Rham cohomology of complex-valued forms has the dimension of the harmonic
forms.** On a compact oriented Riemannian manifold of dimension `m = k + 1`, the de Rham
cohomology `Γ(ℂ ⊗ Λᵐ T*M) ⧸ range d_ℂ` of the smooth complex forms in the top degree has the
dimension of the space of harmonic `m`-forms `h`, with `d*_ℂ h = 0`. -/
theorem finrank_quotient_range_complexifyLinearMap_mextDerivSection (hkl : k + 1 + 0 = m) :
    Module.finrank ℂ
      (Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ ⧸
        LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))) =
      Module.finrank ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl))) :=
  (Submodule.quotientEquivOfIsCompl _ _
    (isCompl_range_complexifyLinearMap_mextDerivSection_ker_codifferentialSection o hkl)
    ).finrank_eq

/-! #### Comparison with the harmonic forms at the ends -/

/-- **Complex functions with vanishing differential are complexified harmonic functions.** On a
compact oriented Riemannian manifold of dimension `m`, a smooth complex `0`-form `u` satisfies
`d_ℂ u = 0` exactly when its real and imaginary parts, read as smooth functions, are harmonic. -/
theorem mem_ker_complexifyLinearMap_mextDerivSection_zero_iff (hl : 0 + l = m)
    (u : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) :
    u ∈ LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M 0)) ↔
      SmoothBundleForm.ofContMDiffSection (realPartLinearMap I₀ _ ∞ _ u) ∈ harmonicForms o hl ∧
        SmoothBundleForm.ofContMDiffSection (imaginaryPartLinearMap I₀ _ ∞ _ u) ∈
          harmonicForms o hl := by
  simp only [ofContMDiffSection_mem_harmonicForms_zero_iff, mem_ker_complexifyLinearMap_iff]

/-- **Complex functions with vanishing differential have the dimension of the harmonic
functions.** On a compact oriented Riemannian manifold of dimension `m`, the complex dimension of
the space of smooth complex `0`-forms `u` with `d_ℂ u = 0` is the real dimension of the space of
harmonic functions. -/
theorem finrank_ker_complexifyLinearMap_mextDerivSection_zero_eq_finrank_harmonicForms
    (hl : 0 + l = m) :
    finrank ℂ ↥(LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M 0))) =
      finrank ℝ (harmonicForms o hl) :=
  finrank_eq_finrank_of_forall_mem_iff_ofContMDiffSection
    (mem_ker_complexifyLinearMap_mextDerivSection_zero_iff o hl)

/-- **Coclosed complex top forms are complexified harmonic top forms.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, a smooth complex `m`-form `u` satisfies
`d*_ℂ u = 0` exactly when its real and imaginary parts, read as smooth `m`-forms, are harmonic
forms. -/
theorem mem_ker_complexifyLinearMap_codifferentialSection_iff (hkl : k + 1 + 0 = m)
    (u : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    u ∈ LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) ↔
      SmoothBundleForm.ofContMDiffSection (realPartLinearMap I₀ _ ∞ _ u) ∈ harmonicForms o hkl ∧
        SmoothBundleForm.ofContMDiffSection (imaginaryPartLinearMap I₀ _ ∞ _ u) ∈
          harmonicForms o hkl := by
  simp only [ofContMDiffSection_mem_harmonicForms_top_iff, mem_ker_complexifyLinearMap_iff]

/-- **Coclosed complex top forms have the dimension of the harmonic top forms.** On a compact
oriented Riemannian manifold of dimension `m = k + 1`, the complex dimension of the space of
smooth complex `m`-forms `u` with `d*_ℂ u = 0` is the real dimension of the space of harmonic
`m`-forms. -/
theorem finrank_ker_complexifyLinearMap_codifferentialSection_eq_finrank_harmonicForms
    (hkl : k + 1 + 0 = m) :
    finrank ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl))) =
      finrank ℝ (harmonicForms o hkl) :=
  finrank_eq_finrank_of_forall_mem_iff_ofContMDiffSection
    (mem_ker_complexifyLinearMap_codifferentialSection_iff o hkl)

end Ends

/-! ### The Green operator and the primitive selector -/

section Green

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m)

/-- The complexified Green operator commutes with the complexified Hodge Laplacian. -/
private theorem commute_complexifyLinearMap_hodgeLaplacianSection_greenOperatorSection :
    Commute (complexifyLinearMap (hodgeLaplacianSection o hkl'))
      (complexifyLinearMap (greenOperatorSection o hkl hkl')) := by
  rw [commute_iff_eq, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    ← complexifyLinearMap_comp, ← complexifyLinearMap_comp,
    ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
    (commute_hodgeLaplacianSection_greenOperatorSection o hkl hkl').eq]

/-- `Δ_ℂ G_ℂ Δ_ℂ = Δ_ℂ` for the complexified Green operator. -/
private theorem complexifyLinearMap_hodgeLaplacianSection_comp_greenOperatorSection_comp :
    complexifyLinearMap (hodgeLaplacianSection o hkl') ∘ₗ
        complexifyLinearMap (greenOperatorSection o hkl hkl') ∘ₗ
          complexifyLinearMap (hodgeLaplacianSection o hkl') =
      complexifyLinearMap (hodgeLaplacianSection o hkl') := by
  rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp,
    hodgeLaplacianSection_comp_greenOperatorSection_comp_hodgeLaplacianSection]

/-- The range and the kernel of the complexified Hodge Laplacian on `ℂ ⊗ Λᵏ⁺¹ T*M` are
complementary, in an intermediate degree `0 < k + 1 < m`: the complexified Green operator commutes
with `Δ_ℂ` and satisfies `Δ_ℂ G_ℂ Δ_ℂ = Δ_ℂ`. -/
theorem isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection :
    IsCompl (LinearMap.range (complexifyLinearMap (hodgeLaplacianSection o hkl')))
      (LinearMap.ker (complexifyLinearMap (hodgeLaplacianSection o hkl'))) := by
  have hkl : k + 1 + 1 + l = m := by omega
  exact LinearMap.isCompl_range_ker_of_commute
    (commute_complexifyLinearMap_hodgeLaplacianSection_greenOperatorSection o hkl hkl')
    (complexifyLinearMap_hodgeLaplacianSection_comp_greenOperatorSection_comp o hkl hkl')

/-- **The complexified Green operator is the group inverse of the complexified Hodge Laplacian.**
On a compact oriented Riemannian manifold of dimension `m`, in a degree `k + 1` with
`0 < k + 1 < m`, the complexification `G_ℂ` of the Green operator of smooth `(k + 1)`-forms
(`TauCeti.greenOperatorSection`) is the group inverse `Δ_ℂ^#` of the complexified Hodge
Laplacian: it vanishes on the harmonic sections of `ℂ ⊗ Λᵏ⁺¹ T*M` and inverts `Δ_ℂ` on its
range. -/
theorem groupInverse_complexifyLinearMap_hodgeLaplacianSection
    (h : IsCompl (LinearMap.range (complexifyLinearMap (hodgeLaplacianSection o hkl')))
      (LinearMap.ker (complexifyLinearMap (hodgeLaplacianSection o hkl')))) :
    (complexifyLinearMap (hodgeLaplacianSection o hkl')).groupInverse h =
      complexifyLinearMap (greenOperatorSection o hkl hkl') := by
  refine LinearMap.groupInverse_eq_of_commute h
    (commute_complexifyLinearMap_hodgeLaplacianSection_greenOperatorSection o hkl hkl')
    (complexifyLinearMap_hodgeLaplacianSection_comp_greenOperatorSection_comp o hkl hkl') ?_
  rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp,
    greenOperatorSection_comp_hodgeLaplacianSection_comp_greenOperatorSection]

/-- **The complexified Green operator is pseudodifferential of order `-2`.** On a compact oriented
Riemannian manifold of positive dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, the
complexification of the Green operator of smooth `(k + 1)`-forms is a classical
pseudodifferential operator of order `-2` on the sections of `ℂ ⊗ Λᵏ⁺¹ T*M`, as the group inverse
of the complexified Hodge Laplacian, which is elliptic of order `2`. -/
theorem complexifyLinearMap_greenOperatorSection_mem_sectionClassicalPseudodifferentialOperators
    [NeZero n] :
    complexifyLinearMap (greenOperatorSection o hkl hkl') ∈
      sectionClassicalPseudodifferentialOperators (-2) := by
  rw [← groupInverse_complexifyLinearMap_hodgeLaplacianSection o hkl hkl'
    (isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection o hkl')]
  generalize isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection o hkl' = h
  have hΔ := isSectionClassicalElliptic_complexifiedDeRhamLaplacian o hkl' hkl
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl' hkl
  -- The elliptic theory states the result for `Δ_ℂ` written as `d_ℂ d*_ℂ + d*_ℂ d_ℂ`; the
  -- complementarity `h` mentions `Δ_ℂ`, so it is rewritten along with the goal.
  revert h
  rw [← comp_add_comp_eq_complexifyLinearMap_hodgeLaplacianSection o hkl' hkl]
  intro h
  complexified_gram_metrics n M
  have hG := hΔ.groupInverse_comp_add_comp_mem_sectionClassicalPseudodifferentialOperators
    hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl')
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl) h
  norm_num at hG
  exact hG

/-- **The complexified primitive selector is pseudodifferential of order `-1`.** On a compact
oriented Riemannian manifold of positive dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`,
the complexification of the primitive selector `S = d* ∘ G` from smooth `(k + 1)`-forms to
`k`-forms is a classical pseudodifferential operator of order `-1`, from the sections of
`ℂ ⊗ Λᵏ⁺¹ T*M` to those of `ℂ ⊗ Λᵏ T*M`: the codifferential has order `1` and the Green operator
order `-2`. -/
theorem
  complexifyLinearMap_primitiveSelectorSection_mem_sectionClassicalPseudodifferentialOperators
    [NeZero n] :
    complexifyLinearMap (primitiveSelectorSection o hkl hkl') ∈
      sectionClassicalPseudodifferentialOperators (-1) := by
  have hS := comp_mem_sectionClassicalPseudodifferentialOperators
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl')
    (complexifyLinearMap_greenOperatorSection_mem_sectionClassicalPseudodifferentialOperators o hkl
      hkl')
  rw [← complexifyLinearMap_comp, ← primitiveSelectorSection_def] at hS
  norm_num at hS
  exact hS

end Green

end TauCeti
