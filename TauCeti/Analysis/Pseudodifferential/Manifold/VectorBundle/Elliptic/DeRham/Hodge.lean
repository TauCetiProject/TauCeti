/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Complexification
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.HodgeTheorem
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

Reading the real structure of the fibres off their Hermitian metrics, the smooth Hodge theory of
elliptic complexes
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic`) also
applies to this complex directly, for the Hermitian metrics complexifying the Gram metrics,
for which `d*_ℂ` is the formal adjoint of `d_ℂ`
(`TauCeti.integral_inner_complexifyLinearMap_mextDerivSection`). In the degrees `0 < k + 1 < m`:

* every complex `(k + 1)`-form is `d_ℂ α + h + d*_ℂ β` with `h` harmonic, the **Hodge
  decomposition**
  (`TauCeti.range_complexifyLinearMap_mextDerivSection_sup_ker_inf_ker_sup_range_eq_top`),
  where exact forms meet coclosed ones trivially, see
`disjoint_range_complexifyLinearMap_mextDerivSection_ker_complexifyLinearMap_codifferentialSection`;
* the cohomology `ker d_ℂ ⧸ range d_ℂ` (`TauCeti.complexifiedDeRhamCohomologySucc`) is isomorphic
  to the space of harmonic forms (`TauCeti.complexifiedDeRhamCohomologySuccEquivHarmonic`, an
  instance of `TauCeti.IsSectionClassicalElliptic.kerQuotientRangeEquiv`), which sends a class
  to a harmonic representative
  (`TauCeti.sub_complexifiedDeRhamCohomologySuccEquivHarmonic_mk_mem_range`), so it is
  finite-dimensional (`TauCeti.finiteDimensional_complexifiedDeRhamCohomologySucc`).

**Comparison with the harmonic forms.** In every positive degree `k + 1 ≤ m`, a complex
`(k + 1)`-form is harmonic exactly when its real and imaginary parts, read as smooth forms, are
harmonic forms, in the kernel of the Hodge Laplacian (`TauCeti.harmonicForms`)
(`TauCeti.mem_ker_complexifyLinearMap_codifferentialSection_inf_ker_iff`). So the complex dimension
of the harmonic complex forms is the real dimension of the harmonic forms
(`TauCeti.finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms`).
In the degrees `0 < k + 1 < m`, by the Hodge theorem for de Rham cohomology
(`TauCeti.harmonicFormsEquivDeRhamCohomology`) the cohomology of the complexified complex of smooth
sections has complex dimension the Betti number `dim H^{k+1}_{dR}(M)`
(`TauCeti.finrank_complexifiedDeRhamCohomologySucc_eq_finrank_deRhamCohomology`). The Hodge theory
of elliptic complexes and the Hodge theory of the Hodge Laplacian on forms thus describe the same
objects.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  Chapter 6 (the Hodge theorem).
* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (the de Rham complex as an elliptic complex).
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
  {m k l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

local instance instIsContinuousRiemannianBundleTangentSpaceDeRhamHodge :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)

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

section Measure

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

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
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl')
    one_pos f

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
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl')
    one_pos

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
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl')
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
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl')
    mextDerivSection_comp_mextDerivSection one_pos

/-- **The de Rham cohomology of complex-valued forms has the dimension of the harmonic forms.** On a
compact oriented Riemannian manifold of dimension `m`, strictly between degree `0` and the top
degree, the de Rham cohomology `ker d_ℂ ⧸ range d_ℂ` of the smooth complex forms in degree `k + 1`
has the dimension of the space of harmonic `(k + 1)`-forms `h`, with `d*_ℂ h = 0` and
`d_ℂ h = 0`. -/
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
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl')
    mextDerivSection_comp_mextDerivSection one_pos

end Measure

/-! ### The Hermitian metrics of the complexified form bundles -/

section Metric

variable (M) in
/-- The Gram metric of `j`-forms, as a smooth Riemannian metric on `Λʲ T*M`. Its complexification
is the Hermitian metric of `ℂ ⊗ Λʲ T*M` used in this file. -/
private abbrev gramMetric (j : ℕ) :
    ContMDiffRiemannianMetric I₀ ∞ (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ) :=
  alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (fun x : M ↦ TangentSpace I₀ x) ∞ j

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
  have hΔ := isSectionClassicalElliptic_comp_add_comp o hkl hkl'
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
  have hΔ := isSectionClassicalElliptic_comp_add_comp o hkl hkl'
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
  have hΔ := isSectionClassicalElliptic_comp_add_comp o hkl hkl'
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
  have hΔ := isSectionClassicalElliptic_comp_add_comp o hkl hkl'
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
  have hΔ := isSectionClassicalElliptic_comp_add_comp o hkl hkl'
  obtain ⟨hP, hP', hQ, hQ'⟩ :=
    mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham o hkl hkl'
  complexified_gram_metrics n M
  exact hΔ.finiteDimensional_ker_quotient_range hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification hP hP' hQ hQ'
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl')
    (complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection M k) one_pos

end Hodge

/-! ### Comparison with the harmonic forms and the de Rham cohomology -/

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
theorem finrank_complexifiedDeRhamCohomologySucc_eq_finrank_deRhamCohomology
    (hkl : k + 1 + (l + 1) = m) :
    finrank ℂ (complexifiedDeRhamCohomologySucc n M k) =
      finrank ℝ (deRhamCohomology I₀ M (k + 1)) := by
  rw [(complexifiedDeRhamCohomologySuccEquivHarmonic o hkl).finrank_eq,
    finrank_ker_complexifyLinearMap_codifferentialSection_inf_ker_eq_finrank_harmonicForms,
    (harmonicFormsEquivDeRhamCohomology o hkl).finrank_eq]

end HarmonicForms

end TauCeti
