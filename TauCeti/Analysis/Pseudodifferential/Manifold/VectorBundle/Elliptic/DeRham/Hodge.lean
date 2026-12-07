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
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Basic`). This file
proves the Hodge theorem for these forms in every degree. Strictly between degree `0` and the top
degree `m`, it applies the smooth Hodge theory of complexified elliptic complexes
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

At the two ends of the complex only one of `d_ℂ` and `d*_ℂ` acts nontrivially: the Hodge Laplacian
is `Δ_ℂ = d*_ℂ d_ℂ` on functions and `Δ_ℂ = d_ℂ d*_ℂ` on `m`-forms, and the same theory applies
with the zero operator in place of the missing neighbour. In positive dimension, the harmonic
functions are those with `d_ℂ h = 0`, which also make up the de Rham cohomology in degree `0`:

* every complex function `f` is `Δ_ℂ w + h` with `d_ℂ h = 0`
  (`TauCeti.exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_mextDerivSection`);
* the complex functions with `d_ℂ h = 0` form a finite-dimensional space
  (`TauCeti.finiteDimensional_ker_complexifyLinearMap_mextDerivSection_zero`).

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
  (`TauCeti.finrank_quotient_range_complexifyLinearMap_mextDerivSection`).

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

/-! ### Degree `0` and the top degree

At the two ends of the de Rham complex only one of `d_ℂ` and `d*_ℂ` acts nontrivially, and the
Hodge Laplacian is `Δ_ℂ = d*_ℂ d_ℂ` on functions and `Δ_ℂ = d_ℂ d*_ℂ` on top forms. The smooth
Hodge theory of complexified elliptic complexes applies with the zero operator in place of the
missing neighbour. -/

section Ends

omit [T2Space M] [CompactSpace M] in
/-- The zero operator between two copies of a form bundle, read with the Gram metric of forms, is
formally self-adjoint for the Riemannian volume. -/
private theorem isFormalAdjoint_zero_alternatingFormRiemannianMetric (j : ℕ) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        (alternatingFormRiemannianMetric (CoordinateSpace n) I₀
          (TangentSpace I₀ : M → Type _) ∞ j).toContinuousRiemannianMetric).toLinearMap ∘ₗ
      (0 : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ,
          fun x : M ↦ TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
        Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ,
          fun x : M ↦ TangentSpace I₀ x [⋀^Fin j]→L[ℝ] Trivial M ℝ x⟯) ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        (alternatingFormRiemannianMetric (CoordinateSpace n) I₀
          (TangentSpace I₀ : M → Type _) ∞ j).toContinuousRiemannianMetric).symm.toLinearMap
      ).IsFormalAdjoint
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        (alternatingFormRiemannianMetric (CoordinateSpace n) I₀
          (TangentSpace I₀ : M → Type _) ∞ j).toContinuousRiemannianMetric).toLinearMap ∘ₗ
      0 ∘ₗ
      (WithFiberMetric.contMDiffSectionEquiv (IB := I₀) (n := ∞)
        (alternatingFormRiemannianMetric (CoordinateSpace n) I₀
          (TangentSpace I₀ : M → Type _) ∞ j).toContinuousRiemannianMetric).symm.toLinearMap)
      (riemannianVolume I₀ M) := by
  simp only [LinearMap.zero_comp, LinearMap.comp_zero]
  exact LinearMap.IsFormalAdjoint.zero

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- On functions, the Laplacian `0 + d*_ℂ d_ℂ` of the complexified de Rham complex, extended by
the zero operator on the left, is elliptic of order `2`. -/
private theorem isSectionClassicalElliptic_zero_add_comp (hkl : 0 + (l + 1) = m)
    (hkl' : 0 + 1 + l = m) :
    IsSectionClassicalElliptic (2 * 1)
      (complexifyLinearMap (0 : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ,
          fun x : M ↦ TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
          Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ,
            fun x : M ↦ TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x⟯) ∘ₗ
          complexifyLinearMap 0 +
        complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
          complexifyLinearMap (mextDerivSection I₀ M 0)) := by
  rw [map_zero, LinearMap.zero_comp, zero_add,
    ← complexifyLinearMap_hodgeLaplacianSection_zero_add_one_eq_comp o hkl hkl', mul_one]
  exact isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o hkl

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] in
/-- In the top degree, the Laplacian `d_ℂ d*_ℂ + 0` of the complexified de Rham complex, extended
by the zero operator on the right, is elliptic of order `2`. -/
private theorem isSectionClassicalElliptic_comp_add_zero (hkl : k + 1 + 0 = m) :
    IsSectionClassicalElliptic (2 * 1)
      (complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
          complexifyLinearMap (codifferentialSection o hkl) +
        complexifyLinearMap (0 : Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
            fun x : M ↦ TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯ →ₗ[ℝ]
            Cₛ^∞⟮I₀; CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ,
              fun x : M ↦ TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x⟯) ∘ₗ
          complexifyLinearMap 0) := by
  rw [map_zero, LinearMap.zero_comp, add_zero,
    ← complexifyLinearMap_hodgeLaplacianSection_add_one_zero_eq_comp o hkl, mul_one]
  exact isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection o hkl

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
  obtain ⟨w, hw⟩ := (isSectionClassicalElliptic_zero_add_comp o hkl hkl'
    ).exists_sub_mem_ker_inf_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (by rw [map_zero]; exact zero_mem _) (by rw [map_zero]; exact zero_mem _)
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M _)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isFormalAdjoint_zero_alternatingFormRiemannianMetric 0)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl')
    one_pos f
  rw [map_zero, LinearMap.zero_comp, zero_add (_ : _ →ₗ[ℂ] _)] at hw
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
  have h := (isSectionClassicalElliptic_zero_add_comp o hkl hkl'
    ).finiteDimensional_ker_inf_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (by rw [map_zero]; exact zero_mem _) (by rw [map_zero]; exact zero_mem _)
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M _)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (isFormalAdjoint_zero_alternatingFormRiemannianMetric 0)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl')
    one_pos
  rwa [map_zero, LinearMap.ker_zero, top_inf_eq] at h

/-- **The Hodge decomposition of complex-valued top forms.** On a compact oriented Riemannian
manifold of dimension `m = k + 1`, every smooth complex `m`-form `f` is `Δ_ℂ w + h` for a smooth
complex `m`-form `w` and an `m`-form `h` with `d*_ℂ h = 0`. -/
theorem exists_sub_complexifyLinearMap_hodgeLaplacianSection_mem_ker_codifferentialSection
    (hkl : k + 1 + 0 = m)
    (f : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    ∃ w, f - complexifyLinearMap (hodgeLaplacianSection o hkl) w ∈
      LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) := by
  obtain ⟨w, hw⟩ := (isSectionClassicalElliptic_comp_add_zero o hkl
    ).exists_sub_mem_ker_inf_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (by rw [map_zero]; exact zero_mem _) (by rw [map_zero]; exact zero_mem _)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_zero_alternatingFormRiemannianMetric (k + 1))
    one_pos f
  rw [map_zero, LinearMap.zero_comp, add_zero] at hw
  refine ⟨w, ?_⟩
  rw [complexifyLinearMap_hodgeLaplacianSection_add_one_zero_eq_comp o hkl]
  exact (Submodule.mem_inf.1 hw).1

/-- **Harmonic complex-valued top forms form a finite-dimensional space.** On a compact oriented
Riemannian manifold of dimension `m = k + 1`, the smooth complex `m`-forms `h` with `d*_ℂ h = 0`
form a finite-dimensional complex vector space. -/
theorem finiteDimensional_ker_complexifyLinearMap_codifferentialSection (hkl : k + 1 + 0 = m) :
    FiniteDimensional ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl))) := by
  have h := (isSectionClassicalElliptic_comp_add_zero o hkl
    ).finiteDimensional_ker_inf_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (by rw [map_zero]; exact zero_mem _) (by rw [map_zero]; exact zero_mem _)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_zero_alternatingFormRiemannianMetric (k + 1))
    one_pos
  rwa [map_zero, LinearMap.ker_zero, inf_top_eq] at h

/-- **Complex-valued top forms are exact up to harmonic forms.** On a compact oriented Riemannian
manifold of dimension `m = k + 1`, every smooth complex `m`-form is `d_ℂ u + h` for a smooth
complex `k`-form `u` and an `m`-form `h` with `d*_ℂ h = 0`. -/
theorem range_complexifyLinearMap_mextDerivSection_sup_ker_codifferentialSection_eq_top
    (hkl : k + 1 + 0 = m) :
    LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k)) ⊔
        LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl)) = ⊤ := by
  have h := (isSectionClassicalElliptic_comp_add_zero o hkl
    ).ker_eq_range_sup_ker_inf_ker_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (by rw [map_zero]; exact zero_mem _) (by rw [map_zero]; exact zero_mem _)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_zero_alternatingFormRiemannianMetric (k + 1))
    (LinearMap.zero_comp _) one_pos
  rw [map_zero, LinearMap.ker_zero, inf_top_eq] at h
  exact h.symm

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
        LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))) := by
  have := finiteDimensional_ker_complexifyLinearMap_codifferentialSection o hkl
  -- The harmonic top forms map onto the cohomology, since they span it modulo exact forms.
  refine Module.Finite.of_surjective ((LinearMap.range _).mkQ ∘ₗ
    (LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl))).subtype) ?_
  rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype,
    Submodule.map_mkQ_eq_top]
  exact range_complexifyLinearMap_mextDerivSection_sup_ker_codifferentialSection_eq_top o hkl

/-- **The top-degree de Rham cohomology of complex-valued forms has the dimension of the harmonic
forms.** On a compact oriented Riemannian manifold of dimension `m = k + 1`, the de Rham
cohomology `Γ(ℂ ⊗ Λᵐ T*M) ⧸ range d_ℂ` of the smooth complex forms in the top degree has the
dimension of the space of harmonic `m`-forms `h`, with `d*_ℂ h = 0`. -/
theorem finrank_quotient_range_complexifyLinearMap_mextDerivSection (hkl : k + 1 + 0 = m) :
    Module.finrank ℂ
      (Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ ⧸
        LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))) =
      Module.finrank ℂ ↥(LinearMap.ker (complexifyLinearMap (codifferentialSection o hkl))) := by
  have h := (isSectionClassicalElliptic_comp_add_zero o hkl
    ).finrank_ker_quotient_range_of_isFormalAdjoint hasSmoothPositiveDensity_riemannianVolume
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o _)
    (by rw [map_zero]; exact zero_mem _) (by rw [map_zero]; exact zero_mem _)
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)
    (isFormalAdjoint_zero_alternatingFormRiemannianMetric (k + 1))
    (LinearMap.zero_comp _) one_pos
  rw [map_zero] at h
  -- Since every top form is killed by the zero operator, the cohomology `ker 0 ⧸ range d_ℂ` of
  -- the general theory is the quotient of all top forms by `range d_ℂ`.
  refine (Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop _ LinearMap.ker_zero) ?_
    ).finrank_eq.symm.trans (h.trans ?_)
  · ext
    simp
  · rw [LinearMap.ker_zero, inf_top_eq]

end Ends

end TauCeti
