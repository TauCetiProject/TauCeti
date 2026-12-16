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
# Setup for the Hodge theory of the complexified de Rham complex

This file collects what the files
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Basic`,
`...Hodge.Cohomology`, `...Hodge.Ends` and `...Hodge.Green` share when they apply the smooth Hodge
theory of elliptic complexes
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic`) to the
complexified de Rham complex of a compact oriented Riemannian manifold `M` modelled on `ℝⁿ`, of
dimension `m`. The applications are split over several files, which compile in parallel, because
each of them triggers expensive definitional unfolding.

In the namespace `TauCeti.DeRhamHodge`, it provides:

* a scoped instance reading the smooth metric of `TM` as a continuous one;
* `TauCeti.DeRhamHodge.gramMetric`, the Gram metric of `j`-forms, whose complexification is the
  Hermitian metric of `ℂ ⊗ Λʲ T*M`;
* the facts about the complexified Hodge Laplacian, `d_ℂ` and `d*_ℂ` that every application needs,
  in intermediate degrees and, with the zero operator in place of the missing neighbour, in degree
  `0` and in the top degree.

Each of these files, this one included, declares the local tactic `complexified_gram_metrics n M`,
which installs the measurable structure of `M` and the Hermitian metrics of the bundles
`ℂ ⊗ Λʲ T*M` in the local context before an application of the elliptic theory; library code
may not export macros, so the tactic is repeated in each file.

It also proves that exact complex forms meet coclosed ones trivially, in the namespace `TauCeti`:
`disjoint_range_complexifyLinearMap_mextDerivSection_ker_complexifyLinearMap_codifferentialSection`.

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

namespace DeRhamHodge

/-- The Riemannian volume, the codifferential and its formal adjointness need only a continuous
metric. -/
scoped instance instIsContinuousRiemannianBundleTangentSpace :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)
    (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace I₀ x)

/-! ### The Hermitian metrics of the complexified form bundles -/

section Metric

variable (M) in
/-- The Gram metric of `j`-forms, as a smooth Riemannian metric on `Λʲ T*M`. Its complexification
is the Hermitian metric of `ℂ ⊗ Λʲ T*M` used in the Hodge theory files. -/
abbrev gramMetric (j : ℕ) :
    ContMDiffRiemannianMetric I₀ ∞ (CoordinateSpace n [⋀^Fin j]→L[ℝ] ℝ)
      (fun x : M ↦ TangentSpace I₀ x [⋀^Fin j]→L[ℝ] ℝ) :=
  alternatingFormRiemannianMetric (CoordinateSpace n) I₀ (fun x : M ↦ TangentSpace I₀ x) ∞ j

omit [T2Space M] [CompactSpace M] in
/-- Strictly between degree `0` and the top degree, the complexified Hodge Laplacian is
`d_ℂ d*_ℂ + d*_ℂ d_ℂ`. -/
theorem comp_add_comp_eq_complexifyLinearMap_hodgeLaplacianSection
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
theorem isSectionClassicalElliptic_complexifiedDeRhamLaplacian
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
theorem mem_sectionClassicalPseudodifferentialOperators_complexifiedDeRham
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

omit [T2Space M] [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)]
  [IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x)] in
/-- **A complex subspace of complex sections read through real and imaginary parts.** If a smooth
section of `ℂ ⊗ Λʲ T*M` lies in `K` exactly when its real and imaginary parts, read as smooth
`j`-forms, lie in `H`, then the complex dimension of `K` is the real dimension of `H`. -/
theorem finrank_eq_finrank_of_forall_mem_iff_ofContMDiffSection {j : ℕ}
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

/-! ### The ends of the complex, with the zero operator as missing neighbour -/

omit [T2Space M] [CompactSpace M] in
/-- The zero operator on the smooth sections of `ℂ ⊗ Λʲ T*M`, read with the complexified Gram
metric, is formally self-adjoint for every measure. -/
theorem integral_inner_zero_complexifiedGramMetric {_ : MeasurableSpace M} (μ : Measure M)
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
theorem isSectionClassicalElliptic_zero_add_comp (hkl : 0 + (l + 1) = m)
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
theorem isSectionClassicalElliptic_comp_add_zero (hkl : k + 1 + 0 = m) :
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

end DeRhamHodge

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

end TauCeti
