/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Defs
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Function
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Green
import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative.Complexification
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification

/-!
# The Hodge theory of the complexified de Rham complex in degree `0` and in the top degree

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a
smooth metric, of dimension `m`. At the two ends of the complexified de Rham complex only one of
`d_ℂ` and `d*_ℂ` acts nontrivially: the Hodge Laplacian is `Δ_ℂ = d*_ℂ d_ℂ` on functions and
`Δ_ℂ = d_ℂ d*_ℂ` on `m`-forms, and the smooth Hodge theory of elliptic complexes applies with the
zero operator in place of the missing neighbour. In positive dimension, the harmonic functions are
those with `d_ℂ h = 0`, which also make up the de Rham cohomology in degree `0`:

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

At both ends the Green operator of the real Hodge theory, read on sections
(`TauCeti.greenOperatorZeroSection`, `TauCeti.greenOperatorTopSection`), is the group inverse of
`Δ`, so its complexification `G_ℂ` is the group inverse `Δ_ℂ^#`
(`TauCeti.groupInverse_complexifyLinearMap_hodgeLaplacianSection_zero`,
`TauCeti.groupInverse_complexifyLinearMap_hodgeLaplacianSection_top`). The group inverse of the
elliptic Laplacian of an elliptic complex of order `1` is a classical pseudodifferential operator of
order `-2`, hence so is `G_ℂ` in degree `0` and in the top degree
(`complexifyLinearMap_greenOperatorZeroSection_mem_sectionClassicalPseudodifferentialOperators`,
`complexifyLinearMap_greenOperatorTopSection_mem_sectionClassicalPseudodifferentialOperators`, in
the namespace `TauCeti`), and the complexified primitive selector `S_ℂ = d*_ℂ G_ℂ` of top forms
(`TauCeti.primitiveSelectorTopSection`) has order `-1`
(`complexifyLinearMap_primitiveSelectorTopSection_mem_sectionClassicalPseudodifferentialOperators`,
in the namespace `TauCeti`). Together with the intermediate degrees, treated in
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Green`, the
complexified Green operator is classical of order `-2` in every degree when `m` and `n` are
positive.

## References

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
        Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
        Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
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
        Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
        Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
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

/-! #### The Green operators at the ends -/

/-- The range and the kernel of the complexified Hodge Laplacian on `ℂ ⊗ Λ⁰ T*M` are
complementary. -/
theorem isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection_zero
    (hkl : 0 + (l + 1) = m) :
    IsCompl (LinearMap.range (complexifyLinearMap (hodgeLaplacianSection o hkl)))
      (LinearMap.ker (complexifyLinearMap (hodgeLaplacianSection o hkl))) :=
  LinearMap.isCompl_range_ker_of_commute
    (commute_hodgeLaplacianSection_greenOperatorZeroSection o hkl).complexifyLinearMap
    (by rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp,
      hodgeLaplacianSection_comp_greenOperatorZeroSection_comp_hodgeLaplacianSection])

/-- **The complexified Green operator of functions is the group inverse of the complexified Hodge
Laplacian.** On a compact oriented Riemannian manifold of positive dimension `m`, the
complexification `G_ℂ` of the Green operator of smooth functions
(`TauCeti.greenOperatorZeroSection`) is the group inverse `Δ_ℂ^#` of the complexified Hodge
Laplacian on `ℂ ⊗ Λ⁰ T*M`. -/
theorem groupInverse_complexifyLinearMap_hodgeLaplacianSection_zero (hkl : 0 + (l + 1) = m)
    (h : IsCompl (LinearMap.range (complexifyLinearMap (hodgeLaplacianSection o hkl)))
      (LinearMap.ker (complexifyLinearMap (hodgeLaplacianSection o hkl)))) :
    (complexifyLinearMap (hodgeLaplacianSection o hkl)).groupInverse h =
      complexifyLinearMap (greenOperatorZeroSection o hkl) := by
  refine LinearMap.groupInverse_eq_of_commute h
    (commute_hodgeLaplacianSection_greenOperatorZeroSection o hkl).complexifyLinearMap ?_ ?_ <;>
  rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp]
  · rw [hodgeLaplacianSection_comp_greenOperatorZeroSection_comp_hodgeLaplacianSection]
  · rw [greenOperatorZeroSection_comp_hodgeLaplacianSection_comp_greenOperatorZeroSection]

/-- **The complexified Green operator of functions is pseudodifferential of order `-2`.** On a
compact oriented Riemannian manifold of positive dimension `m`, the complexification of the Green
operator of smooth functions is a classical pseudodifferential operator of order `-2` on the
sections of `ℂ ⊗ Λ⁰ T*M`. -/
theorem complexifyLinearMap_greenOperatorZeroSection_mem_sectionClassicalPseudodifferentialOperators
    [NeZero n] (hkl : 0 + (l + 1) = m) :
    complexifyLinearMap (greenOperatorZeroSection o hkl) ∈
      sectionClassicalPseudodifferentialOperators (-2) := by
  have hkl' : 0 + 1 + l = m := by omega
  rw [← groupInverse_complexifyLinearMap_hodgeLaplacianSection_zero o hkl
    (isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection_zero o hkl)]
  generalize isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection_zero o hkl = h
  have hΔ := isSectionClassicalElliptic_zero_add_comp o hkl hkl'
  have h0 : (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) ∈
      sectionClassicalPseudodifferentialOperators 1 := zero_mem _
  -- The elliptic theory states the result for `Δ_ℂ` written as `0 ∘ 0 + d*_ℂ d_ℂ`; the
  -- complementarity `h` mentions `Δ_ℂ`, so it is rewritten along with the goal.
  have hΔ_eq : complexifyLinearMap (hodgeLaplacianSection o hkl) =
      (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
          fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
          Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin 0]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin 0]→L[ℝ] Trivial M ℝ x)⟯) ∘ₗ 0 +
        complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
          complexifyLinearMap (mextDerivSection I₀ M 0) := by
    rw [LinearMap.zero_comp, zero_add,
      complexifyLinearMap_hodgeLaplacianSection_zero_add_one_eq_comp o hkl hkl']
  revert h
  rw [hΔ_eq]
  intro h
  complexified_gram_metrics n M
  have hG := hΔ.groupInverse_comp_add_comp_mem_sectionClassicalPseudodifferentialOperators
    hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M 0).isContMDiffRiemannianBundle_rclikeToReal_complexification h0 h0
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M 0)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl') (integral_inner_zero_complexifiedGramMetric _ 0)
    (integral_inner_complexifyLinearMap_mextDerivSection o hkl') h
  rwa [mul_one] at hG

/-- The range and the kernel of the complexified Hodge Laplacian on `ℂ ⊗ Λᵐ T*M` are
complementary. -/
theorem isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection_top (hkl : k + 1 + 0 = m) :
    IsCompl (LinearMap.range (complexifyLinearMap (hodgeLaplacianSection o hkl)))
      (LinearMap.ker (complexifyLinearMap (hodgeLaplacianSection o hkl))) :=
  LinearMap.isCompl_range_ker_of_commute
    (commute_hodgeLaplacianSection_greenOperatorTopSection o hkl).complexifyLinearMap
    (by rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp,
      hodgeLaplacianSection_comp_greenOperatorTopSection_comp_hodgeLaplacianSection])

/-- **The complexified Green operator of top forms is the group inverse of the complexified Hodge
Laplacian.** On a compact oriented Riemannian manifold of dimension `m = k + 1`, the
complexification `G_ℂ` of the Green operator of smooth top forms
(`TauCeti.greenOperatorTopSection`) is the group inverse `Δ_ℂ^#` of the complexified Hodge
Laplacian on `ℂ ⊗ Λᵐ T*M`. -/
theorem groupInverse_complexifyLinearMap_hodgeLaplacianSection_top (hkl : k + 1 + 0 = m)
    (h : IsCompl (LinearMap.range (complexifyLinearMap (hodgeLaplacianSection o hkl)))
      (LinearMap.ker (complexifyLinearMap (hodgeLaplacianSection o hkl)))) :
    (complexifyLinearMap (hodgeLaplacianSection o hkl)).groupInverse h =
      complexifyLinearMap (greenOperatorTopSection o hkl) := by
  refine LinearMap.groupInverse_eq_of_commute h
    (commute_hodgeLaplacianSection_greenOperatorTopSection o hkl).complexifyLinearMap ?_ ?_ <;>
  rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp]
  · rw [hodgeLaplacianSection_comp_greenOperatorTopSection_comp_hodgeLaplacianSection]
  · rw [greenOperatorTopSection_comp_hodgeLaplacianSection_comp_greenOperatorTopSection]

/-- **The complexified Green operator of top forms is pseudodifferential of order `-2`.** On a
compact oriented Riemannian manifold of dimension `m = k + 1`, the complexification of the Green
operator of smooth top forms is a classical pseudodifferential operator of order `-2` on the
sections of `ℂ ⊗ Λᵐ T*M`. -/
theorem complexifyLinearMap_greenOperatorTopSection_mem_sectionClassicalPseudodifferentialOperators
    [NeZero n] (hkl : k + 1 + 0 = m) :
    complexifyLinearMap (greenOperatorTopSection o hkl) ∈
      sectionClassicalPseudodifferentialOperators (-2) := by
  rw [← groupInverse_complexifyLinearMap_hodgeLaplacianSection_top o hkl
    (isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection_top o hkl)]
  generalize isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection_top o hkl = h
  have hΔ := isSectionClassicalElliptic_comp_add_zero o hkl
  have h0 : (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
      Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
        fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∈
      sectionClassicalPseudodifferentialOperators 1 := zero_mem _
  -- The elliptic theory states the result for `Δ_ℂ` written as `d_ℂ d*_ℂ + 0 ∘ 0`; the
  -- complementarity `h` mentions `Δ_ℂ`, so it is rewritten along with the goal.
  have hΔ_eq : complexifyLinearMap (hodgeLaplacianSection o hkl) =
      complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
          complexifyLinearMap (codifferentialSection o hkl) +
        (0 : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
            fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯ →ₗ[ℂ]
            Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1)]→L[ℝ] ℝ),
              fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x)⟯) ∘ₗ
          0 := by
    rw [LinearMap.zero_comp, add_zero,
      complexifyLinearMap_hodgeLaplacianSection_add_one_zero_eq_comp o hkl]
  revert h
  rw [hΔ_eq]
  intro h
  complexified_gram_metrics n M
  have hG := hΔ.groupInverse_comp_add_comp_mem_sectionClassicalPseudodifferentialOperators
    hasSmoothPositiveDensity_riemannianVolume
    (gramMetric M (k + 1)).isContMDiffRiemannianBundle_rclikeToReal_complexification
    (complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators M k)
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl) h0 h0 (integral_inner_complexifyLinearMap_mextDerivSection o hkl)
    (integral_inner_zero_complexifiedGramMetric _ (k + 1)) h
  rwa [mul_one] at hG

/-- **The complexified primitive selector of top forms is pseudodifferential of order `-1`.** On
a compact oriented Riemannian manifold of dimension `m = k + 1`, the complexification of the
primitive selector `S = d* ∘ G` from smooth `m`-forms to `k`-forms is a classical
pseudodifferential operator of order `-1`, from the sections of `ℂ ⊗ Λᵐ T*M` to those of
`ℂ ⊗ Λᵏ T*M`. -/
theorem
  complexifyLinearMap_primitiveSelectorTopSection_mem_sectionClassicalPseudodifferentialOperators
    [NeZero n] (hkl : k + 1 + 0 = m) :
    complexifyLinearMap (primitiveSelectorTopSection o hkl) ∈
      sectionClassicalPseudodifferentialOperators (-1) := by
  have hS := comp_mem_sectionClassicalPseudodifferentialOperators
    (complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl)
    (complexifyLinearMap_greenOperatorTopSection_mem_sectionClassicalPseudodifferentialOperators o
      hkl)
  rw [← complexifyLinearMap_comp, ← primitiveSelectorTopSection_def] at hS
  norm_num at hS
  exact hS

end Ends

end TauCeti
