/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.DeRham.Hodge.Defs
public import TauCeti.Geometry.Manifold.DeRham.Harmonic.Green
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Green
import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification

/-!
# The complexified Green operator and primitive selector are pseudodifferential

Let `M` be a compact oriented Riemannian manifold without boundary, modelled on `ℝⁿ`, with a
smooth metric, of dimension `m`. In an intermediate degree `0 < k + 1 < m`, the Green operator `G`
of smooth `(k + 1)`-forms, read on sections (`TauCeti.greenOperatorSection`), commutes with the
Hodge Laplacian and satisfies `Δ G Δ = Δ` and `G Δ G = G`; complexification preserves composition,
so the complexification `G_ℂ` satisfies the same identities with `Δ_ℂ`. These identities
characterize the group inverse, so `G_ℂ = Δ_ℂ^#`
(`TauCeti.groupInverse_complexifyLinearMap_hodgeLaplacianSection`). The group inverse of the
elliptic Laplacian of an elliptic complex of order `1` is a classical pseudodifferential operator
of order `-2`, hence so is `G_ℂ`
(`complexifyLinearMap_greenOperatorSection_mem_sectionClassicalPseudodifferentialOperators`
in the namespace `TauCeti`), and composing with the codifferential, of order `1`, the
complexified primitive selector `S_ℂ = d*_ℂ G_ℂ` (`TauCeti.primitiveSelectorSection`) has order `-1`
(`complexifyLinearMap_primitiveSelectorSection_mem_sectionClassicalPseudodifferentialOperators`, in
the namespace `TauCeti`).

## References

* R. O. Wells, *Differential Analysis on Complex Manifolds*, 3rd ed., Springer GTM 65 (2008),
  Chapter IV, §5 (Hodge theory of elliptic complexes).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  Chapter 6 (the Hodge theorem and the Green operator).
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

/-! ### The Green operator and the primitive selector -/

section Green

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  (hkl : k + 1 + 1 + l = m) (hkl' : k + 1 + (l + 1) = m)

/-- `Δ_ℂ G_ℂ Δ_ℂ = Δ_ℂ` for the complexified Green operator. -/
private theorem complexifyLinearMap_hodgeLaplacianSection_comp_greenOperatorSection_comp :
    complexifyLinearMap (hodgeLaplacianSection o hkl') ∘ₗ
        complexifyLinearMap (greenOperatorSection o hkl hkl') ∘ₗ
          complexifyLinearMap (hodgeLaplacianSection o hkl') =
      complexifyLinearMap (hodgeLaplacianSection o hkl') := by
  rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp,
    hodgeLaplacianSection_comp_greenOperatorSection_comp_hodgeLaplacianSection]

/-- The range and the kernel of the complexified Hodge Laplacian on `ℂ ⊗ Λᵏ⁺¹ T*M` are
complementary, in an intermediate degree `0 < k + 1 < m`. -/
theorem isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection :
    IsCompl (LinearMap.range (complexifyLinearMap (hodgeLaplacianSection o hkl')))
      (LinearMap.ker (complexifyLinearMap (hodgeLaplacianSection o hkl'))) := by
  have hkl : k + 1 + 1 + l = m := by omega
  exact LinearMap.isCompl_range_ker_of_commute
    (commute_hodgeLaplacianSection_greenOperatorSection o hkl hkl').complexifyLinearMap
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
    (commute_hodgeLaplacianSection_greenOperatorSection o hkl hkl').complexifyLinearMap
    (complexifyLinearMap_hodgeLaplacianSection_comp_greenOperatorSection_comp o hkl hkl') ?_
  rw [← complexifyLinearMap_comp, ← complexifyLinearMap_comp,
    greenOperatorSection_comp_hodgeLaplacianSection_comp_greenOperatorSection]

/-- **The complexified Green operator is pseudodifferential of order `-2`.** On a compact oriented
Riemannian manifold of positive dimension `m`, in a degree `k + 1` with `0 < k + 1 < m`, the
complexification of the Green operator of smooth `(k + 1)`-forms is a classical
pseudodifferential operator of order `-2` on the sections of `ℂ ⊗ Λᵏ⁺¹ T*M`. -/
theorem complexifyLinearMap_greenOperatorSection_mem_sectionClassicalPseudodifferentialOperators
    [NeZero n] :
    complexifyLinearMap (greenOperatorSection o hkl hkl') ∈
      sectionClassicalPseudodifferentialOperators (-2) := by
  rw [← groupInverse_complexifyLinearMap_hodgeLaplacianSection o hkl hkl'
    (isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection o hkl')]
  generalize isCompl_range_ker_complexifyLinearMap_hodgeLaplacianSection o hkl' = h
  have hΔ := isSectionClassicalElliptic_complexifiedDeRhamLaplacian o hkl' hkl
  have hP := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M k
  have hP' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl'
  have hQ := complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators
    (n := n) M (k + 1)
  have hQ' :=
    complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators o hkl
  -- The elliptic theory states the result for `Δ_ℂ` written as `d_ℂ d*_ℂ + d*_ℂ d_ℂ`; the
  -- complementarity `h` mentions `Δ_ℂ`, so it is rewritten along with the goal.
  revert h
  rw [(complexifyLinearMap_hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl'
    hkl).trans (add_comm _ _)]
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
`ℂ ⊗ Λᵏ⁺¹ T*M` to those of `ℂ ⊗ Λᵏ T*M`. -/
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
