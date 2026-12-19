/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Curl

/-!
# The complexified curl as a non-elliptic classical pseudodifferential operator

Let `M` be an oriented Riemannian three-manifold, modelled on `ℝⁿ` with `n = 3`. The curl
`curl α = ⋆dα` of real one-forms acts on the smooth sections of `T*M` (`TauCeti.curlSection`), and
its complexification `curl_ℂ (α + i β) = curl α + i curl β` (`ContMDiffSection.complexifyLinearMap`)
acts on the sections of the complexified bundle `ℂ ⊗ T*M`. This file places `curl_ℂ` in the
calculus of classical pseudodifferential operators between complex bundles
(`TauCeti.sectionClassicalPseudodifferentialOperators`), where elliptic regularity and Fredholm
theory are developed, and records that it is not elliptic there.

* `curl_ℂ` is a classical pseudodifferential operator of order `1`
  (`TauCeti.complexifyLinearMap_curlSection_mem_sectionClassicalPseudodifferentialOperators`),
  since the curl is a differential operator of order at most one.
* `curl_ℂ` is not elliptic at any point
  (`TauCeti.not_isSectionClassicalEllipticAt_complexifyLinearMap_curlSection`): its Fourier
  principal symbol at a nonzero covector `ξ` is `i` times the complexification of
  `σ_geom(curl)(ξ) = ⋆(ξ ∧ ·)`, which kills the one-form `ξ`
  (`TauCeti.not_isSectionEllipticAt_curlSection`).

By contrast, for the real operators on the sections of `T*M`, `curl ∘ curl + d ∘ d*` is the
Hodge Laplacian of one-forms
(`TauCeti.curlSection_comp_curlSection_add_mextDerivSection_comp_codifferentialSection`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (symbols of differential operators and ellipticity).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1 and Exercise 6.2.
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin 3))

/-- **The complexified curl is a classical pseudodifferential operator of order `1`** on the
smooth sections of the complexified bundle `ℂ ⊗ T*M`. -/
theorem complexifyLinearMap_curlSection_mem_sectionClassicalPseudodifferentialOperators :
    complexifyLinearMap (curlSection o) ∈ sectionClassicalPseudodifferentialOperators 1 := by
  simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (curlSection_mem_differentialOperators_one o)

/-- **The complexified curl is not elliptic** at any point, as a classical pseudodifferential
operator of order `1`: its principal symbol at a nonzero covector `ξ` kills the one-form `ξ`. -/
theorem not_isSectionClassicalEllipticAt_complexifyLinearMap_curlSection (x : M) :
    ¬IsSectionClassicalEllipticAt 1 (complexifyLinearMap (curlSection o)) x := by
  have h := isSectionClassicalEllipticAt_complexifyLinearMap_iff
    (curlSection_mem_differentialOperators_one o) x
  rw [Nat.cast_one] at h
  rw [h]
  exact not_isSectionEllipticAt_curlSection o BoundarylessManifold.isInteriorPoint

/-- **The complexified curl is not elliptic** on a nonempty oriented Riemannian three-manifold, as a
classical pseudodifferential operator of order `1`. -/
theorem not_isSectionClassicalElliptic_complexifyLinearMap_curlSection [Nonempty M] :
    ¬IsSectionClassicalElliptic 1 (complexifyLinearMap (curlSection o)) := fun h ↦
  not_isSectionClassicalEllipticAt_complexifyLinearMap_curlSection o (Classical.arbitrary M)
    ((isSectionClassicalElliptic_iff.1 h) _)

end TauCeti
