/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative

/-!
# The complexified de Rham complex as a complex of classical pseudodifferential operators

Let `M` be a manifold modelled on `ℝⁿ`. The real differential `k`-forms on `M` are the smooth
sections of the bundle `Λᵏ T*M` with fibres `T_x M [⋀^Fin k]→L[ℝ] ℝ`, and the exterior derivative
`d : Γ(Λᵏ T*M) → Γ(Λᵏ⁺¹ T*M)` is `TauCeti.mextDerivSection`. The complex-valued forms are the
sections of the complexified bundle `ℂ ⊗ Λᵏ T*M`, and the complexification
`d_ℂ (α + i β) = d α + i d β` of `d` (`ContMDiffSection.complexifyLinearMap`) acts on them. This
file places `d_ℂ` in the calculus of classical pseudodifferential operators between complex
bundles (`TauCeti.sectionClassicalPseudodifferentialOperators`), which is where the theory of
elliptic complexes, their Laplacians and their Hodge decomposition is developed
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge`).

* `d_ℂ` is a classical pseudodifferential operator of order `1`
  (`TauCeti.complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators`),
  since it is a complex differential operator of order at most one
  (`TauCeti.complexifyLinearMap_mextDerivSection_mem_differentialOperators_one`), and
  `d_ℂ ∘ d_ℂ = 0`
  (`TauCeti.complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection`,
  `TauCeti.complexifyLinearMap_mextDerivSection_complexifyLinearMap_mextDerivSection`).
* Its principal symbol at a covector `ξ ∈ T_x*M`, in the Fourier convention where `∂ⱼ` has symbol
  `i ξⱼ`, is `i ξ ∧ ·`: on `z ⊗ α` it is `i z ⊗ (ξ ∧ α)`
  (`TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection_tmul`).
* **The symbol sequence of the de Rham complex is exact** at every nonzero covector
  (`TauCeti.exact_sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection`): the
  symbols `σ₁(d_ℂ)(x, ξ)` of `Γ(ℂ ⊗ Λᵏ T*M) → Γ(ℂ ⊗ Λᵏ⁺¹ T*M) → Γ(ℂ ⊗ Λᵏ⁺² T*M)` form an exact
  sequence. So the complexified de Rham complex is an elliptic complex of classical
  pseudodifferential operators of order `1`. This is the exactness of the real symbol sequence
  `ξ ∧ ·` (`TauCeti.exact_sectionPrincipalSymbol_mextDerivSection`), transported by
  `TauCeti.exact_sectionClassicalPrincipalSymbol_iff_of_complexification_intertwining`.
* A single exterior derivative is not elliptic in general: `d_ℂ` on functions is elliptic at a
  point exactly when `n ≤ 1`
  (`TauCeti.isSectionClassicalEllipticAt_complexifyLinearMap_mextDerivSection_zero_iff`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and the de Rham complex).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  Chapter 6 (the symbol sequence of the de Rham complex).
-/

public noncomputable section

open Bundle ContMDiffSection Module
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {k : ℕ}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

omit [T2Space M] in
variable (M k) in
/-- **The complexified exterior derivative is a complex differential operator of order at most
`1`** between the complexified form bundles `ℂ ⊗ Λᵏ T*M` and `ℂ ⊗ Λᵏ⁺¹ T*M`, since the real
exterior derivative is one (`TauCeti.mextDerivSection_mem_differentialOperators_one`). -/
theorem complexifyLinearMap_mextDerivSection_mem_differentialOperators_one :
    complexifyLinearMap (mextDerivSection I₀ M k) ∈
      differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ _ _ 1 :=
  complexifyLinearMap_mem_differentialOperators
    (mextDerivSection_mem_differentialOperators_one I₀ M k)

variable (M k) in
/-- **The complexified exterior derivative is a classical pseudodifferential operator of order
`1`** between the complexified form bundles `ℂ ⊗ Λᵏ T*M` and `ℂ ⊗ Λᵏ⁺¹ T*M`. -/
theorem complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators :
    complexifyLinearMap (mextDerivSection I₀ M k) ∈
      sectionClassicalPseudodifferentialOperators 1 := by
  simpa using mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (complexifyLinearMap_mextDerivSection_mem_differentialOperators_one M k)

omit [T2Space M] in
variable (M k) in
/-- `d_ℂ ∘ d_ℂ = 0` for the complexified exterior derivative. -/
@[simp]
theorem complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection :
    complexifyLinearMap (mextDerivSection I₀ M (k + 1)) ∘ₗ
      complexifyLinearMap (mextDerivSection I₀ M k) = 0 := by
  rw [← complexifyLinearMap_comp, mextDerivSection_comp_mextDerivSection, map_zero]

omit [T2Space M] in
/-- `d_ℂ (d_ℂ s) = 0` for every smooth complex-valued form `s`. -/
@[simp]
theorem complexifyLinearMap_mextDerivSection_complexifyLinearMap_mextDerivSection
    (s : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin k]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin k]→L[ℝ] Trivial M ℝ x)⟯) :
    complexifyLinearMap (mextDerivSection I₀ M (k + 1))
      (complexifyLinearMap (mextDerivSection I₀ M k) s) = 0 :=
  LinearMap.congr_fun
    (complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection M k) s

/-- **The principal symbol of the complexified exterior derivative** at a covector `ξ ∈ T_x*M`, in
the Fourier convention, sends `z ⊗ α` to `i z ⊗ (ξ ∧ α)`, where `ξ ∧ α` is the geometric principal
symbol of the real exterior derivative (`TauCeti.sectionPrincipalSymbol_mextDerivSection_apply`).
-/
@[simp]
theorem sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection_tmul (x : M)
    (ξ : TangentSpace I₀ x →L[ℝ] ℝ) (z : ℂ)
    (α : TangentSpace I₀ x [⋀^Fin k]→L[ℝ] Trivial M ℝ x) :
    sectionClassicalPrincipalSymbol 1 (complexifyLinearMap (mextDerivSection I₀ M k)) x ξ
        (z ⊗ₜ[ℝ] α) =
      (Complex.I * z) ⊗ₜ[ℝ] sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint
        ⟨mextDerivSection I₀ M k, mextDerivSection_mem_differentialOperators_one I₀ M k⟩ ξ α := by
  rw [sectionClassicalPrincipalSymbol_eq_I_smul_baseChange_of_intertwining
    (complexifyLinearMap_mextDerivSection_mem_differentialOperators_one M k)
    (D := ⟨mextDerivSection I₀ M k, mextDerivSection_mem_differentialOperators_one I₀ M k⟩)
    (complexifyLinearMap_oneTmulLinearMap _) x ξ]
  simp [TensorProduct.smul_tmul']

/-- **The symbol sequence of the complexified de Rham complex is exact.** At a nonzero covector
`ξ ∈ T_x*M`, the principal symbols `σ₁(d_ℂ)(x, ξ) = i ξ ∧ ·` of the complexified exterior
derivatives `Γ(ℂ ⊗ Λᵏ T*M) → Γ(ℂ ⊗ Λᵏ⁺¹ T*M) → Γ(ℂ ⊗ Λᵏ⁺² T*M)` form an exact sequence. So the
complexified de Rham complex is an elliptic complex of classical pseudodifferential operators of
order `1`. -/
theorem exact_sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection (x : M)
    {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Exact
      (sectionClassicalPrincipalSymbol 1 (complexifyLinearMap (mextDerivSection I₀ M k)) x ξ)
      (sectionClassicalPrincipalSymbol 1 (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) x
        ξ) :=
  (exact_sectionClassicalPrincipalSymbol_iff_of_complexification_intertwining
    (complexifyLinearMap_mextDerivSection_mem_differentialOperators_one M k)
    (complexifyLinearMap_mextDerivSection_mem_differentialOperators_one M (k + 1))
    (D := ⟨mextDerivSection I₀ M k, mextDerivSection_mem_differentialOperators_one I₀ M k⟩)
    (D' := ⟨mextDerivSection I₀ M (k + 1),
      mextDerivSection_mem_differentialOperators_one I₀ M (k + 1)⟩)
    (complexifyLinearMap_oneTmulLinearMap _) (complexifyLinearMap_oneTmulLinearMap _) x ξ).2
    (exact_sectionPrincipalSymbol_mextDerivSection BoundarylessManifold.isInteriorPoint hξ)

/-- **`d_ℂ` on functions is elliptic exactly in dimension at most one.** The complexified exterior
derivative `Γ(ℂ ⊗ Λ⁰ T*M) → Γ(ℂ ⊗ Λ¹ T*M)` is elliptic of order `1` at a point exactly when
`n ≤ 1`: in higher dimension the image `ℂ ⊗ ℝξ` of its symbol at `ξ ≠ 0` misses the other
covectors, while on a curve its symbol at `ξ` is multiplication by `i ξ`. -/
theorem isSectionClassicalEllipticAt_complexifyLinearMap_mextDerivSection_zero_iff (x : M) :
    IsSectionClassicalEllipticAt 1 (complexifyLinearMap (mextDerivSection I₀ M 0)) x ↔ n ≤ 1 := by
  rw [isSectionClassicalEllipticAt_iff_of_complexification_intertwining
      (complexifyLinearMap_mextDerivSection_mem_differentialOperators_one M 0)
      (D := ⟨mextDerivSection I₀ M 0, mextDerivSection_mem_differentialOperators_one I₀ M 0⟩)
      (complexifyLinearMap_oneTmulLinearMap _) x,
    isSectionEllipticAt_mextDerivSection_zero_iff BoundarylessManifold.isInteriorPoint,
    finrank_euclideanSpace_fin]

end TauCeti
