/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential
public import TauCeti.Geometry.Manifold.DifferentialOperator.Codifferential.FormalAdjoint
public import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Complexification
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complexification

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
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.SmoothHodge.Basic`).

* `d_ℂ` is a classical pseudodifferential operator of order `1`
  (`TauCeti.complexifyLinearMap_mextDerivSection_mem_sectionClassicalPseudodifferentialOperators`),
  since it is a complex differential operator of order at most one
  (`TauCeti.complexifyLinearMap_mextDerivSection_mem_differentialOperators_one`), and
  `d_ℂ ∘ d_ℂ = 0`
  (`TauCeti.complexifyLinearMap_mextDerivSection_comp_complexifyLinearMap_mextDerivSection`,
  `TauCeti.complexifyLinearMap_mextDerivSection_complexifyLinearMap_mextDerivSection`). It
  vanishes from the dimension on (`TauCeti.complexifyLinearMap_mextDerivSection_eq_zero_of_le`).
  Its cohomology in degree `k + 1` is `TauCeti.complexifiedDeRhamCohomologySucc`.
* Its principal symbol at a covector `ξ ∈ T_x*M`, in the Fourier convention where `∂ⱼ` has symbol
  `i ξⱼ`, is `i ξ ∧ ·`: on `z ⊗ α` it is `i z ⊗ (ξ ∧ α)`
  (`TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection_tmul`).
* **The symbol sequence of the de Rham complex is exact** at every nonzero covector
  (`TauCeti.exact_sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection`): the
  symbols `σ₁(d_ℂ)(x, ξ)` of `Γ(ℂ ⊗ Λᵏ T*M) → Γ(ℂ ⊗ Λᵏ⁺¹ T*M) → Γ(ℂ ⊗ Λᵏ⁺² T*M)` form an exact
  sequence. So the complexified de Rham complex is an elliptic complex of classical
  pseudodifferential operators of order `1`. This is the exactness of the real symbol sequence
  `ξ ∧ ·` (`TauCeti.exact_sectionPrincipalSymbol_mextDerivSection`), transported by
  `TauCeti.exact_sectionClassicalPrincipalSymbol_complexifyLinearMap_iff`. In degree `0` exactness
  is the injectivity of the symbol on functions
  (`TauCeti.injective_sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection_zero`).
* A single exterior derivative is not elliptic in general: `d_ℂ` on `k`-forms is elliptic at a
  point exactly when `n < k`, where both bundles are zero, or `k = 0` and `n ≤ 1`
  (`TauCeti.isSectionClassicalEllipticAt_complexifyLinearMap_mextDerivSection_iff`; on functions
  `TauCeti.isSectionClassicalEllipticAt_complexifyLinearMap_mextDerivSection_zero_iff`). So in
  dimension at least two `d_ℂ` is elliptic in no degree `k ≤ n`; only the complex is.

On an oriented Riemannian manifold the de Rham complex also has the codifferential
`d* : Γ(Λᵏ⁺¹ T*M) → Γ(Λᵏ T*M)` (`TauCeti.codifferentialSection`), the formal adjoint of `d` for
the Riemannian volume (`TauCeti.isFormalAdjoint_mextDerivSection_codifferentialSection`), and the
Hodge Laplacian `Δ = d*d + dd*` (`TauCeti.hodgeLaplacianSection`), of Laplace type. The Hodge
theory of the complexified de Rham complex as an elliptic complex is built from their
complexifications `d*_ℂ` and `Δ_ℂ`, which this file also places in the calculus of classical
pseudodifferential operators.

* `d*_ℂ` is a classical pseudodifferential operator of order `1`
  (`complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators`)
  with `d*_ℂ ∘ d*_ℂ = 0`, and its principal symbol sends `z ⊗ β` to `i z ⊗ (-ι_(ξ♯) β)`
  (`TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap_codifferentialSection_tmul`).
  On a compact manifold it is the Hermitian formal adjoint of `d_ℂ` for the Riemannian volume and
  the Hermitian metrics complexifying the Gram metrics of forms
  (`TauCeti.integral_inner_complexifyLinearMap_mextDerivSection`).
* `Δ_ℂ` is the Laplacian `d*_ℂ d_ℂ + d_ℂ d*_ℂ` of the complexified de Rham complex
  (`TauCeti.complexifyLinearMap_hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp`, with
  `Δ_ℂ = d*_ℂ d_ℂ` in degree `0` and `Δ_ℂ = d_ℂ d*_ℂ` in the top degree). It is a classical
  pseudodifferential operator of order `2` with principal symbol `‖ξ‖² Id`
  (`TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap_hodgeLaplacianSection`), so it is
  elliptic in every degree
  (`TauCeti.isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection`).

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §7, pp. 520–522 (elliptic complexes and the de Rham complex).
* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Springer GTM 94,
  Chapter 6 (the symbol sequence of the de Rham complex, the codifferential and the Hodge
  Laplacian).
-/

public noncomputable section

open Bundle ContMDiffSection MeasureTheory Module
open scoped ContDiff Manifold TensorProduct TauCeti.Complexification InnerProductSpace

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
  simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (mextDerivSection_mem_differentialOperators_one I₀ M k)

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

omit [T2Space M] in
/-- `d_ℂ` vanishes on forms of degree at least the dimension, where `Λᵏ⁺¹ T*M` is zero. -/
theorem complexifyLinearMap_mextDerivSection_eq_zero_of_le (hk : n ≤ k) :
    complexifyLinearMap (mextDerivSection I₀ M k) = 0 := by
  rw [mextDerivSection_eq_zero_of_finrank_le (by simpa using hk), map_zero]

omit [T2Space M] in
variable (n M k) in
/-- **The cohomology of the complexified de Rham complex** of smooth sections in degree `k + 1`,
one more than the explicit argument `k` (hence the suffix `Succ`; compare
`TauCeti.deRhamCohomology I M k`, which is in degree `k`): the quotient `ker d_ℂ ⧸ range d_ℂ` of
the smooth sections of `ℂ ⊗ Λᵏ⁺¹ T*M` killed by `d_ℂ : Γ(ℂ ⊗ Λᵏ⁺¹ T*M) → Γ(ℂ ⊗ Λᵏ⁺² T*M)` by the
range of `d_ℂ : Γ(ℂ ⊗ Λᵏ T*M) → Γ(ℂ ⊗ Λᵏ⁺¹ T*M)`. -/
abbrev complexifiedDeRhamCohomologySucc : Type _ :=
  LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1))) ⧸
    (LinearMap.range (complexifyLinearMap (mextDerivSection I₀ M k))).comap
      (LinearMap.ker (complexifyLinearMap (mextDerivSection I₀ M (k + 1)))).subtype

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
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector,
      sectionPrincipalSymbol_zero_covector _ one_ne_zero]
  have hsymb := sectionClassicalPrincipalSymbol_complexifyLinearMap
    (mextDerivSection_mem_differentialOperators_one I₀ M k) x hξ
  rw [Nat.cast_one] at hsymb
  simp [hsymb, TensorProduct.smul_tmul']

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
        ξ) := by
  simpa using (exact_sectionClassicalPrincipalSymbol_complexifyLinearMap_iff
    (mextDerivSection_mem_differentialOperators_one I₀ M k)
    (mextDerivSection_mem_differentialOperators_one I₀ M (k + 1)) x hξ).2
    (exact_sectionPrincipalSymbol_mextDerivSection BoundarylessManifold.isInteriorPoint hξ)

/-- **The symbol of the complexified exterior derivative of functions is injective** at a nonzero
covector `ξ ∈ T_x*M`: `σ₁(d_ℂ)(x, ξ) = i ξ ∧ ·` on `ℂ ⊗ Λ⁰ T_x*M`. This is the exactness of the
symbol sequence of the complexified de Rham complex in degree `0`; for the other degrees see
`TauCeti.exact_sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection`. -/
theorem injective_sectionClassicalPrincipalSymbol_complexifyLinearMap_mextDerivSection_zero (x : M)
    {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective
      (sectionClassicalPrincipalSymbol 1 (complexifyLinearMap (mextDerivSection I₀ M 0)) x ξ) := by
  have hsymb := sectionClassicalPrincipalSymbol_complexifyLinearMap
    (mextDerivSection_mem_differentialOperators_one I₀ M 0) x hξ
  rw [Nat.cast_one, pow_one] at hsymb
  rw [hsymb]
  exact (smul_right_injective _ Complex.I_ne_zero).comp
    (Module.Flat.lTensor_preserves_injective_linearMap _
      (injective_sectionPrincipalSymbol_mextDerivSection_zero
        BoundarylessManifold.isInteriorPoint hξ))

/-- **`d_ℂ` is not elliptic in degrees from `1` to the dimension.** The complexified exterior
derivative `Γ(ℂ ⊗ Λᵏ T*M) → Γ(ℂ ⊗ Λᵏ⁺¹ T*M)` is elliptic of order `1` at a point exactly when
`n < k`, where both bundles are zero, or `k = 0` and `n ≤ 1`. For `1 ≤ k ≤ n` its symbol `i ξ ∧ ·`
at a nonzero covector `ξ` kills a nonzero form, and on functions in dimension at least two its
image `ℂ ⊗ ℝξ` misses the other covectors. -/
theorem isSectionClassicalEllipticAt_complexifyLinearMap_mextDerivSection_iff (x : M) :
    IsSectionClassicalEllipticAt 1 (complexifyLinearMap (mextDerivSection I₀ M k)) x ↔
      n < k ∨ k = 0 ∧ n ≤ 1 := by
  have h := isSectionClassicalEllipticAt_complexifyLinearMap_iff
    (mextDerivSection_mem_differentialOperators_one I₀ M k) x
  rw [Nat.cast_one] at h
  rw [h, isSectionEllipticAt_mextDerivSection_iff BoundarylessManifold.isInteriorPoint,
    finrank_euclideanSpace_fin]

/-- **`d_ℂ` on functions is elliptic exactly in dimension at most one.** The complexified exterior
derivative `Γ(ℂ ⊗ Λ⁰ T*M) → Γ(ℂ ⊗ Λ¹ T*M)` is elliptic of order `1` at a point exactly when
`n ≤ 1`: in higher dimension the image `ℂ ⊗ ℝξ` of its symbol at `ξ ≠ 0` misses the other
covectors, while on a curve its symbol at `ξ` is multiplication by `i ξ`. -/
theorem isSectionClassicalEllipticAt_complexifyLinearMap_mextDerivSection_zero_iff (x : M) :
    IsSectionClassicalEllipticAt 1 (complexifyLinearMap (mextDerivSection I₀ M 0)) x ↔ n ≤ 1 := by
  simpa using isSectionClassicalEllipticAt_complexifyLinearMap_mextDerivSection_iff (k := 0) x

/-! ### The complexified codifferential and Hodge Laplacian -/

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {m l : ℕ} (o : Manifold.Orientation 𝓘(ℝ, CoordinateSpace n) M (Fin m))

section Codifferential

variable (hkl : k + 1 + l = m)

omit [T2Space M] in
/-- **The complexified codifferential is a complex differential operator of order at most `1`**
between the complexified form bundles `ℂ ⊗ Λᵏ⁺¹ T*M` and `ℂ ⊗ Λᵏ T*M`, since the real
codifferential is one (`TauCeti.codifferentialSection_mem_differentialOperators_one`). -/
theorem complexifyLinearMap_codifferentialSection_mem_differentialOperators_one :
    complexifyLinearMap (codifferentialSection o hkl) ∈
      differentialOperators ℂ C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯ _ _ 1 :=
  complexifyLinearMap_mem_differentialOperators
    (codifferentialSection_mem_differentialOperators_one o hkl)

/-- **The complexified codifferential is a classical pseudodifferential operator of order `1`**
between the complexified form bundles `ℂ ⊗ Λᵏ⁺¹ T*M` and `ℂ ⊗ Λᵏ T*M`. -/
theorem complexifyLinearMap_codifferentialSection_mem_sectionClassicalPseudodifferentialOperators :
    complexifyLinearMap (codifferentialSection o hkl) ∈
      sectionClassicalPseudodifferentialOperators 1 := by
  simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (codifferentialSection_mem_differentialOperators_one o hkl)

omit [T2Space M] in
/-- `d*_ℂ ∘ d*_ℂ = 0` for the complexified codifferential. -/
@[simp]
theorem complexifyLinearMap_codifferentialSection_comp_complexifyLinearMap_codifferentialSection
    {l' : ℕ} (hkl' : k + 1 + 1 + l' = m) :
    complexifyLinearMap (codifferentialSection o hkl) ∘ₗ
      complexifyLinearMap (codifferentialSection o hkl') = 0 := by
  rw [← complexifyLinearMap_comp, codifferentialSection_comp_codifferentialSection, map_zero]

omit [T2Space M] in
/-- `d*_ℂ (d*_ℂ s) = 0` for every smooth complex-valued form `s`. -/
@[simp]
theorem complexifyLinearMap_codifferentialSection_complexifyLinearMap_codifferentialSection
    {l' : ℕ} (hkl' : k + 1 + 1 + l' = m)
    (s : Cₛ^∞⟮I₀; Complexification (CoordinateSpace n [⋀^Fin (k + 1 + 1)]→L[ℝ] ℝ),
      fun x : M ↦ ℂ ⊗[ℝ] (TangentSpace I₀ x [⋀^Fin (k + 1 + 1)]→L[ℝ] Trivial M ℝ x)⟯) :
    complexifyLinearMap (codifferentialSection o hkl)
      (complexifyLinearMap (codifferentialSection o hkl') s) = 0 :=
  LinearMap.congr_fun
    (complexifyLinearMap_codifferentialSection_comp_complexifyLinearMap_codifferentialSection
      o hkl hkl') s

/-- **The principal symbol of the complexified codifferential** at a covector `ξ ∈ T_x*M`, in the
Fourier convention, sends `z ⊗ β` to `i z ⊗ (-ι_(ξ♯) β)`, where `-ι_(ξ♯) β` is the geometric
principal symbol of the real codifferential
(`TauCeti.sectionPrincipalSymbol_codifferentialSection_apply`). -/
@[simp]
theorem sectionClassicalPrincipalSymbol_complexifyLinearMap_codifferentialSection_tmul (x : M)
    (ξ : TangentSpace I₀ x →L[ℝ] ℝ) (z : ℂ)
    (β : TangentSpace I₀ x [⋀^Fin (k + 1)]→L[ℝ] Trivial M ℝ x) :
    sectionClassicalPrincipalSymbol 1 (complexifyLinearMap (codifferentialSection o hkl)) x ξ
        (z ⊗ₜ[ℝ] β) =
      (Complex.I * z) ⊗ₜ[ℝ] sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint
        ⟨codifferentialSection o hkl, codifferentialSection_mem_differentialOperators_one o hkl⟩
          ξ β := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector,
      sectionPrincipalSymbol_zero_covector _ one_ne_zero]
  have hsymb := sectionClassicalPrincipalSymbol_complexifyLinearMap
    (codifferentialSection_mem_differentialOperators_one o hkl) x hξ
  rw [Nat.cast_one] at hsymb
  simp [hsymb, TensorProduct.smul_tmul']

/-- The Riemannian volume and the formal adjointness of the codifferential need only a continuous
metric. -/
local instance instIsContinuousRiemannianBundleTangentSpaceDeRham :
    IsContinuousRiemannianBundle (CoordinateSpace n) (fun x : M ↦ TangentSpace I₀ x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₀) (n := ∞)
    (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace I₀ x)

/-- **The complexified codifferential is the Hermitian formal adjoint of the complexified exterior
derivative.** On a compact oriented Riemannian manifold, for the Riemannian volume and the
Hermitian metrics of `ℂ ⊗ Λᵏ T*M` and `ℂ ⊗ Λᵏ⁺¹ T*M` complexifying the Gram metrics of forms,
`∫ ⟪d_ℂ u, v⟫ = ∫ ⟪u, d*_ℂ v⟫` for all smooth sections `u` and `v`. This is the complexification
of `TauCeti.isFormalAdjoint_mextDerivSection_codifferentialSection`. -/
theorem integral_inner_complexifyLinearMap_mextDerivSection [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] :
    letI := (alternatingFormRiemannianMetric (CoordinateSpace n) I₀
      (fun x : M ↦ TangentSpace I₀ x) ∞ k).complexificationNormedAddCommGroup
    letI := (alternatingFormRiemannianMetric (CoordinateSpace n) I₀
      (fun x : M ↦ TangentSpace I₀ x) ∞ k).complexificationInnerProductSpace
    letI := (alternatingFormRiemannianMetric (CoordinateSpace n) I₀
      (fun x : M ↦ TangentSpace I₀ x) ∞ (k + 1)).complexificationNormedAddCommGroup
    letI := (alternatingFormRiemannianMetric (CoordinateSpace n) I₀
      (fun x : M ↦ TangentSpace I₀ x) ∞ (k + 1)).complexificationInnerProductSpace
    ∀ u v, ∫ x, ⟪complexifyLinearMap (mextDerivSection I₀ M k) u x, v x⟫_ℂ
        ∂riemannianVolume I₀ M =
      ∫ x, ⟪u x, complexifyLinearMap (codifferentialSection o hkl) v x⟫_ℂ
        ∂riemannianVolume I₀ M := by
  exact LinearMap.isFormalAdjoint_iff_forall_integral_inner_complexifyLinearMap_eq.1
    (isFormalAdjoint_mextDerivSection_codifferentialSection_alternatingFormRiemannianMetric o hkl)

end Codifferential

section HodgeLaplacian

/-- **The complexified Hodge Laplacian is a classical pseudodifferential operator of order `2`**
on the complexified form bundle `ℂ ⊗ Λᵏ T*M`. -/
theorem complexifyLinearMap_hodgeLaplacianSection_mem_sectionClassicalPseudodifferentialOperators
    (hkl : k + l = m) :
    complexifyLinearMap (hodgeLaplacianSection o hkl) ∈
      sectionClassicalPseudodifferentialOperators 2 := by
  simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (hodgeLaplacianSection_mem_differentialOperators_two o hkl)

/-- **The principal symbol of the complexified Hodge Laplacian** at a covector `ξ ∈ T_x*M` is
`‖ξ‖² Id`, the norm being the one the metric induces on `T_x*M`. -/
@[simp]
theorem sectionClassicalPrincipalSymbol_complexifyLinearMap_hodgeLaplacianSection
    (hkl : k + l = m) (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol 2 (complexifyLinearMap (hodgeLaplacianSection o hkl)) x ξ =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  simpa using IsSectionLaplaceType.sectionClassicalPrincipalSymbol_complexifyLinearMap
    (isSectionLaplaceType_hodgeLaplacianSection o hkl) x ξ

/-- **The complexified Hodge Laplacian is elliptic**: it is an elliptic classical
pseudodifferential operator of order `2` on `ℂ ⊗ Λᵏ T*M`, in every degree. -/
theorem isSectionClassicalElliptic_complexifyLinearMap_hodgeLaplacianSection (hkl : k + l = m) :
    IsSectionClassicalElliptic 2 (complexifyLinearMap (hodgeLaplacianSection o hkl)) :=
  (isSectionLaplaceType_hodgeLaplacianSection o hkl).isSectionClassicalElliptic_complexifyLinearMap

omit [T2Space M] in
/-- In positive dimension the complexified Hodge Laplacian on `ℂ ⊗ Λ⁰ T*M` is
`Δ_ℂ = d*_ℂ ∘ d_ℂ`. -/
theorem complexifyLinearMap_hodgeLaplacianSection_zero_add_one_eq_comp (hkl : 0 + (l + 1) = m)
    (hkl' : 0 + 1 + l = m) :
    complexifyLinearMap (hodgeLaplacianSection o hkl) =
      complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
        complexifyLinearMap (mextDerivSection I₀ M 0) := by
  rw [hodgeLaplacianSection_zero_add_one_eq_comp o hkl hkl', complexifyLinearMap_comp]

omit [T2Space M] in
/-- In the top degree the complexified Hodge Laplacian is `Δ_ℂ = d_ℂ ∘ d*_ℂ`. -/
theorem complexifyLinearMap_hodgeLaplacianSection_add_one_zero_eq_comp (hkl : k + 1 + 0 = m) :
    complexifyLinearMap (hodgeLaplacianSection o hkl) =
      complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
        complexifyLinearMap (codifferentialSection o hkl) := by
  rw [hodgeLaplacianSection_add_one_zero_eq_comp o hkl, complexifyLinearMap_comp]

omit [T2Space M] in
/-- Strictly between degree `0` and the top degree the complexified Hodge Laplacian is
`Δ_ℂ = d*_ℂ ∘ d_ℂ + d_ℂ ∘ d*_ℂ`. -/
theorem complexifyLinearMap_hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp
    (hkl : k + 1 + (l + 1) = m) (hkl' : k + 1 + 1 + l = m) :
    complexifyLinearMap (hodgeLaplacianSection o hkl) =
      complexifyLinearMap (codifferentialSection o hkl') ∘ₗ
          complexifyLinearMap (mextDerivSection I₀ M (k + 1)) +
        complexifyLinearMap (mextDerivSection I₀ M k) ∘ₗ
          complexifyLinearMap (codifferentialSection o hkl) := by
  rw [hodgeLaplacianSection_add_one_add_one_eq_comp_add_comp o hkl hkl', map_add,
    complexifyLinearMap_comp, complexifyLinearMap_comp]

end HodgeLaplacian

end Riemannian

end TauCeti
