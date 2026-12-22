/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Complexification
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Principal symbols of complexified operators between real bundles

Fourier principal symbols of operators between real vector bundles are read after complexifying
the bundles. Let `D : Γ(V) → Γ(W)` be a real differential operator of order at most `k` between
smooth real vector bundles, and `D_ℂ : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` its complexification
(`ContMDiffSection.complexifyLinearMap`), which applies `D` to the real and imaginary parts of a
section. At every nonzero real covector `ξ ∈ T*ₓM`, the classical principal symbol of order `k`
of `D_ℂ` is `i ^ k` times the scalar extension of the geometric principal symbol of `D`
(`TauCeti.sectionPrincipalSymbol`), defined by iterated commutators with real functions:

`σ_k(D_ℂ)(x, ξ) = i ^ k (σ_geom(D)(ξ))_ℂ`.

This is the angular-frequency convention `σ(∂ⱼ) = i ξⱼ` of the classical calculus, the bundle
form of `TauCeti.classicalPrincipalSymbol_complexifyLinearMap`. Accordingly, removing the factor
`i ^ k` makes the symbol act on the real and imaginary parts separately. Bijectivity at nonzero
covectors is preserved and reflected, so `D_ℂ` is elliptic exactly where `D` is.

If `D : Γ(V) → Γ(V)` is of Laplace type with constant `c` (`TauCeti.IsSectionLaplaceType`), its
geometric symbol is `-(c ‖ξ‖²) Id`, so `D_ℂ` has the Fourier principal symbol `c ‖ξ‖² Id` of order
`2` and is an elliptic classical pseudodifferential operator of order `2`. This applies to the
complexifications of real operators of Laplace type, such as rough Laplacians and Hodge
Laplacians.

A complex-linear operator that agrees with `D` on the real sections is `D_ℂ`
(`ContMDiffSection.eq_complexifyLinearMap_iff`), so all of this applies to such operators too.

## Main declarations

* `TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap` compares the classical symbol on
  the complexified fibres with the geometric symbol on the real fibres.
* `TauCeti.isSectionClassicalEllipticAt_complexifyLinearMap_iff` and
  `TauCeti.isSectionClassicalElliptic_complexifyLinearMap_iff` compare ellipticity.
* `TauCeti.isSectionClassicalElliptic_complexifyLinearMap_of_sectionPrincipalSymbol_eq_smul_id`: an
  operator whose geometric symbol is a nonzero scalar at every nonzero covector has an elliptic
  complexification.
* `TauCeti.exact_sectionClassicalPrincipalSymbol_complexifyLinearMap_iff` compares exactness of
  symbol sequences at a nonzero covector, as needed for elliptic complexes.
* `TauCeti.complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators`: the
  complexification of a real differential operator of order at most `k` is a classical
  pseudodifferential operator of order `k`.
* `TauCeti.IsSectionLaplaceType.sectionClassicalPrincipalSymbol_complexifyLinearMap` and
  `TauCeti.IsSectionLaplaceType.isSectionClassicalElliptic_complexifyLinearMap`: operators of
  Laplace type.
-/

public noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

section DifferentialOperator

variable {k : ℕ}
  {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯}

/-- **The principal symbol of a complexified differential operator.** Let `D : Γ(V) → Γ(W)` be a
real differential operator of order at most `k`. At every nonzero covector `ξ ∈ T*ₓM`, the
principal symbol of order `k` of its complexification is `i ^ k` times the scalar extension of the
geometric principal symbol of `D`: the angular-frequency convention `σ(∂ⱼ) = i ξⱼ`. -/
theorem sectionClassicalPrincipalSymbol_complexifyLinearMap
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (x : M) {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    sectionClassicalPrincipalSymbol k (complexifyLinearMap D) x ξ =
      Complex.I ^ k • (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint
        ⟨D, hD⟩ ξ).baseChange ℂ := by
  have hDℂ := complexifyLinearMap_mem_differentialOperators hD
  have hreal (v : V x) : sectionClassicalPrincipalSymbol k (complexifyLinearMap D) x ξ
      (1 ⊗ₜ[ℝ] v) = (Complex.I ^ k • (sectionPrincipalSymbol I₀
        BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ ξ).baseChange ℂ) (1 ⊗ₜ[ℝ] v) := by
    rw [sectionClassicalPrincipalSymbol_apply_of_mem_differentialOperators hDℂ x hξ,
      sectionPrincipalSymbol_one_tmul_of_intertwining
        (P := ⟨_, restrictScalars_mem_differentialOperators_of_complex hDℂ⟩) (D := ⟨D, hD⟩)
        (fun s ↦ complexifyLinearMap_oneTmulLinearMap D s) BoundarylessManifold.isInteriorPoint,
      LinearMap.smul_apply, LinearMap.baseChange_tmul]
  refine TensorProduct.AlgebraTensorModule.ext fun z v ↦ ?_
  rw [show z ⊗ₜ[ℝ] v = z • ((1 : ℂ) ⊗ₜ[ℝ] v) by simp [TensorProduct.smul_tmul'],
    map_smul, map_smul, hreal]

/-- After removing the angular-frequency factor `i ^ k`, the real part of the principal symbol of
the complexification is the geometric symbol applied to the real part of the vector. -/
theorem realPart_neg_I_pow_smul_sectionClassicalPrincipalSymbol_complexifyLinearMap
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (x : M) {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (v : ℂ ⊗[ℝ] V x) :
    realPart (W x)
        ((-Complex.I) ^ k • sectionClassicalPrincipalSymbol k (complexifyLinearMap D) x ξ v) =
      sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ ξ
        (realPart (V x) v) := by
  rw [sectionClassicalPrincipalSymbol_complexifyLinearMap hD x hξ]
  simp [smul_smul, ← mul_pow]

/-- After removing the angular-frequency factor `i ^ k`, the imaginary part of the principal
symbol of the complexification is the geometric symbol applied to the imaginary part of the
vector. -/
theorem imaginaryPart_neg_I_pow_smul_sectionClassicalPrincipalSymbol_complexifyLinearMap
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (x : M) {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) (v : ℂ ⊗[ℝ] V x) :
    imaginaryPart (W x)
        ((-Complex.I) ^ k • sectionClassicalPrincipalSymbol k (complexifyLinearMap D) x ξ v) =
      sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ ξ
        (imaginaryPart (V x) v) := by
  rw [sectionClassicalPrincipalSymbol_complexifyLinearMap hD x hξ]
  simp [smul_smul, ← mul_pow]

/-- **Elliptic complexified operators.** The complexification of a real differential operator
`D` of order at most `k` is elliptic of order `k` at `x` exactly when `D` is elliptic at `x` in
the sense of its geometric principal symbol. -/
theorem isSectionClassicalEllipticAt_complexifyLinearMap_iff
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (x : M) :
    IsSectionClassicalEllipticAt k (complexifyLinearMap D) x ↔
      IsSectionEllipticAt ⟨D, hD⟩ x := by
  have hbij {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
      Function.Bijective (sectionClassicalPrincipalSymbol k (complexifyLinearMap D) x ξ) ↔
      Function.Bijective
        (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ ξ) := by
    rw [sectionClassicalPrincipalSymbol_complexifyLinearMap hD x hξ]
    let σ := sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ ξ
    let e := LinearEquiv.smulOfNeZero ℂ (ℂ ⊗[ℝ] W x) (Complex.I ^ k)
      (pow_ne_zero k Complex.I_ne_zero)
    have he : Complex.I ^ k • σ.baseChange ℂ = e.toLinearMap ∘ₗ σ.baseChange ℂ := by
      refine LinearMap.ext fun v ↦ ?_
      simp [e]
    rw [he, LinearMap.coe_comp]
    refine (e.bijective.of_comp_iff' _).trans ?_
    rw [LinearMap.baseChange_eq_lTensor, Module.FaithfullyFlat.lTensor_bijective_iff_bijective]
  rw [isSectionClassicalEllipticAt_iff, isSectionEllipticAt_iff]
  exact ⟨fun h _ ξ hξ ↦ (hbij hξ).1 (h ξ hξ),
    fun h ξ hξ ↦ (hbij hξ).2 (h BoundarylessManifold.isInteriorPoint ξ hξ)⟩

/-- The complexification of a real differential operator `D` of order at most `k` is elliptic of
order `k` exactly when `D` is elliptic. -/
theorem isSectionClassicalElliptic_complexifyLinearMap_iff
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k) :
    IsSectionClassicalElliptic k (complexifyLinearMap D) ↔ IsSectionElliptic ⟨D, hD⟩ := by
  rw [isSectionClassicalElliptic_iff, isSectionElliptic_iff]
  exact forall_congr' (isSectionClassicalEllipticAt_complexifyLinearMap_iff hD)

/-- **Complexified operators with scalar principal symbols are elliptic.** If the geometric
principal symbol of a real differential operator `P : Γ(V) → Γ(V)` of order at most `k` is a
nonzero real multiple of the identity at every nonzero covector, as for an operator of Laplace
type, its complexification is elliptic of order `k`: its classical principal symbol is bijective at
every nonzero covector. That the complexification is a classical pseudodifferential operator of
order `k` is `complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators`. -/
theorem isSectionClassicalElliptic_complexifyLinearMap_of_sectionPrincipalSymbol_eq_smul_id
    {P : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯}
    (hP : P ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; F, V⟯ k)
    (h : ∀ (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ), ξ ≠ 0 → ∃ q : ℝ, q ≠ 0 ∧
      sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ = q • LinearMap.id) :
    IsSectionClassicalElliptic k (complexifyLinearMap P) := by
  refine (isSectionClassicalElliptic_complexifyLinearMap_iff hP).2
    (isSectionElliptic_iff.2 fun x ↦ isSectionEllipticAt_iff.2 fun _ ξ hξ ↦ ?_)
  obtain ⟨q, hq, hPq⟩ := h x ξ hξ
  rw [hPq]
  exact (LinearEquiv.smulOfNeZero ℝ (V x) q hq).bijective

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- **Complexified differential operators are classical pseudodifferential operators.** The
complexification of a real differential operator of order at most `k` between real bundles is a
classical pseudodifferential operator of order `k` between the complexified bundles. -/
theorem complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k) :
    complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators k :=
  mem_sectionClassicalPseudodifferentialOperators_of_mem_differentialOperators
    (complexifyLinearMap_mem_differentialOperators hD)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- The complexification of a real bundle map, a differential operator of order `0` between real
bundles, is a classical pseudodifferential operator of order `0`. -/
theorem complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators_zero
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ 0) :
    complexifyLinearMap D ∈ sectionClassicalPseudodifferentialOperators 0 := by
  simpa using complexifyLinearMap_mem_sectionClassicalPseudodifferentialOperators hD

/-- **Exactness of symbol sequences under complexification.** Let `D : Γ(V) → Γ(W)` and
`D' : Γ(W) → Γ(U)` be real differential operators of orders at most `k` and `k'`. At every nonzero
covector `ξ`, the classical symbol sequence `σ_k(D_ℂ)(x, ξ)`, `σ_k'(D'_ℂ)(x, ξ)` of their
complexifications is exact exactly when the geometric symbol sequence `σ(D)(ξ)`, `σ(D')(ξ)` is.
The factors `i ^ k` and `i ^ k'` of the Fourier convention do not affect exactness, and
complexification preserves and reflects it since `ℂ` is faithfully flat over `ℝ`. -/
theorem exact_sectionClassicalPrincipalSymbol_complexifyLinearMap_iff {k' : ℕ}
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {U : M → Type*} [TopologicalSpace (TotalSpace K U)] [∀ x, AddCommGroup (U x)]
    [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)] [FiberBundle K U] [VectorBundle ℝ K U]
    [ContMDiffVectorBundle ∞ K U 𝓘(ℝ, CoordinateSpace n)]
    [∀ x, TopologicalSpace (ℂ ⊗[ℝ] U x)] [∀ x, IsComplexificationTopology (U x)]
    {D' : Cₛ^∞⟮I₀; G, W⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; K, U⟯}
    (hD : D ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; F, V⟯ Cₛ^∞⟮I₀; G, W⟯ k)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮I₀, M; ℝ⟯ Cₛ^∞⟮I₀; G, W⟯ Cₛ^∞⟮I₀; K, U⟯ k')
    (x : M) {ξ : TangentSpace I₀ x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Exact (sectionClassicalPrincipalSymbol k (complexifyLinearMap D) x ξ)
        (sectionClassicalPrincipalSymbol k' (complexifyLinearMap D') x ξ) ↔
      Function.Exact (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ ξ)
        (sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint ⟨D', hD'⟩ ξ) := by
  rw [sectionClassicalPrincipalSymbol_complexifyLinearMap hD x hξ,
    sectionClassicalPrincipalSymbol_complexifyLinearMap hD' x hξ]
  set σ := sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint ⟨D, hD⟩ ξ
  set σ' := sectionPrincipalSymbol I₀ BoundarylessManifold.isInteriorPoint ⟨D', hD'⟩ ξ
  -- Multiplication by `i ^ k` is an isomorphism applied before `σ`, and by `i ^ k'` one applied
  -- after `σ'`.
  let e := LinearEquiv.smulOfNeZero ℂ (ℂ ⊗[ℝ] V x) (Complex.I ^ k)
    (pow_ne_zero k Complex.I_ne_zero)
  let e' := LinearEquiv.smulOfNeZero ℂ (ℂ ⊗[ℝ] U x) (Complex.I ^ k')
    (pow_ne_zero k' Complex.I_ne_zero)
  have he : Complex.I ^ k • σ.baseChange ℂ = σ.baseChange ℂ ∘ₗ e.toLinearMap :=
    LinearMap.ext fun v ↦ by simp [e]
  have he' : Complex.I ^ k' • σ'.baseChange ℂ = e'.toLinearMap ∘ₗ σ'.baseChange ℂ :=
    LinearMap.ext fun v ↦ by simp [e']
  rw [he, he', LinearEquiv.precomp_exact_iff_exact, LinearEquiv.postcomp_exact_iff_exact,
    LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact Module.FaithfullyFlat.lTensor_exact_iff_exact ℝ ℂ σ σ'

end DifferentialOperator

/-! ### Operators of Laplace type -/

section LaplaceType

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {D : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2} {c : ℝ}

/-- **The principal symbol of a complexified operator of Laplace type.** The complexification of
a real operator of Laplace type with constant `c` has principal symbol `c ‖ξ‖² Id` of order `2`,
the norm being the one the metric induces on `T*ₓM`. -/
theorem IsSectionLaplaceType.sectionClassicalPrincipalSymbol_complexifyLinearMap
    (hD : IsSectionLaplaceType D c) (x : M) (ξ : TangentSpace I₀ x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol 2
        (complexifyLinearMap (D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯)) x ξ =
      ((c * ‖ξ‖ ^ 2 : ℝ) : ℂ) • LinearMap.id := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [sectionClassicalPrincipalSymbol_zero_covector, ContinuousLinearMap.opNorm_zero]
  have hsymb := TauCeti.sectionClassicalPrincipalSymbol_complexifyLinearMap D.property x hξ
  rw [Nat.cast_ofNat] at hsymb
  rw [hsymb, hD.sectionPrincipalSymbol_eq, LinearMap.baseChange_smul, LinearMap.baseChange_id]
  refine LinearMap.ext fun v ↦ ?_
  -- With `r = c * ‖ξ‖ ^ 2`, the goal is `I ^ 2 • (-r) • v = (r : ℂ) • v`, mixing real and complex
  -- scalars.
  simp only [LinearMap.smul_apply, LinearMap.id_apply, Complex.I_sq]
  module

/-- **Complexified operators of Laplace type are elliptic.** The complexification of a real
operator of Laplace type is an elliptic classical pseudodifferential operator of order `2`. -/
theorem IsSectionLaplaceType.isSectionClassicalElliptic_complexifyLinearMap
    (hD : IsSectionLaplaceType D c) :
    IsSectionClassicalElliptic 2
      (complexifyLinearMap (D : Cₛ^∞⟮I₀; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I₀; F, V⟯)) :=
  isSectionClassicalElliptic_of_sectionClassicalPrincipalSymbol_eq_smul_id
    hD.sectionClassicalPrincipalSymbol_complexifyLinearMap fun _ ξ hξ ↦
      Complex.ofReal_ne_zero.2 (mul_ne_zero hD.pos.ne' (pow_ne_zero _ fun h ↦
        hξ ((ContinuousLinearMap.opNorm_zero_iff ξ).1 h)))

end LaplaceType

end TauCeti
