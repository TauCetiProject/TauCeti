/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import TauCeti.Analysis.Pseudodifferential.Manifold.Positivity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Positive pseudodifferential operators on a vector bundle have positive principal symbols

Let `M` be a manifold modelled on `ℝⁿ` with a positive continuous density measure `μ`
(`TauCeti.IsPositiveDensityMeasure`), and let `E` be a smooth complex vector bundle of finite rank
over `M` whose fibres carry smooth real inner products invariant under multiplication by `i`, the
real parts of the Hermitian metrics `⟪v, w⟫_ℂ = ⟪v, w⟫ - i ⟪v, i w⟫`. Let
`P : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `m`
(`TauCeti.sectionClassicalPseudodifferentialOperators`). This file proves that positivity of `P`
forces positivity of its principal symbol `σ_m(P)(x, ξ) : E_x → E_x`
(`TauCeti.sectionClassicalPrincipalSymbol`), the bundle form of
`TauCeti.classicalPrincipalSymbol_nonneg`.

If `P` is positive for the Hermitian pairing on the compactly supported sections supported in an
open set `U`, that is `0 ≤ ∫ ⟪s, P s⟫_ℂ dμ` (a complex number that is real and nonnegative), then
`⟪v, σ_m(P)(x, ξ) v⟫_ℂ` is real and nonnegative for every `x ∈ U`, every covector `ξ ∈ T*ₓM` and
every `v ∈ E_x` (`TauCeti.extendRCLike_innerₗ_sectionClassicalPrincipalSymbol_nonneg`).

For a formally self-adjoint `P` the Hermitian pairing `∫ ⟪s, P s⟫_ℂ dμ` is the real number
`∫ ⟪s, P s⟫ dμ` (`LinearMap.IsFormalAdjoint.integral_complexInnerSection_self_eq_ofReal`), so
positivity for the real inner products suffices, and the principal symbol, which is symmetric
(`TauCeti.isSymmetric_sectionClassicalPrincipalSymbol_of_isFormalAdjoint`), is a positive
endomorphism of the real inner product space `E_x`
(`TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_isFormalAdjoint`). Where `P` is moreover
elliptic, `σ_m(P)(x, ξ)` is injective at every nonzero covector, and the quadratic form of a
positive endomorphism only vanishes on its kernel, so `⟪σ_m(P)(x, ξ) v, v⟫ > 0` for `v ≠ 0`
(`TauCeti.IsSectionClassicalEllipticAt.inner_sectionClassicalPrincipalSymbol_pos`). Thus a
formally self-adjoint, positive elliptic operator, such as a strictly positive self-adjoint elliptic
operator on a compact manifold, has a strictly positive principal symbol off the zero section
(`TauCeti.IsSectionClassicalElliptic.inner_sectionClassicalPrincipalSymbol_pos`). This positivity
is what the fibrewise real powers `σ_m(P) ^ z` of the principal symbol require.

**Hermitian metrics.** When the fibres carry Hermitian inner products `⟪·, ·⟫_ℂ` whose real parts
are a smooth Riemannian metric (`InnerProductSpace.rclikeToReal`), on a compact manifold, the same
holds for `P` formally self-adjoint for the Hermitian metric, `∫ ⟪P u, v⟫_ℂ dμ = ∫ ⟪u, P v⟫_ℂ dμ`,
with `0 ≤ re ∫ ⟪P u, u⟫_ℂ dμ`: then `σ_m(P)(x, ξ)` is a positive endomorphism of the complex inner
product space `G_x`
(`TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_forall_integral_inner_eq`), and, when
`P` is elliptic, `re ⟪σ_m(P)(x, ξ) v, v⟫_ℂ > 0` at nonzero covectors and nonzero `v`
(`TauCeti.IsSectionClassicalElliptic.re_inner_sectionClassicalPrincipalSymbol_pos`); the principal
symbol is Hermitian
(`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_forall_integral_inner_eq`). Both hypotheses
can be read off the realization `A` of `P` in `L²` with domain `H^m(M; E)`
(`TauCeti.sectionChartSobolevRealization`): if `A` is symmetric, for instance self-adjoint, then
`P` is formally self-adjoint
(`TauCeti.integral_inner_eq_of_isFormalAdjoint_sectionChartSobolevRealization`), and the pairing
`∫ ⟪P u, u⟫_ℂ dμ` is the quadratic form `⟪A u, u⟫` of `A`. So a symmetric realization with
`0 ≤ re ⟪A u, u⟫` has positive principal symbols
(`TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization`), positive
definite ones when `P` is elliptic
(`IsSectionClassicalElliptic.re_inner_sectionClassicalPrincipalSymbol_pos_of_sectionChartSobolevRealization`
in the namespace `TauCeti`), in the form in which Seeley's construction of the powers of `A` takes
it (`TauCeti.exists_negPow_eq_integral_Ioi_sectionChartSobolevResolventParametrix_add_sum_sub`).
The expansion of the chart symbols of `P` around parameter-elliptic models
(`TauCeti.exists_isHomogeneousAbove_isParameterElliptic_eq_add_sum_add_of_chartCutoffSection`)
takes it in the real form instead, for the real inner products underlying the Hermitian metrics.

## The argument

Extend `v ∈ E_x` to a compactly supported section `s`, and read `P` along `s`: the scalar operator
`Q g = ⟪s, P (g s)⟫_ℂ` on complex-valued functions is a classical pseudodifferential operator of
order `m`
(`TauCeti.complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`),
with principal symbol `⟪s(x), σ_m(P)(x, ξ) s(x)⟫_ℂ`
(`TauCeti.classicalPrincipalSymbol_complexInnerSection_comp_comp_toSpanSingleton`). Since the
Hermitian metric is conjugate-symmetric and complex-linear in its second argument,
`⟪Q g, g⟫ = conj ⟪g s, P (g s)⟫_ℂ` pointwise, so `Q` is positive on the functions supported in `U`
whenever `P` is positive on the sections supported in `U`. The scalar theorem
`TauCeti.classicalPrincipalSymbol_nonneg` then applies to `Q`.

## Main results

* `TauCeti.extendRCLike_innerₗ_sectionClassicalPrincipalSymbol_nonneg`: an operator positive for
  the Hermitian pairing on the sections supported in `U` has `⟪v, σ_m(P)(x, ξ) v⟫_ℂ ≥ 0` over `U`.
* `TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_isFormalAdjoint`: a formally self-adjoint
  operator positive on the sections supported in `U` has positive principal symbols over `U`.
* `TauCeti.IsSectionClassicalEllipticAt.inner_sectionClassicalPrincipalSymbol_pos`: where it is
  moreover elliptic, its principal symbol is strictly positive at nonzero covectors.
* `TauCeti.IsSectionClassicalElliptic.inner_sectionClassicalPrincipalSymbol_pos`: a formally
  self-adjoint, positive elliptic operator has strictly positive principal symbols at every nonzero
  covector.
* `TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_forall_integral_inner_eq`,
  `TauCeti.IsSectionClassicalElliptic.re_inner_sectionClassicalPrincipalSymbol_pos`: the same for
  the Hermitian metrics on a compact manifold.
* the same for an operator whose realization in `L²` is symmetric and nonnegative:
  `TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization` and, for
  elliptic operators,
  `IsSectionClassicalElliptic.re_inner_sectionClassicalPrincipalSymbol_pos_of_sectionChartSobolevRealization`
  in the namespace `TauCeti`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators acting on rapidly oscillating functions, and operators between
  sections of vector bundles after Definition 18.1.20).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open ContMDiffSection (complexInnerSection complexInnerSection_apply)
open scoped ComplexConjugate ComplexOrder ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-! ### Real parts of Hermitian metrics -/

section Real

variable {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] {μ : Measure M} {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℂ V] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- Reading `P` along a section `s`, the scalar operator `Q g = ⟪s, P (g s)⟫_ℂ` pairs with `g` as
`P` pairs with `g s`: `⟪Q g, g⟫ = conj ⟪g s, P (g s)⟫_ℂ` pointwise. -/
private theorem inner_complexInnerSection_comp_comp_toSpanSingleton_apply
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (x : M) :
    inner ℂ ((complexInnerSection s ∘ₗ P ∘ₗ
        (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) g x) (g x) =
      conj (complexInnerSection (g • s) (P (g • s)) x) := by
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, complexInnerSection_apply, RCLike.inner_apply,
    conj_extendRCLike_innerₗ (hE x), ContMDiffSection.smul_apply_of_normedAlgebra, map_smul,
    smul_eq_mul]

/-- **A positive operator on a bundle has a nonnegative principal symbol.** Let `μ` be a positive
continuous density measure on `M`, `U` an open set and `P : Γ(E) → Γ(E)` an operator, for fibre
inner products invariant under multiplication by `i`. If `0 ≤ ∫ ⟪s, P s⟫_ℂ dμ` for every compactly
supported smooth section `s` supported in `U`, for the Hermitian metric
`⟪v, w⟫_ℂ = ⟪v, w⟫ - i ⟪v, i w⟫` (a real nonnegative number), then `⟪v, σ_m(P)(x, ξ) v⟫_ℂ` is real
and nonnegative at every `x ∈ U`, every covector `ξ ∈ T*ₓM` and every `v ∈ E_x`. This is the
content when `P` is a classical pseudodifferential operator of order `m`; otherwise `σ_m(P)` is `0`
by convention. -/
theorem extendRCLike_innerₗ_sectionClassicalPrincipalSymbol_nonneg
    (hμ : IsPositiveDensityMeasure 𝓘(ℝ, CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫) {U : Set M} (hU : IsOpen U)
    (hpos : ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport → s.tsupport ⊆ U →
      0 ≤ ∫ x, complexInnerSection s (P s) x ∂μ)
    {x : M} (hx : x ∈ U) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (v : E x) :
    0 ≤ Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ (E x) v)
      (sectionClassicalPrincipalSymbol m P x ξ v) := by
  by_cases hP : P ∈ sectionClassicalPseudodifferentialOperators m
  swap
  · simp [sectionClassicalPrincipalSymbol_of_notMem hP]
  -- Extend `v` to a compactly supported section `s` and read `P` along `s`.
  obtain ⟨s, rfl, hs, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (n := ∞) x v Filter.univ_mem
  have h := classicalPrincipalSymbol_nonneg (m := m) (P := complexInnerSection s ∘ₗ P ∘ₗ
    (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) hμ hU (fun g hg hgU ↦ ?_) hx ξ
  · rwa [classicalPrincipalSymbol_complexInnerSection_comp_comp_toSpanSingleton hP s hs] at h
  -- The scalar operator is positive on the functions `g` supported in `U`, as `P` is on `g s`.
  have hgs : (g • s).tsupport ⊆ tsupport g :=
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra g s).trans inter_subset_left
  simp only [inner_complexInnerSection_comp_comp_toSpanSingleton_apply hE, integral_conj]
  exact star_nonneg_iff.2
    (hpos _ (hg.of_isClosed_subset (ContMDiffSection.isClosed_tsupport _) hgs) (hgs.trans hgU))

/-- **A positive formally self-adjoint operator on a bundle has positive principal symbols.** Let
`μ` be a measure on `M`, finite on compact sets, with a smooth positive density, `U` an open set
and `P : Γ(E) → Γ(E)` an operator that is its own formal adjoint, for fibre inner products invariant
under multiplication by `i`. If `0 ≤ ∫ ⟪P s, s⟫ dμ` for every compactly supported smooth section
`s` supported in `U`, then at every `x ∈ U` and every covector `ξ ∈ T*ₓM` the principal symbol
`σ_m(P)(x, ξ)` is a positive endomorphism of the real inner product space `E_x`. -/
theorem isPositive_sectionClassicalPrincipalSymbol_of_isFormalAdjoint
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPP : (P.restrictScalars ℝ).IsFormalAdjoint (P.restrictScalars ℝ) μ) {U : Set M}
    (hU : IsOpen U)
    (hpos : ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport → s.tsupport ⊆ U →
      0 ≤ ∫ x, ⟪P s x, s x⟫ ∂μ)
    {x : M} (hx : x ∈ U) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    ((sectionClassicalPrincipalSymbol m P x ξ).restrictScalars ℝ).IsPositive := by
  by_cases hP : P ∈ sectionClassicalPseudodifferentialOperators m
  swap
  · simp [sectionClassicalPrincipalSymbol_of_notMem hP]
  refine ⟨isSymmetric_sectionClassicalPrincipalSymbol_of_isFormalAdjoint hμ hE hP hPP x ξ,
    fun v ↦ ?_⟩
  -- For the formally self-adjoint `P` the Hermitian pairing is the real one, so `P` is positive
  -- for the Hermitian pairing.
  have h := extendRCLike_innerₗ_sectionClassicalPrincipalSymbol_nonneg (m := m) (P := P)
    hμ.isPositiveDensityMeasure hE hU (fun s hs hsU ↦ ?_) hx ξ v
  · simpa [real_inner_comm] using (Complex.nonneg_iff.1 h).1
  rw [hPP.integral_complexInnerSection_self_eq_ofReal hE hs]
  exact Complex.zero_le_real.2 (by simpa only [real_inner_comm] using hpos s hs hsU)

/-- **A positive formally self-adjoint operator elliptic at a point has strictly positive
principal symbols there.** Under the hypotheses of
`TauCeti.isPositive_sectionClassicalPrincipalSymbol_of_isFormalAdjoint`, if `P` is moreover
elliptic of order `m` at `x ∈ U`, then `⟪σ_m(P)(x, ξ) v, v⟫ > 0` for every nonzero covector
`ξ ∈ T*ₓM` and every nonzero `v ∈ E_x`. -/
theorem IsSectionClassicalEllipticAt.inner_sectionClassicalPrincipalSymbol_pos {x : M}
    (hPx : IsSectionClassicalEllipticAt m P x) [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPP : (P.restrictScalars ℝ).IsFormalAdjoint (P.restrictScalars ℝ) μ) {U : Set M}
    (hU : IsOpen U)
    (hpos : ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport → s.tsupport ⊆ U →
      0 ≤ ∫ x, ⟪P s x, s x⟫ ∂μ)
    (hx : x ∈ U) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {v : E x}
    (hv : v ≠ 0) :
    0 < ⟪sectionClassicalPrincipalSymbol m P x ξ v, v⟫ := by
  -- The quadratic form of a positive endomorphism is positive outside its kernel, which is zero.
  simpa using (isPositive_sectionClassicalPrincipalSymbol_of_isFormalAdjoint (m := m) hμ hE hPP hU
    hpos hx ξ).re_inner_pos_left_of_apply_ne_zero
      (hPx.sectionClassicalPrincipalSymbol_apply_ne_zero hξ hv)

/-- **A positive formally self-adjoint elliptic operator on a bundle has strictly positive
principal symbols.** Let `μ` be a measure on `M`, finite on compact sets, with a smooth positive
density, and `P : Γ(E) → Γ(E)` an elliptic operator of order `m` that is its own formal adjoint,
for fibre inner products invariant under multiplication by `i`, with `0 ≤ ∫ ⟪P s, s⟫ dμ` for every
compactly supported smooth section `s`. Then `⟪σ_m(P)(x, ξ) v, v⟫ > 0` at every point `x`, every
nonzero covector `ξ ∈ T*ₓM` and every nonzero `v ∈ E_x`. -/
theorem IsSectionClassicalElliptic.inner_sectionClassicalPrincipalSymbol_pos
    (hPe : IsSectionClassicalElliptic m P) [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPP : (P.restrictScalars ℝ).IsFormalAdjoint (P.restrictScalars ℝ) μ)
    (hpos : ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, IsCompact s.tsupport →
      0 ≤ ∫ x, ⟪P s x, s x⟫ ∂μ)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {v : E x}
    (hv : v ≠ 0) :
    0 < ⟪sectionClassicalPrincipalSymbol m P x ξ v, v⟫ :=
  (isSectionClassicalElliptic_iff.1 hPe x).inner_sectionClassicalPrincipalSymbol_pos hμ hE hPP
    isOpen_univ (fun s hs _ ↦ hpos s hs) (mem_univ x) hξ hv

end Real

/-! ### Hermitian metrics and realizations in `L²` -/

section Hermitian

open scoped Distributions InnerProductSpace

variable [CompactSpace M] {G : M → Type*} [TopologicalSpace (TotalSpace V G)]
  [∀ x, NormedAddCommGroup (G x)] [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle V G]
  [VectorBundle ℝ V G] [VectorBundle ℂ V G] [ContMDiffVectorBundle ∞ V G 𝓘(ℝ, CoordinateSpace n)]
  {μ : Measure M} {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯}

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V G 𝓘(ℝ, CoordinateSpace n)] in
/-- For the real parts `Re ⟪·, ·⟫_ℂ` of the Hermitian metrics, an operator that is formally
self-adjoint and positive for the Hermitian metrics is formally self-adjoint and positive. -/
private theorem isFormalAdjoint_and_integral_inner_nonneg_of_forall_integral_inner_eq
    [IsFiniteMeasureOnCompacts μ]
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
    (hpos : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) :
    letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
    (P.restrictScalars ℝ).IsFormalAdjoint (P.restrictScalars ℝ) μ ∧
      ∀ s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯, 0 ≤ ∫ x, ⟪P s x, s x⟫ ∂μ := by
  refine ⟨(LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hG hG).2 hPP, fun s ↦ ?_⟩
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
  -- The integral of the real parts is the real part of the integral of the Hermitian pairings.
  rw [← ContMDiffSection.re_integral_complexInnerSection
    (Or.inl (ContMDiffSection.isClosed_tsupport (P s)).isCompact)]
  simpa [complexInnerSection_apply] using hpos s

/-- **A positive formally self-adjoint operator has positive principal symbols, for Hermitian
metrics.** Let `μ` be a measure on the compact manifold `M`, finite on compact sets, with a smooth
positive density, and `G` a bundle whose Hermitian metric has smooth real part. If
`P : Γ(G) → Γ(G)` is formally self-adjoint for the Hermitian metric,
`∫ ⟪P u, v⟫_ℂ dμ = ∫ ⟪u, P v⟫_ℂ dμ`, and positive, `0 ≤ Re ∫ ⟪P u, u⟫_ℂ dμ`, for all smooth sections
`u` and `v`, then at every covector `ξ ∈ T*ₓM` its principal symbol `σ_m(P)(x, ξ)` is a positive
endomorphism of the complex inner product space `G_x`. -/
theorem isPositive_sectionClassicalPrincipalSymbol_of_forall_integral_inner_eq
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
    (hpos : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (sectionClassicalPrincipalSymbol m P x ξ).IsPositive := by
  obtain ⟨hPP', hpos'⟩ :=
    isFormalAdjoint_and_integral_inner_nonneg_of_forall_integral_inner_eq hG hPP hpos
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G := hG
  -- The principal symbol is positive for the real parts of the Hermitian metrics, and hence for
  -- the Hermitian metrics, which these real parts determine.
  have h := isPositive_sectionClassicalPrincipalSymbol_of_isFormalAdjoint (m := m) hμ
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I) hPP' isOpen_univ
    (fun s _ _ ↦ hpos' s) (mem_univ x) ξ
  refine ⟨fun v w ↦ ?_, fun v ↦ ?_⟩
  · simpa using extendRCLike_innerₗ_apply_eq_of_isSymmetric h.isSymmetric v w
  · simpa [real_inner_eq_re_inner ℂ] using h.re_inner_nonneg_left v

namespace IsSectionClassicalElliptic

/-- **A positive formally self-adjoint elliptic operator for a Hermitian metric has positive
definite principal symbols.** Let `M` be compact, `μ` a measure on `M`, finite on compact sets, with
a smooth positive density, and let the fibres of `G` carry Hermitian inner products whose real parts
`Re ⟪·, ·⟫_ℂ` (`InnerProductSpace.rclikeToReal`) are a smooth Riemannian metric. Let
`P : Γ(G) → Γ(G)` be an elliptic operator of order `m`, formally self-adjoint for the Hermitian
metric, `∫ ⟪P u, v⟫_ℂ dμ = ∫ ⟪u, P v⟫_ℂ dμ`, with `0 ≤ re ∫ ⟪P u, u⟫_ℂ dμ` for every smooth
section `u`. Then `re ⟪σ_m(P)(x, ξ) v, v⟫_ℂ > 0` at every point `x`, every nonzero covector
`ξ ∈ T*ₓM` and every nonzero `v ∈ G_x`. The principal symbol is moreover Hermitian
(`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_forall_integral_inner_eq`), so
`⟪σ_m(P)(x, ξ) v, v⟫_ℂ` is real. -/
theorem re_inner_sectionClassicalPrincipalSymbol_pos
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hPe : IsSectionClassicalElliptic m P)
    (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ)
    (hpos : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {v : G x} (hv : v ≠ 0) :
    0 < RCLike.re ⟪sectionClassicalPrincipalSymbol m P x ξ v, v⟫_ℂ :=
  -- The principal symbol is positive, and injective at `ξ`.
  (isPositive_sectionClassicalPrincipalSymbol_of_forall_integral_inner_eq hμ hG hPP hpos x
    ξ).re_inner_pos_left_of_apply_ne_zero <|
      (isSectionClassicalElliptic_iff.1 hPe x).sectionClassicalPrincipalSymbol_apply_ne_zero hξ hv

end IsSectionClassicalElliptic

variable [SecondCountableTopology M] [IsFiniteMeasure μ] [ContinuousFiberNorm V G]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V G)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V} {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}

/-- **A positive realization has positive principal symbols.** Let `μ` be a finite measure on the
compact manifold `M` with a smooth positive density, `G` a bundle whose Hermitian metric has smooth
real part, and `P : Γ(G) → Γ(G)` a classical pseudodifferential operator of order `m ≥ 0`. If its
realization `A` in `L²(G, μ)` with domain `H^m(M; G)` is symmetric with a nonnegative quadratic
form, `⟪A f, g⟫ = ⟪f, A g⟫` and `0 ≤ Re ⟪A f, f⟫` on the domain, for instance a self-adjoint
nonnegative realization, then at every covector `ξ ∈ T*ₓM` the principal symbol `σ_m(P)(x, ξ)` is a
positive endomorphism of the complex inner product space `G_x`. -/
theorem isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hm : 0 ≤ m) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hA : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).IsFormalAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
    (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm u, (u : LpSection ℂ V G 2 μ)⟫_ℂ)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (sectionClassicalPrincipalSymbol m P x ξ).IsPositive := by
  refine isPositive_sectionClassicalPrincipalSymbol_of_forall_integral_inner_eq hμ hG
    (integral_inner_eq_of_isFormalAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he
      ψ t ρ hρ b hψ hρψ hm hP hP hA) (fun u ↦ ?_) x ξ
  -- `∫ ⟪P u, u⟫_ℂ dμ` is the quadratic form of the realization at the class of `u`.
  have h := hpos ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t
    ρ hρ b hψ hρψ P hm u⟩
  rwa [sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hP,
    ContMDiffSection.inner_toLp] at h

namespace IsSectionClassicalElliptic

/-- **A positive realization has positive definite principal symbols.** On a compact manifold
with a finite measure `μ` of smooth positive density, let the fibres of `G` carry Hermitian inner
products whose real parts are a smooth Riemannian metric, and let `P : Γ(G) → Γ(G)` be an elliptic
classical pseudodifferential operator of order `m ≥ 0` whose realization `A` in `L²(G, μ)` with
domain `H^m(M; G)` (`TauCeti.sectionChartSobolevRealization`) is symmetric and satisfies
`0 ≤ re ⟪A u, u⟫` on its domain; for instance `A` self-adjoint and nonnegative. Then
`re ⟪σ_m(P)(x, ξ) v, v⟫_ℂ > 0` at every point `x`, every nonzero covector `ξ ∈ T*ₓM` and every
nonzero `v ∈ G_x`. The principal symbol is moreover Hermitian: `P` is formally self-adjoint
(`TauCeti.integral_inner_eq_of_isFormalAdjoint_sectionChartSobolevRealization`), so
`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_forall_integral_inner_eq` applies. -/
theorem re_inner_sectionClassicalPrincipalSymbol_pos_of_sectionChartSobolevRealization
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    {hm : 0 ≤ m}
    (hA : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).IsFormalAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm))
    (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
        hm u, (u : LpSection ℂ V G 2 μ)⟫_ℂ)
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {v : G x}
    (hv : v ≠ 0) :
    0 < RCLike.re ⟪sectionClassicalPrincipalSymbol m P x ξ v, v⟫_ℂ :=
  -- The principal symbol is positive, and injective at `ξ`.
  (isPositive_sectionClassicalPrincipalSymbol_of_sectionChartSobolevRealization hμ hG hm hP hA hpos
    x ξ).re_inner_pos_left_of_apply_ne_zero <|
      (isSectionClassicalElliptic_iff.1 hPe x).sectionClassicalPrincipalSymbol_apply_ne_zero hξ hv

end IsSectionClassicalElliptic

end Hermitian

end TauCeti
