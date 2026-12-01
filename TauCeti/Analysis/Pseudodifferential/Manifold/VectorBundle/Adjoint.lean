/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
import TauCeti.Analysis.InnerProductSpace.Complex
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# Formal adjoints of pseudodifferential operators between vector bundles

Let `M` be a manifold modelled on `ℝⁿ`, let `E` and `F` be smooth complex vector bundles of finite
rank over `M` and let `μ` be a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`). The fibres carry smooth real inner products that are
invariant under multiplication by `i`; these are exactly the real parts of Hermitian metrics
`⟪v, w⟫_ℂ = ⟪v, w⟫ - i ⟪v, i w⟫` (`TauCeti.extendRCLike_innerₗ_apply`). An operator
`Q : Γ(F) → Γ(E)` is a formal adjoint of `P : Γ(E) → Γ(F)` when `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`
for compactly supported smooth sections (`LinearMap.IsFormalAdjoint`, for the real inner
products). For complex-linear `P` and `Q` this is the same as the identity for the Hermitian
metrics, since the imaginary part of `⟪v, w⟫_ℂ` is `-⟪v, i w⟫`.

This file shows that a properly supported formal adjoint of a classical pseudodifferential
operator `P` of order `m` from `E` to `F` (`TauCeti.sectionClassicalPseudodifferentialOperators`)
is a classical pseudodifferential operator of order `m` from `F` to `E`
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`). This is the bundle
form of the scalar theorem
`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_integral_inner_eq`, to which it is
reduced. As there, proper support of `Q` is a hypothesis: the adjoint identity only involves the
values of `Q` on compactly supported sections.

Its principal symbol is the adjoint of that of `P`: for every covector `ξ ∈ T*ₓM`,
`⟪σ_m(P)(x, ξ) u, w⟫ = ⟪u, σ_m(Q)(x, ξ) w⟫` for `u ∈ E_x` and `w ∈ F_x`
(`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`). This is the bundle form
of the scalar `TauCeti.classicalPrincipalSymbol_eq_conj_of_forall_integral_inner_eq`, where the
adjoint of a complex number is its conjugate. Consequently `Q` is elliptic exactly where `P` is,
and a formally self-adjoint operator has symmetric principal symbols.

On a compact manifold of positive dimension, with `μ` finite, every classical pseudodifferential
operator `P` of order `m` from `E` to `F` has a formal adjoint, a classical pseudodifferential
operator of order `m` from `F` to `E`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`), which is
elliptic when `P` is
(`TauCeti.IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_isFormalAdjoint`). This is
the bundle form of the scalar
`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_inner_eq`.
In the Fredholm theory of an elliptic operator between bundles over a compact manifold, the kernel
of this adjoint describes the cokernel of the operator.

## The argument

An entry `f ↦ χ ℓ(t' (Q (f ψ t⁻¹ w)))` of `Q` (`TauCeti.sectionEntry`) is read on functions `f`
supported in a compact set `K`, on which `ψ t⁻¹ w` may be replaced by a compactly supported
section `σ` (`IsCompact.exists_isCompact_tsupport_forall_smul_eq`). The values `y = Q (f σ) x`
then lie over a compact set `K'`. Take finitely many compactly supported sections `sᵢ` of `E`
forming a Parseval frame of every fibre over `K'` (`IsCompact.exists_sum_inner_smul_apply_eq`), so
that `y = ½ ∑ᵢ ⟪sᵢ(x), y⟫_ℂ sᵢ(x)` (`TauCeti.sum_extendRCLike_innerₗ_smul_eq`). Applying the
complex-linear functional `ℓ ∘ t'ₓ`, the entry is a sum of smooth multiples of the operators
`f ↦ ⟪s, Q (f σ)⟫_ℂ` for the compactly supported sections `s = sᵢ`
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_cutoffFrameCoeff_eq_sum`).

Each of these is a properly supported formal adjoint, for `μ`, of the scalar operator
`g ↦ ⟪σ, P (g s)⟫_ℂ`: the Hermitian metrics are conjugate-linear in the first argument and
Hermitian (`TauCeti.extendRCLike_innerₗ_smul_left`, `TauCeti.conj_extendRCLike_innerₗ`), which
turns the scalar adjoint identity into the adjoint identity of `P` and `Q` for the sections `g s`
and `f σ` with the complex pairings
(`LinearMap.IsFormalAdjoint.integral_complexInnerSection_eq`). Over the support of `σ`, the
pairing with `σ` is a sum of cut-off frame coefficients with smooth coefficients, so
`g ↦ ⟪σ, P (g s)⟫_ℂ` is a classical pseudodifferential operator of order `m` by
`TauCeti.cutoffFrameCoeff_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`.
The scalar theorem then applies.

For the principal symbols, extend `u ∈ E_x` and `w ∈ F_x` to compactly supported sections `s` and
`σ`. Near `x` the pairing with `σ` is a combination of the frame coefficients of a trivialization
of `F` at `x`, so the principal symbol of `f ↦ ⟪σ, P (f s)⟫_ℂ` at `ξ` is
`⟪σ(x), σ_m(P)(x, ξ) s(x)⟫_ℂ`, by
`TauCeti.classicalPrincipalSymbol_cutoffFrameCoeff_comp_comp_toSpanSingleton`; likewise that of
`g ↦ ⟪s, Q (g σ)⟫_ℂ` is `⟪s(x), σ_m(Q)(x, ξ) σ(x)⟫_ℂ`. These two scalar operators are formal
adjoints of each other, so their principal symbols are complex conjugate, and taking real parts
gives the identity for the fibre inner products.

For the existence of formal adjoints on a compact manifold, take finite Parseval frames `(s k)` of
`E` and `(σ l)` of `F` (`TauCeti.exists_sum_extendRCLike_innerₗ_smul_eq`), with
`y = ∑ₖ ⟪s k x, y⟫_ℂ • s k x` on every fibre of `E`, and likewise for `F`. Expanding `u` and `v` in
them, `⟪P u, v⟫` is the sum over `k` and `l` of the real parts of the scalar pairings of
`Aₗₖ ⟪s k, u⟫_ℂ` with `⟪σ l, v⟫_ℂ`, for the scalar classical pseudodifferential operators
`Aₗₖ f = ⟪σ l, P (f • s k)⟫_ℂ` of order `m`. With formal adjoints `Bₗₖ` of the `Aₗₖ`
(`TauCeti.exists_mem_classicalPseudodifferentialOperators_forall_integral_inner_eq`), the operator

`Q v = ∑ₖ ∑ₗ Bₗₖ ⟪σ l, v⟫_ℂ • s k`

is a formal adjoint of `P`. It is properly supported, as is every operator on a compact manifold,
so it is a classical pseudodifferential operator of order `m` by the first part of this file.

## Main results

* `TauCeti.complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`,
  `TauCeti.classicalPrincipalSymbol_complexInnerSection_comp_comp_toSpanSingleton`: reading `P`
  along a section `s` and pairing with a compactly supported section `σ` gives the scalar classical
  pseudodifferential operator `f ↦ ⟪σ, P (f s)⟫_ℂ` of order `m`, with principal symbol
  `⟪σ(x), σ_m(P)(x, ξ) s(x)⟫_ℂ`.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`: a properly
  supported formal adjoint of a classical pseudodifferential operator of order `m` between vector
  bundles is a classical pseudodifferential operator of order `m`.
* `TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`,
  `TauCeti.restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint`: its
  principal symbol is the adjoint of the principal symbol of `P`.
* `TauCeti.isSymmetric_sectionClassicalPrincipalSymbol_of_isFormalAdjoint`: a formally
  self-adjoint operator has symmetric principal symbols.
* `TauCeti.isSectionClassicalEllipticAt_iff_of_isFormalAdjoint`,
  `TauCeti.isSectionClassicalElliptic_iff_of_isFormalAdjoint`: the formal adjoint is elliptic
  exactly where `P` is.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq`,
  `TauCeti.isSectionClassicalElliptic_iff_of_forall_integral_inner_eq`: the same on a compact
  manifold for bundles with Hermitian metrics and a formal adjoint for them.
* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`: on a compact
  manifold of positive dimension, every classical pseudodifferential operator between bundles has a
  formal adjoint, which is a classical pseudodifferential operator of the same order.
* `TauCeti.IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_isFormalAdjoint`: the
  formal adjoint of an elliptic operator is elliptic.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Theorem 18.1.7
  (adjoints on `ℝⁿ`) and §18.1 after Definition 18.1.20 (operators between sections of vector
  bundles).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, (2.3) and §8.
-/

public section

noncomputable section

open Bundle Set MeasureTheory TauCeti
open ContMDiffSection (complexInnerSection complexInnerSection_apply)
open scoped ComplexConjugate ContDiff Manifold RealInnerProductSpace Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]

/-! ### Formal adjoints -/

section Adjoint

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- Reading `P` along a section `s` of `E` and pairing the result with a compactly supported section
`σ` of `F`, `f ↦ ⟪σ, P (f · s)⟫_ℂ`, gives a classical pseudodifferential operator of order `m`. -/
theorem complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hσ : IsCompact σ.tsupport) :
    complexInnerSection σ ∘ₗ P ∘ₗ (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ ∈
      classicalPseudodifferentialOperators m :=
  comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators_of_apply_eq hP s
    (complexInnerSection_apply σ) hσ fun x hx ↦ LinearMap.ext fun v ↦ by
      simp [Module.Dual.extendRCLike_apply, σ.eq_zero_of_notMem_tsupport hx]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- Pairing with compactly supported sections turns the formal adjoint identity of `P` and `Q` into
a scalar one: `g ↦ ⟪s, Q (g · σ)⟫_ℂ` is a formal adjoint of `f ↦ ⟪σ, P (f · s)⟫_ℂ`, for the complex
inner product of `ℂ` and `μ`. -/
private theorem integral_inner_complexInnerSection_comp_comp_toSpanSingleton_eq
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} (hs : IsCompact s.tsupport)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hσ : IsCompact σ.tsupport)
    (u v : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∫ x, inner ℂ ((complexInnerSection σ ∘ₗ P ∘ₗ
        (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) u x) (v x) ∂μ =
      ∫ x, inner ℂ (u x) ((complexInnerSection s ∘ₗ Q ∘ₗ
        (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ) v x) ∂μ := by
  -- Pointwise, the two integrands are the complex pairings of
  -- `LinearMap.IsFormalAdjoint.integral_complexInnerSection_eq`.
  have h₁ (x : M) : inner ℂ (complexInnerSection σ (P (u • s)) x) (v x) =
      complexInnerSection (P (u • s)) (v • σ) x := by
    rw [complexInnerSection_apply, complexInnerSection_apply, RCLike.inner_apply',
      conj_extendRCLike_innerₗ (hF x), ContMDiffSection.smul_apply_of_normedAlgebra,
      (Module.Dual.extendRCLike (innerₗ _ (P (u • s) x))).map_smul, smul_eq_mul, mul_comm]
  have h₂ (x : M) : inner ℂ (u x) (complexInnerSection s (Q (v • σ)) x) =
      complexInnerSection (u • s) (Q (v • σ)) x := by
    rw [complexInnerSection_apply, complexInnerSection_apply, RCLike.inner_apply',
      ContMDiffSection.smul_apply_of_normedAlgebra, extendRCLike_innerₗ_smul_left (hE x)]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, h₁, h₂]
  exact hPQ.integral_complexInnerSection_eq
    (ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra u hs)
    (ContMDiffSection.isCompact_tsupport_smul_function_of_normedAlgebra v hσ)

/-- Reading `Q` along a compactly supported section `σ` of `F` and pairing the result with a
compactly supported section `s` of `E`, `f ↦ ⟪s, Q (f · σ)⟫_ℂ`, gives a classical
pseudodifferential operator of order `m`: it is a properly supported formal adjoint of the
operator `g ↦ ⟪σ, P (g · s)⟫_ℂ` of
`TauCeti.complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`. -/
private theorem complexInnerSection_comp_comp_toSpanSingleton_mem_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ)
    {s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} (hs : IsCompact s.tsupport)
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hσ : IsCompact σ.tsupport) :
    complexInnerSection s ∘ₗ Q ∘ₗ
      (LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∈
        classicalPseudodifferentialOperators m :=
  mem_classicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ
    (complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators hP s
      hσ)
    (hQ.comp_comp_toSpanSingleton (fun r x h ↦ by simp [h]) σ) fun u v _ _ ↦
      integral_inner_complexInnerSection_comp_comp_toSpanSingleton_eq hE hF hPQ hs hσ u v

/-- **Formal adjoints of pseudodifferential operators between vector bundles.** Let `E` and `F` be
smooth complex vector bundles of finite rank over a manifold `M` modelled on `ℝⁿ`, whose fibres
carry smooth real inner products invariant under multiplication by `i`, the real parts of
Hermitian metrics, and let `μ` be a measure on `M`, finite on compact sets, with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`). If `P : Γ(E) → Γ(F)` is a classical
pseudodifferential operator of order `m` and `Q : Γ(F) → Γ(E)` is a properly supported formal
adjoint of `P` for these inner products and `μ` (`LinearMap.IsFormalAdjoint`), then `Q` is a
classical pseudodifferential operator of order `m`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    Q ∈ sectionClassicalPseudodifferentialOperators m := by
  refine mem_sectionClassicalPseudodifferentialOperators_of_forall_cutoffFrameCoeff_eq_sum hQ
    fun σ hσ K' hK' t' _ χ hχ ℓ ↦ ?_
  -- The compact set `K'` has a finite Parseval frame `(s i)` of compactly supported sections
  -- (`IsCompact.exists_sum_inner_smul_apply_eq`). Expanding `y` in it, `χ λ(y)` for `λ = ℓ ∘ t'ₓ`
  -- is a sum of multiples of the pairings of `y` with the sections `s i`, each of which, read
  -- along `σ`, is a pseudodifferential operator of order `m`.
  obtain ⟨N, s, hs, hpars⟩ := hK'.exists_sum_inner_smul_apply_eq
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  refine ⟨N, fun i ↦ (2⁻¹ : ℂ) • t'.cutoffFrameCoeff χ hχ ℓ (s i),
    fun i ↦ complexInnerSection (s i), fun i ↦
      complexInnerSection_comp_comp_toSpanSingleton_mem_of_isFormalAdjoint hμ hE hF hP hQ hPQ
        (hs i) hσ,
    fun i y x hy ↦ by simp [hy], fun y x hx ↦ ?_⟩
  have h := sum_extendRCLike_innerₗ_smul_eq (hpars x hx) (y x)
  simp only [complexInnerSection_apply, ContMDiffMap.complex_smul_apply,
    Trivialization.cutoffFrameCoeff_apply, Complex.real_smul]
  generalize y x = z at h ⊢
  replace h := congrArg (fun z ↦ ℓ (t'.continuousLinearMapAt ℂ x z)) h
  simp only [map_sum, map_smul, smul_eq_mul] at h
  calc (χ x : ℂ) * ℓ (t'.continuousLinearMapAt ℂ x z)
      = 2⁻¹ * χ x * (2 * ℓ (t'.continuousLinearMapAt ℂ x z)) := by ring
    _ = _ := by
      rw [← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ### The principal symbol of a formal adjoint -/

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E] in
/-- The principal symbol at `ξ ∈ T*ₓM` of `f ↦ ⟪σ, P (f · s)⟫_ℂ`
(`TauCeti.complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`)
is `⟪σ(x), σ_m(P)(x, ξ) s(x)⟫_ℂ`. -/
theorem classicalPrincipalSymbol_complexInnerSection_comp_comp_toSpanSingleton
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hσ : IsCompact σ.tsupport) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    classicalPrincipalSymbol m (complexInnerSection σ ∘ₗ P ∘ₗ
        (LinearMap.toSpanSingleton _ _ s).restrictScalars ℂ) x ξ =
      Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (σ x))
        (sectionClassicalPrincipalSymbol m P x ξ (s x)) :=
  classicalPrincipalSymbol_comp_comp_toSpanSingleton_of_apply_eq hP s
    (complexInnerSection_apply σ) hσ (fun y hy ↦ LinearMap.ext fun v ↦ by
      simp [Module.Dual.extendRCLike_apply, σ.eq_zero_of_notMem_tsupport hy]) x ξ

/-- **The principal symbol of a formal adjoint is the adjoint of the principal symbol.** Under the
hypotheses of `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`, if `Q`
is a properly supported formal adjoint of the classical pseudodifferential operator `P` of order
`m`, then at every covector `ξ ∈ T*ₓM` the principal symbol `σ_m(Q)(x, ξ) : F_x → E_x` is the
adjoint of `σ_m(P)(x, ξ) : E_x → F_x` for the inner products of the fibres:
`⟪σ_m(P)(x, ξ) u, w⟫ = ⟪u, σ_m(Q)(x, ξ) w⟫`. -/
theorem inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : E x) (w : F x) :
    ⟪sectionClassicalPrincipalSymbol m P x ξ u, w⟫ =
      ⟪u, sectionClassicalPrincipalSymbol m Q x ξ w⟫ := by
  -- Extend `u` and `w` to compactly supported sections `s` and `σ`.
  obtain ⟨s, rfl, hs, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := V) (n := ∞) x u Filter.univ_mem
  obtain ⟨σ, rfl, hσ, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := 𝓘(ℝ, CoordinateSpace n)) (F := W) (n := ∞) x w Filter.univ_mem
  -- The scalar operators `f ↦ ⟪σ, P (f s)⟫_ℂ` and `g ↦ ⟪s, Q (g σ)⟫_ℂ` are formal adjoints of each
  -- other, so their principal symbols at `ξ` are complex conjugate.
  have h := classicalPrincipalSymbol_eq_conj_of_forall_integral_inner_eq hμ
    (complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators hP s
      hσ)
    (hQ.comp_comp_toSpanSingleton (fun r y h ↦ by simp [h]) σ)
    (fun u v _ _ ↦ integral_inner_complexInnerSection_comp_comp_toSpanSingleton_eq hE hF hPQ hs hσ
      u v) x ξ
  rw [classicalPrincipalSymbol_complexInnerSection_comp_comp_toSpanSingleton
      (mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP hQ hPQ) σ hs,
    classicalPrincipalSymbol_complexInnerSection_comp_comp_toSpanSingleton hP s hσ,
    conj_extendRCLike_innerₗ (hF x)] at h
  -- The real inner products are the real parts of the complex pairings.
  simpa [extendRCLike_innerₗ_apply] using (congrArg Complex.re h).symm

/-- **The principal symbol of a formal adjoint is the adjoint of the principal symbol**, as an
equation of real-linear maps between the fibres. Under the hypotheses of
`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`, at every covector
`ξ ∈ T*ₓM` the principal symbol `σ_m(Q)(x, ξ) : F_x → E_x` is the adjoint
`LinearMap.adjoint` of `σ_m(P)(x, ξ) : E_x → F_x` for the inner products of the fibres. -/
theorem restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) (x : M)
    [FiniteDimensional ℝ (E x)] [FiniteDimensional ℝ (F x)]
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    (sectionClassicalPrincipalSymbol m Q x ξ).restrictScalars ℝ =
      ((sectionClassicalPrincipalSymbol m P x ξ).restrictScalars ℝ).adjoint :=
  (LinearMap.eq_adjoint_iff _ _).2 fun w u ↦ by
    simpa [real_inner_comm] using
      (inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint hμ hE hF hP hQ hPQ x ξ u w).symm

/-- **Formally self-adjoint operators have symmetric principal symbols.** If a classical
pseudodifferential operator `R : Γ(E) → Γ(E)` of order `m` is its own formal adjoint, for fibre
inner products invariant under multiplication by `i` and a measure `μ` with a smooth positive
density, then at every covector `ξ ∈ T*ₓM` its principal symbol `σ_m(R)(x, ξ)` is a symmetric
endomorphism of `E_x`. -/
theorem isSymmetric_sectionClassicalPrincipalSymbol_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hRR : (R.restrictScalars ℝ).IsFormalAdjoint (R.restrictScalars ℝ) μ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    ((sectionClassicalPrincipalSymbol m R x ξ).restrictScalars ℝ).IsSymmetric := fun u v ↦
  inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint hμ hE hE hR
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hR).1 hRR x ξ u v

/-- The formal adjoint of an operator elliptic at `x` is elliptic at `x`: a linear map between
fibres of finite dimension is bijective when its adjoint is. -/
private theorem IsSectionClassicalEllipticAt.of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) {x : M}
    (hPx : IsSectionClassicalEllipticAt m P x) : IsSectionClassicalEllipticAt m Q x := by
  refine isSectionClassicalEllipticAt_iff.2 fun ξ hξ ↦ ?_
  have hA := isSectionClassicalEllipticAt_iff.1 hPx ξ hξ
  have := VectorBundle.finiteDimensional ℂ V E x
  have := VectorBundle.finiteDimensional ℂ W F x
  -- `σ_m(Q)(x, ξ)` is injective because `σ_m(P)(x, ξ)` is surjective, and the fibres have the
  -- same dimension because `σ_m(P)(x, ξ)` is bijective.
  have hinj : Function.Injective (sectionClassicalPrincipalSymbol m Q x ξ) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
    obtain ⟨u, rfl⟩ := hA.2 w
    have h := inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint hμ hE hF hP hQ hPQ x ξ u
      (sectionClassicalPrincipalSymbol m P x ξ u)
    rwa [hw, inner_zero_right, inner_self_eq_zero] at h
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.ofBijective _ hA).finrank_eq.symm).1 hinj⟩

/-- **The formal adjoint of an elliptic operator is elliptic.** Under the hypotheses of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`, the formal adjoint
`Q` of `P` is elliptic at `x` exactly when `P` is, since its principal symbol is the adjoint of
that of `P` (`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`). -/
theorem isSectionClassicalEllipticAt_iff_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) (x : M) :
    IsSectionClassicalEllipticAt m Q x ↔ IsSectionClassicalEllipticAt m P x :=
  ⟨IsSectionClassicalEllipticAt.of_isFormalAdjoint hμ hF hE
      (mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP hQ hPQ)
      (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 hPQ.symm,
    IsSectionClassicalEllipticAt.of_isFormalAdjoint hμ hE hF hP hQ hPQ⟩

/-- **The formal adjoint of an elliptic operator is elliptic.** Under the hypotheses of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`, the formal adjoint
`Q` of `P` is elliptic exactly when `P` is. -/
theorem isSectionClassicalElliptic_iff_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    IsSectionClassicalElliptic m Q ↔ IsSectionClassicalElliptic m P := by
  simp only [isSectionClassicalElliptic_iff,
    isSectionClassicalEllipticAt_iff_of_isFormalAdjoint hμ hE hF hP hQ hPQ]

/-! ### Existence of formal adjoints on a compact manifold -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- In finite Parseval frames `(s k)` of `E` and `(σ l)` of `F`, the pointwise pairing `⟪P u, v⟫`
is the sum over `k` and `l` of the real parts of the scalar pairings of
`⟪σ l, P (⟪s k, u⟫_ℂ • s k)⟫_ℂ` with `⟪σ l, v⟫_ℂ`. -/
private theorem inner_apply_eq_sum_sum_re_inner {K L : ℕ}
    {s : Fin K → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hs : ∀ x (y : E x), ∑ k, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (s k x)) y • s k x = y)
    {σ : Fin L → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hσ : ∀ x (y : F x), ∑ l, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (σ l x)) y • σ l x = y)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (x : M) :
    ⟪P u x, v x⟫ = ∑ k, ∑ l, (inner ℂ ((complexInnerSection (σ l) ∘ₗ P ∘ₗ
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        (s k)).restrictScalars ℂ) (complexInnerSection (s k) u) x)
          (complexInnerSection (σ l) v x)).re := by
  have hPu (l : Fin L) : Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (σ l x)) (P u x) =
      ∑ k, complexInnerSection (σ l) (P (complexInnerSection (s k) u • s k)) x := by
    conv_lhs => rw [← ContMDiffSection.sum_complexInnerSection_smul_eq hs u]
    simp only [map_sum, ContMDiffSection.coe_sum, Finset.sum_apply, complexInnerSection_apply]
  rw [← re_extendRCLike_innerₗ, ← hσ x (v x), map_sum, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← conj_extendRCLike_innerₗ (hF x) (σ l x) (P u x), hPu, map_sum,
    Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [RCLike.inner_apply', mul_comm, complexInnerSection_apply (σ l) v]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.toSpanSingleton_apply]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- For sections `s k` of `E`, `σ l` of `F` and operators `Bₗₖ` on complex-valued smooth
functions, the pointwise pairing of `u` with `∑ₖ ∑ₗ Bₗₖ ⟪σ l, v⟫_ℂ • s k` is the sum over `k` and
`l` of the real parts of the scalar pairings of `⟪s k, u⟫_ℂ` with `Bₗₖ ⟪σ l, v⟫_ℂ`. -/
private theorem inner_sum_sum_apply_eq_sum_sum_re_inner {K L : ℕ}
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (s : Fin K → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (σ : Fin L → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (B : Fin L → Fin K → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (x : M) :
    ⟪u x, (∑ k, ∑ l, (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
      (s k)).restrictScalars ℂ ∘ₗ B l k ∘ₗ complexInnerSection (σ l)) v x⟫ =
      ∑ k, ∑ l, (inner ℂ (complexInnerSection (s k) u x)
        (B l k (complexInnerSection (σ l) v) x)).re := by
  rw [← re_extendRCLike_innerₗ]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra, map_sum, map_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← conj_extendRCLike_innerₗ (hE x) (s k x) (u x), RCLike.inner_apply', mul_comm,
    complexInnerSection_apply]

/-- **Pseudodifferential operators between bundles on a compact manifold have formal adjoints.**
Let `E` and `F` be smooth complex vector bundles of finite rank over a compact manifold `M`
modelled on `ℝⁿ` with `n ≠ 0`, whose fibres carry smooth real inner products invariant under
multiplication by `i`, the real parts of Hermitian metrics, and let `μ` be a finite measure on `M`
with a smooth positive density (`TauCeti.HasSmoothPositiveDensity`). Every classical
pseudodifferential operator `P : Γ(E) → Γ(F)` of order `m` has a formal adjoint `Q : Γ(F) → Γ(E)`
for these inner products and `μ`,

`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`

for all smooth sections `u` of `E` and `v` of `F` (`LinearMap.IsFormalAdjoint`), which is a
classical pseudodifferential operator of order `m`. It is unique
(`LinearMap.IsFormalAdjoint.unique`), and its principal symbol is the adjoint of that of `P`
(`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`). -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint [CompactSpace M]
    [NeZero n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q ∈ sectionClassicalPseudodifferentialOperators m,
      (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ := by
  -- Parseval frames `(s k)` of `E` and `(σ l)` of `F`.
  obtain ⟨K, s, hs⟩ := exists_sum_extendRCLike_innerₗ_smul_eq (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := V) (V := E)
  obtain ⟨L, σ, hσ⟩ := exists_sum_extendRCLike_innerₗ_smul_eq (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := W) (V := F)
  -- The scalar operators `Aₗₖ f = ⟪σ l, P (f • s k)⟫_ℂ` and their formal adjoints `Bₗₖ`.
  choose B _ hAB using fun l k ↦
    exists_mem_classicalPseudodifferentialOperators_forall_integral_inner_eq hμ
      (complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators hP
        (s k) (ContMDiffSection.isClosed_tsupport (σ l)).isCompact)
  set Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
    ∑ k, ∑ l, (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
      (s k)).restrictScalars ℂ ∘ₗ B l k ∘ₗ complexInnerSection (σ l) with hQdef
  have hadj : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ := by
    refine LinearMap.isFormalAdjoint_iff.2 fun u v _ ↦ ?_
    -- Pointwise, both pairings are sums of scalar pairings of the frame coefficients, and the
    -- scalar pairings integrate to the same values because `Bₗₖ` is a formal adjoint of `Aₗₖ`.
    have hint (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
        Integrable (fun x ↦ inner ℂ (a x) (b x)) μ :=
      (a.contMDiff.continuous.inner b.contMDiff.continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hre (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
        ∫ x, (inner ℂ (a x) (b x)).re ∂μ = (∫ x, inner ℂ (a x) (b x) ∂μ).re := by
      simpa only [RCLike.re_to_complex] using integral_re (hint a b)
    have hint' (a b : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
        Integrable (fun x ↦ (inner ℂ (a x) (b x)).re) μ := by
      simpa only [RCLike.re_to_complex] using (hint a b).re
    simp only [LinearMap.restrictScalars_apply, inner_apply_eq_sum_sum_re_inner hs hσ hF,
      hQdef, inner_sum_sum_apply_eq_sum_sum_re_inner hE]
    rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint' _ _,
      integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint' _ _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint' _ _, integral_finsetSum _ fun l _ ↦ hint' _ _]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hre, hre, (hAB l k).1]
  exact ⟨Q, mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hadj, hadj⟩

/-- **The formal adjoint of an elliptic operator between bundles is elliptic.** Under the
hypotheses of `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`,
the formal adjoint of an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order
`m` is an elliptic classical pseudodifferential operator `Γ(F) → Γ(E)` of order `m`. -/
theorem IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_isFormalAdjoint
    [CompactSpace M] [NeZero n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ∃ Q ∈ sectionClassicalPseudodifferentialOperators m, IsSectionClassicalElliptic m Q ∧
      (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ := by
  obtain ⟨Q, hQ, hPQ⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint hμ hE hF hP
  exact ⟨Q, hQ, (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ).2 hPe, hPQ⟩

end Adjoint

/-! ### Formal adjoints for Hermitian metrics on a compact manifold -/

section Hermitian

open scoped InnerProductSpace

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {G : M → Type*} [TopologicalSpace (TotalSpace V G)] [∀ x, NormedAddCommGroup (G x)]
  [∀ x, InnerProductSpace ℂ (G x)] [FiberBundle V G] [VectorBundle ℝ V G] [VectorBundle ℂ V G]
  [ContMDiffVectorBundle ∞ V G 𝓘(ℝ, CoordinateSpace n)]
  {G' : M → Type*} [TopologicalSpace (TotalSpace W G')] [∀ x, NormedAddCommGroup (G' x)]
  [∀ x, InnerProductSpace ℂ (G' x)] [FiberBundle W G'] [VectorBundle ℝ W G'] [VectorBundle ℂ W G']
  [ContMDiffVectorBundle ∞ W G' 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, G'⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, G'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯}

/-- **Formal adjoints for Hermitian metrics.** Let `G` and `G'` be smooth complex vector bundles of
finite rank over a compact manifold `M` modelled on `ℝⁿ`, whose fibres carry Hermitian inner
products with smooth real parts `Re ⟪·, ·⟫_ℂ` (`InnerProductSpace.rclikeToReal`), and let `μ` be a
measure on `M`, finite on compact sets, with a smooth positive density. If
`P : Γ(G) → Γ(G')` is a classical pseudodifferential operator of order `m` and
`∫ ⟪P u, v⟫_ℂ dμ = ∫ ⟪u, Q v⟫_ℂ dμ` for all smooth sections `u` and `v`, then `Q` is a classical
pseudodifferential operator of order `m`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hG' : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    Q ∈ sectionClassicalPseudodifferentialOperators m := by
  have hPQ' := LinearMap.isFormalAdjoint_restrictScalars_of_forall_integral_inner_eq hG hG' hPQ
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G := hG
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G' := hG'
  -- Multiplication by `i` preserves the real parts of the Hermitian metrics.
  exact mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I)
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I) hP
    (IsSectionProperlySupported.of_compactSpace Q) hPQ'

/-- **The formal adjoint for Hermitian metrics of an elliptic operator is elliptic.** Under the
hypotheses of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq`, `Q` is
elliptic exactly when `P` is. -/
theorem isSectionClassicalElliptic_iff_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hG' : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    IsSectionClassicalElliptic m Q ↔ IsSectionClassicalElliptic m P := by
  have hPQ' := LinearMap.isFormalAdjoint_restrictScalars_of_forall_integral_inner_eq hG hG' hPQ
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G := hG
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G' := hG'
  exact isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I)
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I) hP
    (IsSectionProperlySupported.of_compactSpace Q) hPQ'

end Hermitian

end TauCeti
