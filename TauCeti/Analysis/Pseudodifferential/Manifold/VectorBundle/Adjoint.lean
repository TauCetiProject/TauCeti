/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Smoothing
public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.IntegralPairing
import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Complex
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame
import TauCeti.MeasureTheory.Function.LocallyIntegrable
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

On every σ-compact manifold of positive dimension, compact or not, with `μ` finite on compact
sets, every classical pseudodifferential operator `P` of order `m` from `E` to `F` has a formal
adjoint, a classical pseudodifferential operator of order `m` from `F` to `E`
(`TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`), which is
elliptic when `P` is
(`TauCeti.IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_isFormalAdjoint`). This is
the bundle form of the scalar
`exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_inner_eq`, in
the namespace `TauCeti`.
For properly supported operators the adjoint identity on pairs of compactly supported sections
already gives it whenever one of the two sections is compactly supported
(`TauCeti.isFormalAdjoint_of_forall_isCompact_integral_inner_eq`).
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

For the existence of formal adjoints, take a locally finite partition of unity `gᵢ` in charts,
with compact supports and real values, and split `P` into the pieces `u ↦ gᵢ P (gⱼ u)`. Over the
compact sets `supp gⱼ` and `supp gᵢ` take finite Parseval frames `(s k)` of `E` and `(σ l)` of `F`
by compactly supported sections (`IsCompact.exists_sum_extendRCLike_innerₗ_smul_eq`), with
`y = ∑ₖ ⟪s k x, y⟫_ℂ • s k x` on every fibre of `E` over `supp gⱼ`, and likewise for `F`.
Expanding `gⱼ u` and `gᵢ v` in them, `⟪P (gⱼ u), gᵢ v⟫` is the sum over `k` and `l` of the real
parts of the scalar pairings of `Aₗₖ ⟪s k, gⱼ u⟫_ℂ` with `⟪σ l, gᵢ v⟫_ℂ`, for the scalar classical
pseudodifferential operators `Aₗₖ f = ⟪σ l, P (f • s k)⟫_ℂ` of order `m`. With formal adjoints
`Bₗₖ` of the `Aₗₖ` on compactly supported functions
(`exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_inner_eq`,
in the namespace `TauCeti`), the operator

`v ↦ gⱼ ∑ₖ ∑ₗ Bₗₖ ⟪σ l, gᵢ v⟫_ℂ • s k`

is a formal adjoint of the piece, with output in `supp gⱼ` and only depending on `v` over
`supp gᵢ`. Proper support of `P` leaves only finitely many nonzero pieces near each compact set
(`IsSectionProperlySupported.locallyFinite_setOf_mem_union_and_smul_comp_comp_smul_ne_zero`), so the
locally finite sum `Q` of these formal adjoints is properly supported
(`TauCeti.isSectionProperlySupported_locallyFiniteSum`), and it is a classical pseudodifferential
operator of order `m` by the first part of this file. The construction is that of the transposes
of `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_isCompact_integral_eq`,
with the Hermitian metrics in place of the complex-bilinear pairings.

## Main results

* `TauCeti.complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators`,
  `TauCeti.classicalPrincipalSymbol_complexInnerSection_comp_comp_toSpanSingleton`: reading `P`
  along a section `s` and pairing with a compactly supported section `σ` gives the scalar classical
  pseudodifferential operator `f ↦ ⟪σ, P (f s)⟫_ℂ` of order `m`, with principal symbol
  `⟪σ(x), σ_m(P)(x, ξ) s(x)⟫_ℂ`.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`: a properly
  supported formal adjoint of a classical pseudodifferential operator of order `m` between vector
  bundles is a classical pseudodifferential operator of order `m`.
* `TauCeti.mem_sectionSmoothingPseudodifferentialOperators_of_isFormalAdjoint`: likewise for
  operators of order `-∞`.
* `TauCeti.inner_complexCutoffPullback_smul_apply`: real chart cutoffs move across the pairing of
  sections.
* `TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`,
  `TauCeti.restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint`: its
  principal symbol is the adjoint of the principal symbol of `P`.
* `TauCeti.isSymmetric_sectionClassicalPrincipalSymbol_of_isFormalAdjoint`: a formally
  self-adjoint operator has symmetric principal symbols.
* `TauCeti.bijective_sectionClassicalPrincipalSymbol_iff_of_isFormalAdjoint`,
  `TauCeti.isSectionClassicalEllipticAt_iff_of_isFormalAdjoint`,
  `TauCeti.isSectionClassicalElliptic_iff_of_isFormalAdjoint`: the principal symbol of the formal
  adjoint is bijective exactly where that of `P` is, so the formal adjoint is elliptic exactly
  where `P` is.
* `TauCeti.mem_and_isSectionClassicalElliptic_of_isFormalAdjoint`: on a compact manifold, the
  formal adjoint of an elliptic classical pseudodifferential operator of order `m` is an elliptic
  classical pseudodifferential operator of order `m`.
* `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq`,
  `TauCeti.isSectionClassicalElliptic_iff_of_forall_integral_inner_eq`,
  `TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_forall_integral_inner_eq`: the same on a
  compact manifold for bundles with Hermitian metrics and a formal adjoint for them; the principal
  symbol of the formal adjoint is then the Hermitian adjoint of that of `P`.
* `TauCeti.isFormalAdjoint_of_forall_isCompact_integral_inner_eq`: for properly supported
  operators, the adjoint identity on compactly supported sections makes them formal adjoints.
* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`: on a
  σ-compact manifold of positive dimension, every classical pseudodifferential operator between
  bundles has a formal adjoint, which is a classical pseudodifferential operator of the same order.
* `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq`: the
  same on a compact manifold of any dimension for bundles with Hermitian metrics; in dimension `0`
  the manifold is finite and the adjoint comes from linear algebra.
* `TauCeti.IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_forall_integral_inner_eq`:
  the formal adjoint of an elliptic operator for Hermitian metrics is elliptic.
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
open scoped ComplexConjugate ContDiff Distributions Manifold RealInnerProductSpace Topology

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

/-! ### Real cutoffs and the pairing of sections -/

section Cutoff

variable [T2Space M]

/-- A real cutoff read on `M` through a chart moves across the pairing of sections of a bundle
whose fibres carry real inner products. This is `TauCeti.inner_mul_complexCutoffPullback_apply`
for sections of a bundle. -/
theorem inner_complexCutoffPullback_smul_apply {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (χ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (s σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M) :
    ⟪(e.complexCutoffPullback he χ 1 • s) x, σ x⟫ =
      ⟪s x, (e.complexCutoffPullback he χ 1 • σ) x⟫ := by
  simp only [ContMDiffSection.smul_apply_of_normedAlgebra,
    OpenPartialHomeomorph.complexCutoffPullback_one_apply,
    ← Complex.coe_algebraMap, algebraMap_smul, real_inner_smul_left, real_inner_smul_right]

end Cutoff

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

/-- **Formal adjoints of operators of order `-∞` between bundles have order `-∞`.** Let `E` and
`F` be smooth complex vector bundles whose fibres carry smooth real inner products invariant under
multiplication by `i`, and let `μ` be a measure on `M`, finite on compact sets, with a smooth
positive density. A properly supported formal adjoint `Q : Γ(F) → Γ(E)` of an operator
`P : Γ(E) → Γ(F)` of order `-∞` has order `-∞`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    Q ∈ sectionSmoothingPseudodifferentialOperators :=
  mem_sectionSmoothingPseudodifferentialOperators_iff.2 fun m ↦
    mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m
        hP) hQ hPQ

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

/-- Where the principal symbol of `P` is bijective, so is that of its formal adjoint: a linear map
between fibres of finite dimension is bijective when its adjoint is. -/
private theorem bijective_sectionClassicalPrincipalSymbol_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}
    (hA : Function.Bijective (sectionClassicalPrincipalSymbol m P x ξ)) :
    Function.Bijective (sectionClassicalPrincipalSymbol m Q x ξ) := by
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

/-- **The principal symbol of a formal adjoint is bijective where that of `P` is.** Under the
hypotheses of `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`, at every
covector `ξ ∈ T*ₓM` the principal symbol `σ_m(Q)(x, ξ)` of the formal adjoint `Q` is bijective
exactly when `σ_m(P)(x, ξ)` is, since it is its adjoint
(`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`). -/
theorem bijective_sectionClassicalPrincipalSymbol_iff_of_isFormalAdjoint
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hQ : IsSectionProperlySupported Q)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    Function.Bijective (sectionClassicalPrincipalSymbol m Q x ξ) ↔
      Function.Bijective (sectionClassicalPrincipalSymbol m P x ξ) :=
  ⟨bijective_sectionClassicalPrincipalSymbol_of_isFormalAdjoint hμ hF hE
      (mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP hQ hPQ)
      (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 hPQ.symm,
    bijective_sectionClassicalPrincipalSymbol_of_isFormalAdjoint hμ hE hF hP hQ hPQ⟩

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
    IsSectionClassicalEllipticAt m Q x ↔ IsSectionClassicalEllipticAt m P x := by
  simp only [isSectionClassicalEllipticAt_iff,
    bijective_sectionClassicalPrincipalSymbol_iff_of_isFormalAdjoint hμ hE hF hP hQ hPQ x]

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

/-- **The formal adjoint of an elliptic operator on a compact manifold.** Under the hypotheses of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint` on a compact
manifold, where every operator is properly supported, the formal adjoint `Q` of an elliptic
classical pseudodifferential operator `P` of order `m` is an elliptic classical
pseudodifferential operator of order `m`. -/
theorem mem_and_isSectionClassicalElliptic_of_isFormalAdjoint [CompactSpace M]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPQ : (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ) :
    Q ∈ sectionClassicalPseudodifferentialOperators m ∧ IsSectionClassicalElliptic m Q :=
  ⟨mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace Q) hPQ,
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace Q) hPQ).2 hPe⟩

/-! ### Formal adjoints of properly supported operators -/

omit [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F] in
/-- **Formal adjoints of properly supported operators.** If `P : Γ(E) → Γ(F)` and
`Q : Γ(F) → Γ(E)` are properly supported and `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ` for all compactly
supported smooth sections `u` and `v`, then `Q` is a formal adjoint of `P`: the identity holds as
soon as one of `u` and `v` is compactly supported. -/
theorem isFormalAdjoint_of_forall_isCompact_integral_inner_eq [MeasurableSpace M]
    {μ : Measure M} (hP : IsSectionProperlySupported P) (hQ : IsSectionProperlySupported Q)
    (hPQ : ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      IsCompact u.tsupport → IsCompact v.tsupport →
        ∫ x, ⟪P u x, v x⟫ ∂μ = ∫ x, ⟪u x, Q v x⟫ ∂μ) :
    (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ := by
  -- Pointwise symmetry of the inner products turns the identity for `P` and `Q` into that for `Q`
  -- and `P`.
  have hcomm (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      (∫ x, ⟪P u x, v x⟫ ∂μ = ∫ x, ⟪u x, Q v x⟫ ∂μ) ↔
        ∫ x, ⟪Q v x, u x⟫ ∂μ = ∫ x, ⟪v x, P u x⟫ ∂μ := by
    simp only [fun x ↦ real_inner_comm (P u x) (v x), fun x ↦ real_inner_comm (u x) (Q v x)]
    exact eq_comm
  refine LinearMap.isFormalAdjoint_iff.2 fun u v huv ↦ ?_
  simp only [LinearMap.restrictScalars_apply]
  -- The biadditive maps `LinearMap.toAddMonoidHom'.comp (innerₗ _).toAddMonoidHom` apply as the
  -- inner products by definition, so `hPQ` is passed to the shared lemma as it is.
  rcases huv with hu | hv
  · exact (hcomm u v).2 (integral_eq_of_forall_isCompact_integral_eq
      (β := fun x ↦ LinearMap.toAddMonoidHom'.comp (innerₗ (E x)).toAddMonoidHom)
      (βE := fun x ↦ LinearMap.toAddMonoidHom'.comp (innerₗ (F x)).toAddMonoidHom) hQ hP
      (fun v u hv hu ↦ (hcomm u v).1 (hPQ u v hu hv)) v hu)
  · exact integral_eq_of_forall_isCompact_integral_eq
      (β := fun x ↦ LinearMap.toAddMonoidHom'.comp (innerₗ (F x)).toAddMonoidHom)
      (βE := fun x ↦ LinearMap.toAddMonoidHom'.comp (innerₗ (E x)).toAddMonoidHom) hP hQ hPQ u hv

/-! ### Existence of formal adjoints on a σ-compact manifold -/

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- If the sections `u` of `E` and `v` of `F` expand in finite families `(s k)` and `(σ l)`,
`u = ∑ₖ ⟪s k, u⟫_ℂ • s k` and `v = ∑ₗ ⟪σ l, v⟫_ℂ • σ l`, then the pointwise pairing `⟪P u, v⟫` is
the sum over `k` and `l` of the real parts of the scalar pairings of
`⟪σ l, P (⟪s k, u⟫_ℂ • s k)⟫_ℂ` with `⟪σ l, v⟫_ℂ`. -/
private theorem inner_apply_eq_sum_sum_re_inner {K L : ℕ}
    {s : Fin K → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {σ : Fin L → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hu : ∑ k, complexInnerSection (s k) u • s k = u)
    (hv : ∑ l, complexInnerSection (σ l) v • σ l = v) (x : M) :
    ⟪P u x, v x⟫ = ∑ k, ∑ l, (inner ℂ ((complexInnerSection (σ l) ∘ₗ P ∘ₗ
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        (s k)).restrictScalars ℂ) (complexInnerSection (s k) u) x)
          (complexInnerSection (σ l) v x)).re := by
  have hPu (l : Fin L) : Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (σ l x)) (P u x) =
      ∑ k, complexInnerSection (σ l) (P (complexInnerSection (s k) u • s k)) x := by
    conv_lhs => rw [← hu]
    simp only [map_sum, ContMDiffSection.coe_sum, Finset.sum_apply, complexInnerSection_apply]
  have hvx : ∑ l, Module.Dual.extendRCLike (𝕜 := ℂ) (innerₗ _ (σ l x)) (v x) • σ l x = v x := by
    simpa only [ContMDiffSection.coe_sum, Finset.sum_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra, complexInnerSection_apply] using
      congrArg (fun w ↦ w x) hv
  rw [← re_extendRCLike_innerₗ, ← hvx, map_sum, Complex.re_sum, Finset.sum_comm]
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

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] in
/-- **An operator assembled from scalar formal adjoints is a formal adjoint.** Let the sections `a`
of `E` and `b` of `F` expand in finite families `(s k)` and `(σ l)` of compactly supported sections,
`a = ∑ₖ ⟪s k, a⟫_ℂ • s k` and `b = ∑ₗ ⟪σ l, b⟫_ℂ • σ l`, and let `Bₗₖ` be a formal adjoint for `μ`,
on compactly supported functions, of the scalar operator `f ↦ ⟪σ l, P (f • s k)⟫_ℂ`. Then
`∫ ⟪P a, b⟫ dμ = ∫ ⟪a, Q₀ b⟫ dμ` for `Q₀ w = ∑ₖ ∑ₗ Bₗₖ ⟪σ l, w⟫_ℂ • s k`. -/
private theorem integral_inner_eq_integral_inner_sum_sum [MeasurableSpace M]
    [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {K L : ℕ}
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    {s : Fin K → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} (hsc : ∀ k, IsCompact (s k).tsupport)
    {σ : Fin L → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hσc : ∀ l, IsCompact (σ l).tsupport)
    (B : Fin L → Fin K → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
    (hAB : ∀ l k (f h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯), HasCompactSupport f →
      HasCompactSupport h →
        ∫ x, inner ℂ ((complexInnerSection (σ l) ∘ₗ P ∘ₗ
          (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
            (s k)).restrictScalars ℂ) f x) (h x) ∂μ = ∫ x, inner ℂ (f x) (B l k h x) ∂μ)
    {a : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {b : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (ha : ∑ k, complexInnerSection (s k) a • s k = a)
    (hb : ∑ l, complexInnerSection (σ l) b • σ l = b) :
    ∫ x, ⟪P a x, b x⟫ ∂μ = ∫ x, ⟪a x, (∑ k, ∑ l,
      (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
        (s k)).restrictScalars ℂ ∘ₗ B l k ∘ₗ complexInnerSection (σ l)) b x⟫ ∂μ := by
  -- The coefficients of `a` and `b` in the two families have compact supports.
  have hcs (k : Fin K) : HasCompactSupport (complexInnerSection (s k) a) :=
    ContMDiffSection.hasCompactSupport_complexInnerSection (.inl (hsc k))
  have hcσ (l : Fin L) : HasCompactSupport (complexInnerSection (σ l) b) :=
    ContMDiffSection.hasCompactSupport_complexInnerSection (.inl (hσc l))
  have hi (f h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
      (hfh : HasCompactSupport f ∨ HasCompactSupport h) :
      Integrable (fun x ↦ inner ℂ (f x) (h x)) μ :=
    hfh.elim
      (f.contMDiff.continuous.integrable_inner_of_hasCompactSupport_left h.contMDiff.continuous)
      (f.contMDiff.continuous.integrable_inner_of_hasCompactSupport_right h.contMDiff.continuous)
  have hint (f h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
      (hfh : HasCompactSupport f ∨ HasCompactSupport h) :
      Integrable (fun x ↦ (inner ℂ (f x) (h x)).re) μ := by
    simpa only [RCLike.re_to_complex] using (hi f h hfh).re
  have hre (f h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯)
      (hfh : HasCompactSupport f ∨ HasCompactSupport h) :
      ∫ x, (inner ℂ (f x) (h x)).re ∂μ = (∫ x, inner ℂ (f x) (h x) ∂μ).re := by
    simpa only [RCLike.re_to_complex] using integral_re (hi f h hfh)
  -- Pointwise, both pairings are sums of scalar pairings of the coefficients, which integrate to
  -- the same values because `Bₗₖ` is a formal adjoint of the scalar operator.
  simp only [inner_apply_eq_sum_sum_re_inner hF ha hb, inner_sum_sum_apply_eq_sum_sum_re_inner hE]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint _ _ (.inr (hcσ l)),
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint _ _ (.inl (hcs k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hint _ _ (.inr (hcσ l)),
    integral_finsetSum _ fun l _ ↦ hint _ _ (.inl (hcs k))]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [hre _ _ (.inr (hcσ l)), hre _ _ (.inl (hcs k)), hAB l k _ _ (hcs k) (hcσ l)]

/-- **Formal adjoints of localized operators.** Let `g₁` and `g₂` be compactly supported smooth
functions with real values. If `P` is a classical pseudodifferential operator of order `m` between
bundles, then the operator `u ↦ g₁ P (g₂ u)` has a formal adjoint `Q` on compactly supported
sections whose outputs are supported in `supp g₂` and which only depends on `g₁ v`.

Over `supp g₂` and `supp g₁` take finite Parseval frames `(s k)` of `E` and `(σ l)` of `F` for the
complex pairings, by compactly supported sections. Then `Q v = g₂ ∑ₖ ∑ₗ Bₗₖ ⟪σ l, g₁ v⟫_ℂ • s k`
for formal adjoints `Bₗₖ` of the scalar classical operators `f ↦ ⟪σ l, P (f • s k)⟫_ℂ`. -/
private theorem exists_forall_integral_inner_smul_comp_comp_smul_eq [SigmaCompactSpace M]
    [NeZero n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [MeasurableSpace M] [BorelSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {g₁ g₂ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg₁ : HasCompactSupport g₁)
    (hg₂ : HasCompactSupport g₂) (hg₁r : ∀ x, starRingEnd ℂ (g₁ x) = g₁ x)
    (hg₂r : ∀ x, starRingEnd ℂ (g₂ x) = g₂ x) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      (∀ v, (Q v).tsupport ⊆ tsupport g₂) ∧ (∀ v, g₁ • v = 0 → Q v = 0) ∧
        ∀ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
          IsCompact u.tsupport → IsCompact v.tsupport →
            ∫ x, ⟪(g₁ • (P ∘ₗ (g₂ • LinearMap.id))) u x, v x⟫ ∂μ =
              ∫ x, ⟪u x, Q v x⟫ ∂μ := by
  -- Parseval frames `(s k)` of `E` over `supp g₂` and `(σ l)` of `F` over `supp g₁`.
  obtain ⟨K, s, hsc, hs⟩ := hg₂.isCompact.exists_sum_extendRCLike_innerₗ_smul_eq
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := V) (V := E)
  obtain ⟨L, σ, hσc, hσ⟩ := hg₁.isCompact.exists_sum_extendRCLike_innerₗ_smul_eq
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) (F := W) (V := F)
  -- Formal adjoints `Bₗₖ` of the scalar operators `Aₗₖ f = ⟪σ l, P (f • s k)⟫_ℂ`.
  choose B _ hAB using fun l k ↦
    exists_mem_classicalPseudodifferentialOperators_forall_hasCompactSupport_integral_inner_eq hμ
      (complexInnerSection_comp_comp_toSpanSingleton_mem_classicalPseudodifferentialOperators hP
        (s k) (hσc l))
  set Q₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ :=
    ∑ k, ∑ l, (LinearMap.toSpanSingleton C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ _
      (s k)).restrictScalars ℂ ∘ₗ B l k ∘ₗ complexInnerSection (σ l)
  refine ⟨g₂ • (Q₀ ∘ₗ (g₁ • LinearMap.id)), fun v ↦
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans inter_subset_left,
    fun v hv ↦ by simp [hv], fun u v _ _ ↦ ?_⟩
  -- The sections `g₂ u` and `g₁ v` expand in the two frames, and multiplication by the real
  -- functions `g₁` and `g₂` is symmetric for the fibre inner products.
  calc ∫ x, ⟪(g₁ • (P ∘ₗ (g₂ • LinearMap.id))) u x, v x⟫ ∂μ =
        ∫ x, ⟪P (g₂ • u) x, (g₁ • v) x⟫ ∂μ := integral_congr_ae (.of_forall
          (ContMDiffSection.real_inner_smul_function_left_eq_real_inner_smul_function_right hg₁r
            (P (g₂ • u)) v))
    _ = ∫ x, ⟪(g₂ • u) x, Q₀ (g₁ • v) x⟫ ∂μ :=
      integral_inner_eq_integral_inner_sum_sum hE hF hsc hσc B (fun l k ↦ (hAB l k).1)
        (ContMDiffSection.sum_complexInnerSection_smul_eq_of_tsupport_subset hs
          ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
            inter_subset_left))
        (ContMDiffSection.sum_complexInnerSection_smul_eq_of_tsupport_subset hσ
          ((ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
            inter_subset_left))
    _ = _ := integral_congr_ae (.of_forall
          (ContMDiffSection.real_inner_smul_function_left_eq_real_inner_smul_function_right hg₂r
            u (Q₀ (g₁ • v))))

/-- **Pseudodifferential operators between bundles on a σ-compact manifold have formal adjoints.**
Let `E` and `F` be smooth complex vector bundles of finite rank over a σ-compact manifold `M`
modelled on `ℝⁿ` with `n ≠ 0`, compact or not, whose fibres carry smooth real inner products
invariant under multiplication by `i`, the real parts of Hermitian metrics, and let `μ` be a
measure on `M`, finite on compact sets, with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`). Every classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` has a formal adjoint `Q : Γ(F) → Γ(E)` for these inner products and
`μ`,

`∫ ⟪P u, v⟫ dμ = ∫ ⟪u, Q v⟫ dμ`

for all smooth sections `u` of `E` and `v` of `F`, one of them compactly supported
(`LinearMap.IsFormalAdjoint`), which is a classical pseudodifferential operator of order `m`, in
particular properly supported. It is unique (`LinearMap.IsFormalAdjoint.unique`), and its principal
symbol is the adjoint of that of `P`
(`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`). -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint
    [SigmaCompactSpace M] [NeZero n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q ∈ sectionClassicalPseudodifferentialOperators m,
      (P.restrictScalars ℝ).IsFormalAdjoint (Q.restrictScalars ℝ) μ := by
  classical
  have : IsContinuousRiemannianBundle V E :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  have : IsContinuousRiemannianBundle W F :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
      (n := ∞)
  -- A locally finite partition of unity `gᵢ`, with real values and supports in the
  -- compact sets `Bᵢ`, which form a locally finite family.
  obtain ⟨ι, g, -, B, hBc, hB, hgB, -, -, hgr, hg1⟩ :=
    exists_locallyFinite_finsum_complex_eq_one 𝓘(ℝ, CoordinateSpace n) (M := M)
  have hgc (i : ι) : HasCompactSupport (g i) :=
    (hBc i).of_isClosed_subset (isClosed_tsupport _) (hgB i)
  -- Formal adjoints of the pieces `u ↦ gᵢ P (gⱼ u)` assemble to `Q`. The biadditive maps
  -- `LinearMap.toAddMonoidHom'.comp (innerₗ _).toAddMonoidHom` apply as the inner products by
  -- definition, so the facts stated with inner products are passed to the shared lemma as they are.
  obtain ⟨Q, hprop, hPQ⟩ :=
    exists_isSectionProperlySupported_forall_isCompact_integral_eq_of_partition
      (β := fun x ↦ LinearMap.toAddMonoidHom'.comp (innerₗ (F x)).toAddMonoidHom)
      (βE := fun x ↦ LinearMap.toAddMonoidHom'.comp (innerₗ (E x)).toAddMonoidHom)
      (fun w v hv ↦ ContMDiffSection.integrable_inner (.inr hv))
      (fun u w hu ↦ ContMDiffSection.integrable_inner (.inl hu)) hB hBc hgB hg1
      (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 fun i j _ ↦
        exists_forall_integral_inner_smul_comp_comp_smul_eq hμ hE hF hP (hgc i) (hgc j) (hgr i)
          (hgr j)
  have hadj := isFormalAdjoint_of_forall_isCompact_integral_inner_eq
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).1 hprop hPQ
  exact ⟨Q, mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP hprop
    hadj, hadj⟩

/-- **The formal adjoint of an elliptic operator between bundles is elliptic.** Under the
hypotheses of `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint`,
the formal adjoint of an elliptic classical pseudodifferential operator `P : Γ(E) → Γ(F)` of order
`m` is an elliptic classical pseudodifferential operator `Γ(F) → Γ(E)` of order `m`. -/
theorem IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_isFormalAdjoint
    [SigmaCompactSpace M] [NeZero n] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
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
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 hQ).1 hPQ).2 hPe, hPQ⟩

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
  have hPQ' := (LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hG hG').2 hPQ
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
  have hPQ' := (LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hG hG').2 hPQ
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G := hG
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G' := hG'
  exact isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I)
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I) hP
    (IsSectionProperlySupported.of_compactSpace Q) hPQ'

/-- **The principal symbol of a formal adjoint for Hermitian metrics is the Hermitian adjoint.**
Under the hypotheses of
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq`, at every
covector `ξ ∈ T*ₓM` the principal symbol `σ_m(Q)(x, ξ) : G'_x → G_x` is the adjoint of
`σ_m(P)(x, ξ) : G_x → G'_x` for the Hermitian inner products of the fibres:
`⟪σ_m(P)(x, ξ) u, w⟫_ℂ = ⟪u, σ_m(Q)(x, ξ) w⟫_ℂ`. For `Q = P` this says that the principal symbols of
an operator which is formally self-adjoint for a Hermitian metric are Hermitian. -/
theorem inner_sectionClassicalPrincipalSymbol_eq_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hG' : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) (u : G x) (w : G' x) :
    ⟪sectionClassicalPrincipalSymbol m P x ξ u, w⟫_ℂ =
      ⟪u, sectionClassicalPrincipalSymbol m Q x ξ w⟫_ℂ := by
  have hPQ' := (LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hG hG').2 hPQ
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G := hG
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G' := hG'
  -- The adjoint identity for the real parts `Re ⟪·, ·⟫_ℂ` of the Hermitian metrics.
  have h (u : G x) (w : G' x) := inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint hμ
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I)
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I) hP
    (IsSectionProperlySupported.of_compactSpace Q) hPQ' x ξ u w
  -- The imaginary parts are the real parts at `i u`, since `σ_m(P)(x, ξ)` is complex-linear.
  apply Complex.ext
  · simpa only [inner_real_eq_re_inner ℂ, RCLike.re_to_complex] using h u w
  · rw [im_inner_eq_real_inner_I_smul, im_inner_eq_real_inner_I_smul, ← map_smul, h]

section Finite

variable [Finite M] [MeasurableSingletonClass M]

variable (μ) in
/-- The real part `∫ Re ⟪u, w⟫_ℂ dμ` of the `L²` pairing of the smooth sections of `G` over a finite
manifold, as a real bilinear form. -/
private def reIntegralInner : LinearMap.BilinForm ℝ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯ :=
  LinearMap.mk₂ ℝ (fun u w ↦ ∫ x, RCLike.re ⟪u x, w x⟫_ℂ ∂μ)
    (fun u u' w ↦ by
      simp only [ContMDiffSection.coe_add, Pi.add_apply, inner_add_left, map_add]
      exact integral_add .of_finite .of_finite)
    (fun r u w ↦ by
      simp only [ContMDiffSection.coe_smul, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
      congr 1 with x
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r (u x), inner_smul_real_left]
      simp)
    (fun u w w' ↦ by
      simp only [ContMDiffSection.coe_add, Pi.add_apply, inner_add_right, map_add]
      exact integral_add .of_finite .of_finite)
    (fun r u w ↦ by
      simp only [ContMDiffSection.coe_smul, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
      congr 1 with x
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r (w x), inner_smul_right]
      simp)

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [OpensMeasurableSpace M] [VectorBundle ℂ V G]
  [ContMDiffVectorBundle ∞ V G 𝓘(ℝ, CoordinateSpace n)] in
private theorem reIntegralInner_apply (u w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯) :
    reIntegralInner μ u w = ∫ x, RCLike.re ⟪u x, w x⟫_ℂ ∂μ :=
  rfl

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [OpensMeasurableSpace M] [VectorBundle ℂ V G]
  [ContMDiffVectorBundle ∞ V G 𝓘(ℝ, CoordinateSpace n)] in
/-- Over a finite discrete manifold whose points have positive measure, the real part of the `L²`
pairing is nondegenerate. -/
private theorem nondegenerate_reIntegralInner [DiscreteTopology M] [μ.IsOpenPosMeasure] :
    (reIntegralInner μ (n := n) (V := V) (G := G)).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft fun u w h ↦ ?_).2 fun u hu ↦ ?_
  · rw [reIntegralInner_apply] at h ⊢
    simpa only [inner_re_symm (w _)] using h
  · have h0 := hu u
    rw [reIntegralInner_apply] at h0
    -- `∫ ‖u‖² dμ = 0` forces `u = 0` at every point, since the points have positive measure.
    have := (Continuous.ae_eq_iff_eq μ continuous_of_discreteTopology continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun _ ↦ inner_self_nonneg) .of_finite).1 h0)
    exact ContMDiffSection.ext fun x ↦ re_inner_self_nonpos.1 (congrFun this x).le

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [OpensMeasurableSpace M]
  [ContMDiffVectorBundle ∞ V G 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W G' 𝓘(ℝ, CoordinateSpace n)] in
/-- **Formal adjoints over a finite manifold.** Over a finite discrete manifold whose points have
positive measure, every complex-linear `P : Γ(G) → Γ(G')` has an adjoint `Q` for the `L²`
pairings: the smooth sections form a finite-dimensional space, on which the real part `β` of the
pairing is nondegenerate, so `Q` is defined by `β (Q v) = β' (P ·) v`, and is complex-linear
because `Re ⟪c a, b⟫_ℂ = Re ⟪a, conj c b⟫_ℂ`. -/
private theorem exists_forall_integral_inner_eq_of_finite [DiscreteTopology M]
    [μ.IsOpenPosMeasure] (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, G'⟯) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, G'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯,
      ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ := by
  have : FiniteDimensional ℝ (Π x, G x) := VectorBundle.finiteDimensional_pi ℝ V G id
  have : FiniteDimensional ℝ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯ :=
    FiniteDimensional.of_injective
      { toFun := fun s ↦ ⇑s, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl :
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯ →ₗ[ℝ] Π x, G x }
      fun _ _ h ↦ ContMDiffSection.ext (congrFun h)
  -- The real adjoint `Q₀` of `P` for the real parts `β` and `β'` of the pairings.
  set β := reIntegralInner μ (n := n) (V := V) (G := G)
  have hβ : β.Nondegenerate := nondegenerate_reIntegralInner
  let Q₀ := (β.toDual hβ).symm.toLinearMap ∘ₗ
    ((reIntegralInner μ (V := W) (G := G')).compl₁₂ (P.restrictScalars ℝ) LinearMap.id).flip
  have hQ₀ (v u) : β (Q₀ v) u = ∫ x, RCLike.re ⟪P u x, v x⟫_ℂ ∂μ :=
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := hβ) _ u
  have hsep (a b) (h : ∀ u, β a u = β b u) : a = b :=
    sub_eq_zero.1 (hβ.1 _ fun u ↦ by rw [map_sub, LinearMap.sub_apply, h, sub_self])
  -- It is complex-linear, since `Re ⟪c a, b⟫_ℂ = Re ⟪a, conj c b⟫_ℂ`.
  let Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, G'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯ :=
    { toFun := Q₀
      map_add' := Q₀.map_add
      map_smul' := fun c v ↦ hsep _ _ fun u ↦ by
        have h : β (c • Q₀ v) u = β (Q₀ v) ((starRingEnd ℂ c) • u) := by
          simp only [β, reIntegralInner_apply]
          congr 1 with x
          change RCLike.re ⟪c • Q₀ v x, u x⟫_ℂ = RCLike.re ⟪Q₀ v x, (starRingEnd ℂ c) • u x⟫_ℂ
          rw [inner_smul_left, inner_smul_right]
        rw [hQ₀, RingHom.id_apply, h, hQ₀, map_smul]
        congr 1 with x
        change RCLike.re ⟪P u x, c • v x⟫_ℂ = RCLike.re ⟪(starRingEnd ℂ c) • P u x, v x⟫_ℂ
        rw [inner_smul_left, inner_smul_right, Complex.conj_conj] }
  refine ⟨Q, fun u v ↦ ?_⟩
  -- The adjoint identity for the real parts, and at `-i v` for the imaginary parts.
  have hre (v) : ∫ x, RCLike.re ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, RCLike.re ⟪u x, Q v x⟫_ℂ ∂μ := by
    rw [← hQ₀, reIntegralInner_apply]
    congr 1 with x
    exact inner_re_symm _ _
  have hPv (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, G'⟯) :=
    integral_re (𝕜 := ℂ) (μ := μ) (f := fun x ↦ ⟪P u x, w x⟫_ℂ) .of_finite
  have huQ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, G'⟯) :=
    integral_re (𝕜 := ℂ) (μ := μ) (f := fun x ↦ ⟪u x, Q w x⟫_ℂ) .of_finite
  refine RCLike.ext (K := ℂ) ?_ ?_
  · rw [← hPv, ← huQ]
    exact hre v
  · have h := hre ((-Complex.I) • v)
    rw [hPv, huQ, map_smul] at h
    simpa [inner_smul_right, integral_neg, integral_const_mul] using h

end Finite

/-- **Formal adjoints for Hermitian metrics exist.** On a compact manifold, every classical
pseudodifferential operator `P : Γ(G) → Γ(G')` of order `m` between bundles with
smooth Hermitian metrics has a formal adjoint `Q : Γ(G') → Γ(G)` for `μ` and these metrics,
`∫ ⟪P u, v⟫_ℂ dμ = ∫ ⟪u, Q v⟫_ℂ dμ`, which is again classical of order `m`. -/
theorem exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq
    [BorelSpace M] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hG' : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, G'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧
        ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ := by
  rcases eq_or_ne n 0 with hn | hn
  · -- In dimension `0`, the compact manifold `M` is finite and discrete, as each chart is injective
    -- into a point, and its points have positive measure.
    have : DiscreteTopology M := by
      subst hn
      refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
      convert (chartAt (CoordinateSpace 0) x).open_source using 1
      ext y
      exact ⟨by rintro rfl; exact mem_chart_source _ _, fun hy ↦
        (chartAt (CoordinateSpace 0) x).injOn hy (mem_chart_source _ x) (Subsingleton.elim _ _)⟩
    have : Finite M := finite_of_compact_of_discrete
    have : MeasurableSingletonClass M := ⟨fun x ↦ (isOpen_discrete {x}).measurableSet⟩
    have : μ.IsOpenPosMeasure := hμ.isPositiveDensityMeasure.isOpenPosMeasure
    obtain ⟨Q, hPQ⟩ := exists_forall_integral_inner_eq_of_finite (μ := μ) P
    exact ⟨Q, mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hG hG'
      hP hPQ, hPQ⟩
  have : NeZero n := ⟨hn⟩
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G := hG
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G' := hG'
  obtain ⟨Q, hQ, hPQ⟩ := exists_mem_sectionClassicalPseudodifferentialOperators_isFormalAdjoint hμ
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I)
    (fun _ ↦ real_inner_smul_smul_of_norm_eq_one Complex.norm_I) hP
  exact ⟨Q, hQ, (LinearMap.isFormalAdjoint_iff_forall_integral_inner_eq hG hG').1 hPQ⟩

/-- **Elliptic operators have elliptic formal adjoints for Hermitian metrics.** Under the hypotheses
of `TauCeti.exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq`, an
elliptic classical pseudodifferential operator `P : Γ(G) → Γ(G')` of order `m` has a formal adjoint
`Q : Γ(G') → Γ(G)` for the Hermitian metrics, `∫ ⟪P u, v⟫_ℂ dμ = ∫ ⟪u, Q v⟫_ℂ dμ`, which is an
elliptic classical pseudodifferential operator of order `m`. -/
theorem IsSectionClassicalElliptic.exists_isSectionClassicalElliptic_forall_integral_inner_eq
    [BorelSpace M] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hG : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V G)
    (hG' : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (G' x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W G')
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P) :
    ∃ Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, G'⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, G⟯,
      Q ∈ sectionClassicalPseudodifferentialOperators m ∧ IsSectionClassicalElliptic m Q ∧
        ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ := by
  obtain ⟨Q, hQ, hPQ⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_forall_integral_inner_eq hμ hG hG' hP
  exact ⟨Q, hQ, (isSectionClassicalElliptic_iff_of_forall_integral_inner_eq hμ hG hG' hP hPQ).2 hPe,
    hPQ⟩

end Hermitian

end TauCeti
