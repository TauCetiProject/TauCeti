/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.L2
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint.FormalAdjoint

/-!
# The operators `1 + P` and `1 + P' P`

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density and `E` a smooth complex vector bundle with Hermitian fibres.

If `P : Γ(E) → Γ(E)` is formally self-adjoint, so is `1 + P`
(`TauCeti.forall_integral_inner_id_add_eq`). If `P` is a classical pseudodifferential operator of
order `m ≥ 0` with `0 ≤ re ∫ ⟪P u, u⟫ dμ` for every smooth section `u`, then its realization in
`L²(E, μ)`, with domain `H^m(M; E)`, is nonnegative
(`TauCeti.re_inner_sectionChartSobolevRealization_nonneg`), since the smooth sections are dense in
`H^m(M; E)`. So the realization of `1 + P` is bounded below by `1` and injective, as is `1 + P`
itself on smooth sections (`TauCeti.norm_sq_le_re_integral_inner_id_add`,
`TauCeti.injective_id_add_of_forall_re_integral_inner_nonneg`).

Now let `F` be a second such bundle, `P : Γ(E) → Γ(F)` a classical
pseudodifferential operator of order `m`, and `P' : Γ(F) → Γ(E)` a formal adjoint of `P` for `μ`
and the Hermitian metrics. Then `1 + P' P` is formally self-adjoint
(`TauCeti.forall_integral_inner_id_add_comp_eq`). When `P'` is also classical of order `m` and
`2 m` is a natural number, `1 + P' P` is a classical pseudodifferential operator of order `2 m`
(`TauCeti.id_add_comp_mem_sectionClassicalPseudodifferentialOperators`), elliptic when `P` and `P'`
are and `2 m` is positive (`TauCeti.IsSectionClassicalElliptic.id_add_comp`). If the Hermitian
metrics are smooth, the formal adjoint `P'` is itself classical, and elliptic exactly when `P` is,
so these conditions on `P'` reduce to conditions on `P`
(`id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq`,
`IsSectionClassicalElliptic.id_add_comp_of_forall_integral_inner_eq`, in the namespace `TauCeti`).
For `2 m` a positive natural number, the principal symbol of `1 + P' P` is then the Gram symbol
`σ_m(P)† σ_m(P)`
(`TauCeti.sectionClassicalPrincipalSymbol_id_add_comp_of_forall_integral_inner_eq`).

The realization `A` of `1 + P' P` in `L²(E, μ)`, with domain `H^{2 m}(M; E)`, satisfies
`Re ⟪A f, f⟫ = ‖f‖² + ‖P f‖²` (`TauCeti.re_inner_sectionChartSobolevRealization_id_add_comp`).
Hence it is bounded below by `1` and injective. When moreover `2 m` is a positive integer, `P` is
elliptic and the Hermitian metrics are smooth, it is self-adjoint with compact resolvent.

## Main results

In the namespace `TauCeti`:

* `re_inner_sectionChartSobolevRealization_nonneg`: an operator that is nonnegative on smooth
  sections has a nonnegative realization.
* `norm_sq_le_re_integral_inner_id_add`, `injective_id_add_of_forall_re_integral_inner_nonneg`:
  for such an operator `P`, `1 + P` is bounded below by `1` and injective on smooth sections.
* `norm_sq_le_re_inner_sectionChartSobolevRealization_id_add`,
  `ker_sectionChartSobolevRealization_id_add`: for such an operator `P`, the realization of `1 + P`
  is bounded below by `1` and injective.
* `sectionClassicalPrincipalSymbol_id_add_comp_of_forall_integral_inner_eq`: the principal symbol
  of `1 + P' P` is `σ_m(P)† σ_m(P)`.
* `re_inner_sectionChartSobolevRealization_id_add_comp`: the quadratic form of `1 + P' P`.
* `norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp`,
  `re_inner_nonneg_sectionChartSobolevRealization_id_add_comp`,
  `ker_sectionChartSobolevRealization_id_add_comp`: the realization of `1 + P' P` is bounded below
  by `1`, nonnegative and injective.
* `IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp`,
  `IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp`: the
  realization of `1 + P' P` is self-adjoint with compact resolvent.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the normalization of the factors of an external product).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}

/-! ### The operator `1 + P` -/

section IdAdd

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m : ℝ}

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **`1 + P` is formally self-adjoint.** If `P : Γ(E) → Γ(E)` is formally self-adjoint for `μ`
and the Hermitian metric, so is `1 + P`. -/
theorem forall_integral_inner_id_add_eq
    (hPP : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P v x⟫_ℂ ∂μ) :
    ∀ u v, ∫ x, ⟪(LinearMap.id + P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (LinearMap.id + P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) v x⟫_ℂ ∂μ := by
  intro u v
  rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp]
  simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, inner_add_left, inner_add_right]
  simp only [ContMDiffSection.inner_toLp]
  rw [hPP]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **`1 + P` is bounded below by `1` on smooth sections.** If `0 ≤ re ∫ ⟪P u, u⟫ dμ` for every
smooth section `u`, then `‖u‖² ≤ re ∫ ⟪(1 + P) u, u⟫ dμ`, with the norm of `u` in `L²(E, μ)`. -/
theorem norm_sq_le_re_integral_inner_id_add
    (hP : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ‖ContMDiffSection.toLp 2 μ u‖ ^ 2 ≤
      RCLike.re (∫ x, ⟪(LinearMap.id + P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) u x, u x⟫_ℂ ∂μ) := by
  have h := hP u
  rw [← ContMDiffSection.inner_toLp] at h ⊢
  simpa [inner_add_left, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [SecondCountableTopology M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] in
/-- **`1 + P` is injective on smooth sections.** If `0 ≤ re ∫ ⟪P u, u⟫ dμ` for every smooth
section `u` and `μ` charges every nonempty open set, then `1 + P : Γ(E) → Γ(E)` is injective. -/
theorem injective_id_add_of_forall_re_integral_inner_nonneg [μ.IsOpenPosMeasure]
    (hP : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) :
    Function.Injective (LinearMap.id + P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n) M
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ContMDiffSection.toLp_injective 2 μ ?_
  have h := norm_sq_le_re_integral_inner_id_add hP u
  rw [← ContMDiffSection.inner_toLp, hu, map_zero, inner_zero_left, map_zero] at h
  rw [map_zero]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

/-- **Nonnegativity passes from smooth sections to the realization.** Let `P : Γ(E) → Γ(E)` be a
classical pseudodifferential operator of order `m ≥ 0` with `0 ≤ re ∫ ⟪P u, u⟫ dμ` for every smooth
section `u`. Its realization `A` in `L²(E, μ)`, with domain `H^m(M; E)`, satisfies
`0 ≤ re ⟪A f, f⟫` for every `f` in its domain: both sides are continuous on `H^m(M; E)`, in which
the smooth sections are dense. -/
theorem re_inner_sectionChartSobolevRealization_nonneg (hm : 0 ≤ m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ))
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm).domain) :
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P
      hm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ := by
  obtain ⟨x, hx⟩ := (mem_domain_sectionChartSobolevRealization_iff hμ he ψ t ρ hρ b hψ hρψ he ψ t
    ρ hρ b hψ hρψ P hm).1 f.property
  rw [sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hx,
    ← hx]
  -- Both sides are continuous on `H^m(M; E)`, in which the smooth sections are dense.
  refine (sectionChartReading he ψ t ρ hρ b m).denseRange_toRangeClosure.induction_on x
    (isClosed_le continuous_const (by fun_prop)) fun u ↦ ?_
  -- On a smooth section `u` the realization is `P`.
  rw [← sectionChartSobolevRealization_apply hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm
      (y := ⟨_, toLp_mem_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b
        hψ hρψ P hm u⟩)
      (sectionChartSobolevToLpSection_toSectionChartSobolevSpace he ψ t ρ hρ b hμ hψ hρψ hm u),
    sectionChartSobolevRealization_toLp hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ P hm hP,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace, ContMDiffSection.inner_toLp]
  exact hPnn u

/-- **`1 + P` is bounded below by `1`.** Let `P : Γ(E) → Γ(E)` be a classical pseudodifferential
operator of order `m ≥ 0` with `0 ≤ re ∫ ⟪P u, u⟫ dμ` for every smooth section `u`. The realization
`A₁` of `1 + P` in `L²(E, μ)`, with domain `H^m(M; E)`, satisfies `‖f‖² ≤ re ⟪A₁ f, f⟫`. -/
theorem norm_sq_le_re_inner_sectionChartSobolevRealization_id_add (hm : 0 ≤ m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ))
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm).domain) :
    ‖(f : LpSection ℂ V E 2 μ)‖ ^ 2 ≤
      RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (LinearMap.id + P) hm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ := by
  obtain ⟨hf, h⟩ := sectionChartSobolevRealization_id_add_apply hμ he ψ t ρ hρ b hψ hρψ hm hP f
  rw [h, inner_add_left, map_add, inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (re_inner_sectionChartSobolevRealization_nonneg hm hP hPnn ⟨f, hf⟩)

/-- **`1 + P` is nonnegative.** Under the hypotheses of
`TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add`, the realization `A₁` of
`1 + P` satisfies `0 ≤ re ⟪A₁ f, f⟫`, the positivity hypothesis of its spectral powers. -/
theorem re_inner_nonneg_sectionChartSobolevRealization_id_add (hm : 0 ≤ m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ))
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm).domain) :
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ :=
  (sq_nonneg _).trans (norm_sq_le_re_inner_sectionChartSobolevRealization_id_add hm hP hPnn f)

/-- **`1 + P` has an injective realization.** Under the hypotheses of
`TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add`, the realization of `1 + P` in
`L²(E, μ)` has trivial kernel. -/
theorem ker_sectionChartSobolevRealization_id_add (hm : 0 ≤ m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPnn : ∀ u, 0 ≤ RCLike.re (∫ x, ⟪P u x, u x⟫_ℂ ∂μ)) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P) hm).ker = ⊥ := by
  refine LinearPMap.ker_eq_bot'.2 fun f hf ↦ ?_
  have h := norm_sq_le_re_inner_sectionChartSobolevRealization_id_add hm hP hPnn f
  rw [hf, inner_zero_left, map_zero] at h
  exact Subtype.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))))

end IdAdd

/-! ### The operator `1 + P' P` -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ν μ' : Type*} [Fintype ν] [Fintype μ'] {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ' ℂ W}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {m : ℝ}

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℂ V] [ContinuousFiberNorm V E] [ContinuousFiberNorm W F] in
/-- **`1 + P' P` is classical.** If `P : Γ(E) → Γ(F)` and `P' : Γ(F) → Γ(E)` are classical
pseudodifferential operators of order `m` and `2 m` is a natural number, then `1 + P' P` is a
classical pseudodifferential operator of order `2 m`. -/
theorem id_add_comp_mem_sectionClassicalPseudodifferentialOperators
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m) {k : ℕ} (hk : m + m = k) :
    LinearMap.id + P' ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (m + m) :=
  id_add_mem_sectionClassicalPseudodifferentialOperators
    (comp_mem_sectionClassicalPseudodifferentialOperators hP' hP) hk

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E] [ContinuousFiberNorm W F] in
/-- **`1 + P' P` is elliptic.** If `P : Γ(E) → Γ(F)` and `P' : Γ(F) → Γ(E)` are elliptic classical
pseudodifferential operators of order `m` and `2 m` is a positive natural number, then `1 + P' P`
is elliptic of order `2 m`: the identity has lower order. -/
theorem IsSectionClassicalElliptic.id_add_comp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P') {k : ℕ} (hk : m + m = k + 1) :
    IsSectionClassicalElliptic (m + m) (LinearMap.id + P' ∘ₗ P) :=
  (hP'e.comp hP' hP hPe).id_add hk

omit [ContinuousFiberNorm V E] [ContinuousFiberNorm W F] in
/-- **`1 + P' P` is classical for a formal adjoint.** Let `E`, `F` be bundles with smooth Hermitian
metrics, `P : Γ(E) → Γ(F)` a classical pseudodifferential operator of order `m` with `2 m` a
natural number, and `P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Then `P'` is classical of order
`m`, so `1 + P' P` is a classical pseudodifferential operator of order `2 m`. -/
theorem id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ} (hk : m + m = k) :
    LinearMap.id + P' ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators (m + m) :=
  id_add_comp_mem_sectionClassicalPseudodifferentialOperators hP
    (mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF hP
      hPP') hk

omit [ContinuousFiberNorm V E] [ContinuousFiberNorm W F] in
/-- **`1 + P' P` is elliptic for a formal adjoint.** Let `E`, `F` be bundles with smooth Hermitian
metrics, `P : Γ(E) → Γ(F)` an elliptic classical pseudodifferential operator of order `m` with
`2 m` a positive natural number, and `P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Then `P'` is
classical and elliptic of order `m`, so `1 + P' P` is elliptic of order `2 m`. -/
theorem IsSectionClassicalElliptic.id_add_comp_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) :
    IsSectionClassicalElliptic (m + m) (LinearMap.id + P' ∘ₗ P) :=
  hPe.id_add_comp hP
    (mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF hP hPP')
    ((isSectionClassicalElliptic_iff_of_forall_integral_inner_eq hμ hE hF hP hPP').2 hPe) hk

omit [ContinuousFiberNorm V E] [ContinuousFiberNorm W F] in
/-- **The principal symbol of `1 + P' P`.** Let `E`, `F` be bundles with smooth Hermitian metrics,
`P : Γ(E) → Γ(F)` a classical pseudodifferential operator of order `m` with `2 m` a positive
natural number, and `P' : Γ(F) → Γ(E)` a formal adjoint of `P`. At every covector `ξ ∈ T*ₓM` the
principal symbol of order `2 m` of `1 + P' P` is the Gram symbol `σ_m(P)(x, ξ)† σ_m(P)(x, ξ)`
(`TauCeti.sectionSymbolAdjoint`): the identity has lower order, and the principal symbol of the
formal adjoint is the Hermitian adjoint of that of `P`. -/
theorem sectionClassicalPrincipalSymbol_id_add_comp_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol (m + m) (LinearMap.id + P' ∘ₗ P) x ξ =
      sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol m P) x ξ ∘ₗ
        sectionClassicalPrincipalSymbol m P x ξ := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  -- The identity has order `0 = 2 m - 1 - k`, below the order `2 m` of `P' P`.
  have hid : (LinearMap.id : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) ∈ sectionClassicalPseudodifferentialOperators
        (m + m - 1) :=
    sectionClassicalPseudodifferentialOperators_le k (by rw [hk]; ring)
      id_mem_sectionClassicalPseudodifferentialOperators
  rw [add_comm LinearMap.id, sectionClassicalPrincipalSymbol_add_of_mem_sub_one hid,
    sectionClassicalPrincipalSymbol_comp hP' hP,
    sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq hμ hE hF hP
      hPP']

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F] in
/-- **`1 + P' P` is formally self-adjoint.** If `P' : Γ(F) → Γ(E)` is a formal adjoint of
`P : Γ(E) → Γ(F)` for `μ` and the Hermitian metrics, then `1 + P' P` is formally self-adjoint. -/
theorem forall_integral_inner_id_add_comp_eq
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) :
    ∀ u v, ∫ x, ⟪(LinearMap.id + P' ∘ₗ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (LinearMap.id + P' ∘ₗ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) v x⟫_ℂ ∂μ :=
  forall_integral_inner_id_add_eq fun u v ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPP', hPP']

/-- **The quadratic form of `1 + P' P`.** Let `P' : Γ(F) → Γ(E)` be a formal adjoint of
`P : Γ(E) → Γ(F)`, both classical pseudodifferential operators of order `m ≥ 0`. Every `f` in the
domain `H^{2 m}(M; E)` of the realization `A` of `1 + P' P` in `L²(E, μ)` lies in the domain
`H^m(M; E)` of the realization `T` of `P`, and `Re ⟪A f, f⟫ = ‖f‖² + ‖T f‖²`. -/
theorem re_inner_sectionChartSobolevRealization_id_add_comp (hm : 0 ≤ m) (hmm : 0 ≤ m + m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm).domain) :
    ∃ hf : (f : LpSection ℂ V E 2 μ) ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ
        he' φ t' χ hχ b' hφ hχφ P hm).domain,
      RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P' ∘ₗ P) hmm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ =
        ‖(f : LpSection ℂ V E 2 μ)‖ ^ 2 +
          ‖sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
            ⟨f, hf⟩‖ ^ 2 := by
  obtain ⟨hf₁, hRf⟩ := sectionChartSobolevRealization_id_add_apply hμ he ψ t ρ hρ b hψ hρψ hmm
    (comp_mem_sectionClassicalPseudodifferentialOperators hP' hP) f
  obtain ⟨hf, hPf, hcomp⟩ := sectionChartSobolevRealization_comp_apply hμ he ψ t ρ hρ b hψ hρψ he'
    φ t' χ hχ b' hφ hχφ hm he ψ t ρ hρ b hψ hρψ hm hmm hP hP' rfl ⟨f, hf₁⟩
  refine ⟨hf, ?_⟩
  -- `⟪P' (P f), f⟫ = ⟪P f, P f⟫`, since the realizations of `P'` and `P` are formally adjoint.
  have hadj := isFormalAdjoint_sectionChartSobolevRealization hμ he' φ t' χ hχ b' hφ hχφ he ψ t ρ
    hρ b hψ hρψ hm hP' hP
    (ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPP') ⟨_, hPf⟩ ⟨f, hf⟩
  rw [hRf, inner_add_left, ← hcomp, hadj, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

omit [ContinuousFiberNorm W F] in
/-- **`1 + P' P` has a self-adjoint realization.** On a compact manifold, let `E`, `F` be bundles
with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an elliptic classical pseudodifferential operator
of order `m` with `2 m` a positive natural number, and `P' : Γ(F) → Γ(E)` a formal adjoint of `P`.
The realization of `1 + P' P` in `L²(E, μ)`, with domain `H^{2 m}(M; E)`, is self-adjoint. -/
theorem IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp
    (hmm : 0 ≤ m + m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) :
    IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm) :=
  (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP' hk
    ).isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hmm hE
    (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE
      hF hP hPP' (hk.trans (Nat.cast_succ k).symm))
    (forall_integral_inner_id_add_comp_eq hPP')

omit [ContinuousFiberNorm W F] in
/-- **`1 + P' P` has compact resolvent.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp`, the
realization of `1 + P' P` in `L²(E, μ)` has compact resolvent. -/
theorem IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp
    (hmm : 0 ≤ m + m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm).HasCompactResolvent :=
  (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP' hk
    ).hasCompactResolvent_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ hE
    (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE
      hF hP hPP' (hk.trans (Nat.cast_succ k).symm))
    (by rw [hk]; positivity) (forall_integral_inner_id_add_comp_eq hPP')

omit [ContinuousFiberNorm W F] in
/-- **`1 + P' P` is bounded below by `1`.** Let `P' : Γ(F) → Γ(E)` be a formal adjoint of
`P : Γ(E) → Γ(F)`, both classical pseudodifferential operators of order `m`. The realization `A` of
`1 + P' P` in `L²(E, μ)`, with domain `H^{2 m}(M; E)`, satisfies `‖f‖² ≤ Re ⟪A f, f⟫`. -/
theorem norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp (hmm : 0 ≤ m + m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm).domain) :
    ‖(f : LpSection ℂ V E 2 μ)‖ ^ 2 ≤
      RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (LinearMap.id + P' ∘ₗ P) hmm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ :=
  norm_sq_le_re_inner_sectionChartSobolevRealization_id_add hmm
    (comp_mem_sectionClassicalPseudodifferentialOperators hP' hP)
    (ContMDiffSection.re_integral_inner_comp_nonneg_of_forall_integral_inner_eq hPP') f

omit [ContinuousFiberNorm W F] in
/-- **`1 + P' P` is nonnegative.** Under the hypotheses of
`TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp`, the realization `A` of
`1 + P' P` in `L²(E, μ)` satisfies `0 ≤ Re ⟪A f, f⟫`, the positivity hypothesis of its spectral
powers. -/
theorem re_inner_nonneg_sectionChartSobolevRealization_id_add_comp (hmm : 0 ≤ m + m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm).domain) :
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ :=
  (sq_nonneg _).trans
    (norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp hmm hP hP' hPP' f)

omit [ContinuousFiberNorm W F] in
/-- **`1 + P' P` has an injective realization.** Under the hypotheses of
`TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp`, the realization of
`1 + P' P` in `L²(E, μ)` has trivial kernel. -/
theorem ker_sectionChartSobolevRealization_id_add_comp (hmm : 0 ≤ m + m)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm).ker = ⊥ :=
  ker_sectionChartSobolevRealization_id_add hmm
    (comp_mem_sectionClassicalPseudodifferentialOperators hP' hP)
    (ContMDiffSection.re_integral_inner_comp_nonneg_of_forall_integral_inner_eq hPP')

end TauCeti
