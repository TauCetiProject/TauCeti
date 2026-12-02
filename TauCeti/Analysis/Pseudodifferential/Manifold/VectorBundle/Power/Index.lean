/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power

/-!
# Changing the order of an elliptic operator by spectral powers keeps its index

Let `M` be a compact manifold modelled on `ℝⁿ`, `μ` a finite measure on `M` with a smooth positive
density, `E` a smooth complex vector bundle with Hermitian fibres, and `P : Γ(E) → Γ(F)` an
elliptic classical pseudodifferential operator of order `m`. Let `Q : Γ(E) → Γ(E)` be elliptic of
order `d ≥ 0`, with a realization `A` in `L²(E, μ)` that is self-adjoint, strictly positive and has
compact resolvent, such as `1 + ∇*∇` for a metric connection `∇`. Its spectral powers restrict to
isomorphisms `A^{-σ} : H^{τ d}(M; E) ≃ H^{(σ + τ) d}(M; E)` for `σ, τ ≥ 0`
(`exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow`; the names in this paragraph
are in the namespace `TauCeti.IsSectionClassicalElliptic`). Composing `P` with them on the right
changes its order to `m - σ d` or `m + σ d` without changing its index
(`exists_index_sectionChartSobolevExtension_comp_negPow_eq`,
`exists_index_sectionChartSobolevExtension_comp_negPow_symm_eq`).
For `σ d = m - 1` or `σ d = 1 - m` this normalizes the order of `P` to `1`. Since the right factor
is an isomorphism, the kernel and the cokernel of the composite are those of `P` transported
through it, which is finer than the equality of indices for the composites with an arbitrary
elliptic operator of positive scalar principal symbol
(`exists_index_sectionChartSobolevExtension_eq`).

The second part concerns a formal adjoint `P' : Γ(F) → Γ(E)` of `P` for `μ` and smooth Hermitian
metrics, when `2 m` is a positive integer. The operator `1 + P' P` is then a formally self-adjoint
elliptic classical pseudodifferential operator of order `2 m`
(`TauCeti.id_add_comp_mem_sectionClassicalPseudodifferentialOperators`,
`TauCeti.IsSectionClassicalElliptic.id_add_comp`, `TauCeti.integral_inner_id_add_comp_apply`). Its
realization `A` in `L²(E, μ)` satisfies `Re ⟪A f, f⟫ = ‖f‖² + ‖P f‖²`
(`TauCeti.re_inner_sectionChartSobolevRealization_id_add_comp`), so it is self-adjoint, bounded
below by `1` and has compact resolvent and trivial kernel. Hence `P (1 + P' P)^{-1/2}` is an
operator of order `0` with the index of `P`
(`exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_eq` in the namespace
`TauCeti.IsSectionClassicalElliptic`).
These two normalizations prepare elliptic operators for the external product of two elliptic
operators, whose principal symbols are required to satisfy `σ_P* σ_P = |ξ|²` and
`σ_P σ_P* = |ξ|²`.

## Main results

In the namespace `TauCeti.IsSectionClassicalElliptic`:

* `exists_index_sectionChartSobolevExtension_comp_negPow_eq`:
  `P A^{-σ} : H^{τ d}(M; E) → H^{(σ + τ) d - m}(M; F)` is Fredholm with the index of `P`.
* `exists_index_sectionChartSobolevExtension_comp_negPow_symm_eq`:
  `P A^σ : H^{(σ + τ) d}(M; E) → H^{τ d - m}(M; F)` is Fredholm with the index of `P`.
* `isSelfAdjoint_sectionChartSobolevRealization_id_add_comp`,
  `hasCompactResolvent_sectionChartSobolevRealization_id_add_comp`: the realization of `1 + P' P`
  is self-adjoint with compact resolvent.
* `exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_eq`:
  `P (1 + P' P)^{-1/2}` has order `0` and the index of `P`.

In the namespace `TauCeti`:

* `re_inner_sectionChartSobolevRealization_id_add_comp`: the quadratic form of `1 + P' P`.
* `norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp`,
  `ker_sectionChartSobolevRealization_id_add_comp`: the realization of `1 + P' P` is bounded below
  by `1` and injective.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, (6.3) (invariance of the index under change of order) and §9 (the normalization of
  the factors of an external product).
* M. A. Shubin, *Pseudodifferential Operators and Spectral Theory*, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace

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

/-! ### Composition with the powers of a strictly positive operator -/

section Power

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ν μ' : Type*} [Fintype ν] [Fintype μ'] {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ' ℂ W}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {d : ℝ}
  {hd : 0 ≤ d}
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hd).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    Q hd).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)

include hpos

/-- **Lowering the order by `A^{-σ}` keeps the index.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, and let
`Q : Γ(E) → Γ(E)` be elliptic of order `d ≥ 0` with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent. For real `σ, τ ≥ 0`, let
`L : H^{τ d}(M; E) ≃ H^{(σ + τ) d}(M; E)` be the isomorphism given by `A^{-σ}`. Then
`P A^{-σ} : H^{τ d}(M; E) → H^{(σ + τ) d - m}(M; F)`, of order `m - σ d`, is Fredholm with the
index of `P`. -/
theorem IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_comp_negPow_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators d) (hQe : IsSectionClassicalElliptic d Q)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hd).ker = ⊥) (σ τ : ℝ≥0) :
    ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b (τ * d) ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b ((σ + τ : ℝ≥0) * d),
      (∀ x, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (mul_nonneg (σ + τ).coe_nonneg hd) (L x) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd).negPow
          hA h σ (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (mul_nonneg τ.coe_nonneg hd) x)) ∧
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P ((σ + τ : ℝ≥0) * d)
          ((σ + τ : ℝ≥0) * d - m) ∘L L.toContinuousLinearMap).IsFredholm ∧
      ∀ s, (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P ((σ + τ : ℝ≥0) * d)
          ((σ + τ : ℝ≥0) * d - m) ∘L L.toContinuousLinearMap).index =
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  obtain ⟨L, hL⟩ :=
    hQe.exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow hA h hpos hQ hker σ τ
  refine ⟨L, hL, (hPe.isFredholm_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ _).comp L.isFredholm, fun s ↦ ?_⟩
  rw [ContinuousLinearMap.index_comp_equiv]
  exact hPe.index_sectionChartSobolevExtension_eq (t := t) (hρ := hρ) (b := b) (t' := t')
    (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ s _

/-- **Raising the order by `A^σ` keeps the index.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, and let
`Q : Γ(E) → Γ(E)` be elliptic of order `d ≥ 0` with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent. For real `σ, τ ≥ 0`, let
`L : H^{τ d}(M; E) ≃ H^{(σ + τ) d}(M; E)` be the isomorphism given by `A^{-σ}`, whose inverse is
`A^σ`. Then `P A^σ : H^{(σ + τ) d}(M; E) → H^{τ d - m}(M; F)`, of order `m + σ d`, is Fredholm with
the index of `P`. -/
theorem IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_comp_negPow_symm_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators d) (hQe : IsSectionClassicalElliptic d Q)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hd).ker = ⊥) (σ τ : ℝ≥0) :
    ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b (τ * d) ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b ((σ + τ : ℝ≥0) * d),
      (∀ x, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (mul_nonneg (σ + τ).coe_nonneg hd) (L x) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd).negPow
          hA h σ (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (mul_nonneg τ.coe_nonneg hd) x)) ∧
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P (τ * d) (τ * d - m) ∘L
          L.symm.toContinuousLinearMap).IsFredholm ∧
      ∀ s, (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P (τ * d) (τ * d - m) ∘L
          L.symm.toContinuousLinearMap).index =
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  obtain ⟨L, hL⟩ :=
    hQe.exists_continuousLinearEquiv_sectionChartSobolevSpace_eq_negPow hA h hpos hQ hker σ τ
  refine ⟨L, hL, (hPe.isFredholm_sectionChartSobolevExtension (t := t) (hρ := hρ) (b := b)
    (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ _).comp L.symm.isFredholm, fun s ↦ ?_⟩
  rw [ContinuousLinearMap.index_comp_equiv]
  exact hPe.index_sectionChartSobolevExtension_eq (t := t) (hρ := hρ) (b := b) (t' := t')
    (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ s _

end Power

/-! ### The operator `1 + P' P` -/

section OneAddComp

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
  add_mem (sectionClassicalPseudodifferentialOperators_le k (by rw [hk, sub_self])
    id_mem_sectionClassicalPseudodifferentialOperators)
    (comp_mem_sectionClassicalPseudodifferentialOperators hP' hP)

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [ContinuousFiberNorm V E] [ContinuousFiberNorm W F] in
/-- **`1 + P' P` is elliptic.** If `P : Γ(E) → Γ(F)` and `P' : Γ(F) → Γ(E)` are elliptic classical
pseudodifferential operators of order `m` and `2 m` is a positive natural number, then `1 + P' P`
is elliptic of order `2 m`: the identity has lower order. -/
theorem IsSectionClassicalElliptic.id_add_comp
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P') {k : ℕ} (hk : m + m = k + 1) :
    IsSectionClassicalElliptic (m + m) (LinearMap.id + P' ∘ₗ P) := by
  rw [add_comm LinearMap.id, isSectionClassicalElliptic_add_iff
    (sectionClassicalPseudodifferentialOperators_le k (by rw [hk]; ring)
      id_mem_sectionClassicalPseudodifferentialOperators)]
  exact hP'e.comp hP' hP hPe

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F] in
/-- **`1 + P' P` is formally self-adjoint.** If `P' : Γ(F) → Γ(E)` is a formal adjoint of
`P : Γ(E) → Γ(F)` for `μ` and the Hermitian metrics, then `1 + P' P` is formally self-adjoint. -/
theorem integral_inner_id_add_comp_apply
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ∫ x, ⟪(LinearMap.id + P' ∘ₗ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) u x, v x⟫_ℂ ∂μ =
      ∫ x, ⟪u x, (LinearMap.id + P' ∘ₗ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) v x⟫_ℂ ∂μ := by
  rw [← ContMDiffSection.inner_toLp, ← ContMDiffSection.inner_toLp]
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, map_add, inner_add_left,
    inner_add_right]
  simp only [ContMDiffSection.inner_toLp]
  rw [ContMDiffSection.integral_inner_symm_of_forall_integral_inner_eq hPP', hPP']

/-- **The quadratic form of `1 + P' P`.** Let `P' : Γ(F) → Γ(E)` be a formal adjoint of
`P : Γ(E) → Γ(F)`, both classical pseudodifferential operators of order `m ≥ 0`. Every `f` in the
domain `H^{2 m}(M; E)` of the realization `A` of `1 + P' P` in `L²(E, μ)` lies in the domain
`H^m(M; E)` of the realization `T` of `P`, and `Re ⟪A f, f⟫ = ‖f‖² + ‖T f‖²`. -/
theorem re_inner_sectionChartSobolevRealization_id_add_comp {hm : 0 ≤ m} {hmm : 0 ≤ m + m}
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
    {hmm : 0 ≤ m + m}
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) :
    IsSelfAdjoint (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm) := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hP'e := (isSectionClassicalElliptic_iff_of_forall_integral_inner_eq hμ hE hF hP hPP').2 hPe
  exact (hPe.id_add_comp hP hP' hP'e hk).isSelfAdjoint_sectionChartSobolevRealization hμ he ψ t ρ
    hρ b hψ hρψ hmm hE (id_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP'
      (k := k + 1) (by rw [hk]; push_cast; ring))
    (integral_inner_id_add_comp_apply hPP')

omit [ContinuousFiberNorm W F] in
/-- **`1 + P' P` has compact resolvent.** Under the hypotheses of
`TauCeti.IsSectionClassicalElliptic.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp`, the
realization of `1 + P' P` in `L²(E, μ)` has compact resolvent. -/
theorem IsSectionClassicalElliptic.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp
    {hmm : 0 ≤ m + m}
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm).HasCompactResolvent := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hP'e := (isSectionClassicalElliptic_iff_of_forall_integral_inner_eq hμ hE hF hP hPP').2 hPe
  exact (hPe.id_add_comp hP hP' hP'e hk).hasCompactResolvent_sectionChartSobolevRealization hμ he ψ
    t ρ hρ b hψ hρψ hE (id_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP'
      (k := k + 1) (by rw [hk]; push_cast; ring))
    (by rw [hk]; positivity) (integral_inner_id_add_comp_apply hPP')

/-- **`1 + P' P` is bounded below by `1`.** Let `P' : Γ(F) → Γ(E)` be a formal adjoint of
`P : Γ(E) → Γ(F)`, both classical pseudodifferential operators of order `m`. The realization `A` of
`1 + P' P` in `L²(E, μ)`, with domain `H^{2 m}(M; E)`, satisfies `‖f‖² ≤ Re ⟪A f, f⟫`. -/
theorem norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp {hmm : 0 ≤ m + m}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (f : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm).domain) :
    ‖(f : LpSection ℂ V E 2 μ)‖ ^ 2 ≤
      RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
        (LinearMap.id + P' ∘ₗ P) hmm f, (f : LpSection ℂ V E 2 μ)⟫_ℂ := by
  -- Read `P` through some chart and frame data of `F`.
  obtain ⟨N, c, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  obtain ⟨hf, h⟩ := re_inner_sectionChartSobolevRealization_id_add_comp
    (e' := fun j ↦ chartAt (CoordinateSpace n) (c j))
    (he' := fun j ↦ IsManifold.chart_mem_maximalAtlas (c j)) (φ := φ)
    (t' := fun j ↦ trivializationAt W F (c j)) (hχ := hχ) (b' := Module.finBasis ℂ W) (hφ := hφ)
    (hχφ := hχφ) (hm := by linarith) hP hP' hPP' f
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- **`1 + P' P` has an injective realization.** Under the hypotheses of
`TauCeti.norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp`, the realization of
`1 + P' P` in `L²(E, μ)` has trivial kernel. -/
theorem ker_sectionChartSobolevRealization_id_add_comp {hmm : 0 ≤ m + m}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) :
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      (LinearMap.id + P' ∘ₗ P) hmm).ker = ⊥ := by
  refine LinearPMap.ker_eq_bot'.2 fun f hf ↦ ?_
  have h := norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp hP hP' hPP' f
  rw [hf, inner_zero_left, map_zero] at h
  exact Subtype.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    (le_antisymm h (sq_nonneg _))))

/-- **The normalization `P (1 + P' P)^{-1/2}` keeps the index.** On a compact manifold, let `E`,
`F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an elliptic classical
pseudodifferential operator of order `m` with `2 m` a positive natural number, and
`P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Let `A` be the realization of `1 + P' P` in
`L²(E, μ)`, and for real `τ ≥ 0` let `L : H^{2 τ m}(M; E) ≃ H^{(2 τ + 1) m}(M; E)` be the
isomorphism given by `A^{-1/2}`. Then `P A^{-1/2} : H^{2 τ m}(M; E) → H^{2 τ m}(M; F)`, of order
`0`, is Fredholm with the index of `P`. -/
theorem
    IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_eq
    {hmm : 0 ≤ m + m}
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (τ : ℝ≥0) :
    ∃ L : sectionChartSobolevSpace he ψ t ρ hρ b (τ * (m + m)) ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b ((2⁻¹ + τ : ℝ≥0) * (m + m)),
      (∀ x, sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
          (mul_nonneg (2⁻¹ + τ).coe_nonneg hmm) (L x) =
        (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P' ∘ₗ P) hmm).negPow
          (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp hE hF hP hPP' hk)
          (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp hE hF hP hPP' hk) 2⁻¹
          (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ
            (mul_nonneg τ.coe_nonneg hmm) x)) ∧
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P ((2⁻¹ + τ : ℝ≥0) * (m + m))
          ((2⁻¹ + τ : ℝ≥0) * (m + m) - m) ∘L L.toContinuousLinearMap).IsFredholm ∧
      ∀ s, (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P
          ((2⁻¹ + τ : ℝ≥0) * (m + m)) ((2⁻¹ + τ : ℝ≥0) * (m + m) - m) ∘L
            L.toContinuousLinearMap).index =
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  have hP'e := (isSectionClassicalElliptic_iff_of_forall_integral_inner_eq hμ hE hF hP hPP').2 hPe
  exact hPe.exists_index_sectionChartSobolevExtension_comp_negPow_eq _ _
    (fun u ↦ (sq_nonneg _).trans
      (norm_sq_le_re_inner_sectionChartSobolevRealization_id_add_comp hP hP' hPP' u))
    hP hφ hχφ (id_add_comp_mem_sectionClassicalPseudodifferentialOperators hP hP' (k := k + 1)
      (by rw [hk]; push_cast; ring)) (hPe.id_add_comp hP hP' hP'e hk)
    (ker_sectionChartSobolevRealization_id_add_comp hP hP' hPP') 2⁻¹ τ

end OneAddComp

end TauCeti
