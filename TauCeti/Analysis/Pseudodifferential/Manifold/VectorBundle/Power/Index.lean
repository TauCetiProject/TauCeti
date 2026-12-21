/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp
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
gives Fredholm maps `P A^{-σ} : H^{τ d}(M; E) → H^{(σ + τ) d - m}(M; F)` and
`P A^σ : H^{(σ + τ) d}(M; E) → H^{τ d - m}(M; F)` with the index of `P`
(`exists_index_sectionChartSobolevExtension_comp_negPow_eq`,
`exists_index_sectionChartSobolevExtension_comp_negPow_symm_eq`). They shift the Sobolev degree by
`m - σ d` and `m + σ d`; for `σ d = m - 1` or `σ d = 1 - m` the shift is `1`. Only these
statements on the Sobolev scale are proved here; this file does not show that the composites are
classical pseudodifferential operators of order `m ∓ σ d`. Since the right factor is an
isomorphism, the kernel and the cokernel of the composite are those of `P` transported through
it, which is finer than the equality of indices for the composites with an arbitrary elliptic
operator of positive scalar principal symbol (`exists_index_sectionChartSobolevExtension_eq`).

The second part concerns a formal adjoint `P' : Γ(F) → Γ(E)` of `P` for `μ` and smooth Hermitian
metrics, when `2 m` is a positive integer. The realization `A` of `1 + P' P` in `L²(E, μ)` is then
self-adjoint, bounded below by `1`, injective and has compact resolvent (see
`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.IdAddComp`). Hence
`P A^{-1/2} : H^{2 τ m}(M; E) → H^{2 τ m}(M; F)`, which does not shift the Sobolev degree, is
Fredholm with the index of `P`
(`exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_eq` in the namespace
`TauCeti.IsSectionClassicalElliptic`).

The second normalization composes this further on the right with a positive power `A^σ`, where
`A` again denotes, as in the first paragraph, the realization of a strictly positive elliptic
operator `Q : Γ(E) → Γ(E)`, now of order `d > 0`. Both `(1 + P' P)^{-1/2}`
and `A^{-σ}` extend to isomorphisms on the whole Sobolev scale, `H^r(M; E) ≃ H^{r + m}(M; E)` and
`H^r(M; E) ≃ H^{r + σ d}(M; E)` for every real `r`
(`exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow` in the namespace
`TauCeti.IsSectionClassicalElliptic`). So the right factor
`(1 + P' P)^{-1/2} A^σ : H^{r + σ d}(M; E) ≃ H^{r + m}(M; E)` is an isomorphism, and
`P (1 + P' P)^{-1/2} A^σ : H^{r + σ d}(M; E) → H^r(M; F)` is Fredholm with the index of `P`
(`exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_comp_negPow_symm_eq` in the
namespace `TauCeti.IsSectionClassicalElliptic`). The typical case is the positive connection
Laplacian `L = 1 + ∇*∇` of a metric connection on a closed Riemannian manifold, of order `d = 2`,
which satisfies the hypotheses on `Q`
(`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian`), with `σ = 1/2`:
then `P (1 + P' P)^{-1/2} L^{1/2} : H^{r + 1}(M; E) → H^r(M; F)` shifts the Sobolev degree by `1`.
As above, this file does not show that the composite is a classical pseudodifferential operator;
that is `exists_mem_sectionClassicalPseudodifferentialOperators_comp_negPow_id_add_comp_comp_posPow`
in `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Normalization`.

Atiyah and Singer use these two normalizations to prepare the factors of an external product of
elliptic operators. There the principal symbols must moreover satisfy `σ_P* σ_P = |ξ|²` and
`σ_P σ_P* = |ξ|²`; this file proves only the index statements, not that symbol condition. The
symbol condition for the second normalization is
`exists_sectionClassicalPrincipalSymbol_comp_negPow_id_add_comp_comp_posPow_eq_smul` in the same
file `Power.Normalization` (both names are in the namespace `TauCeti.IsSectionClassicalElliptic`).

## Main results

In the namespace `TauCeti.IsSectionClassicalElliptic`:

* `isFredholm_sectionChartSobolevExtension_comp_equiv_and_index_eq`: `P L : X → H^{a - m}(M; F)`
  is Fredholm with the index of `P` for every isomorphism `L : X ≃ H^a(M; E)`.
* `exists_index_sectionChartSobolevExtension_comp_negPow_eq`:
  `P A^{-σ} : H^{τ d}(M; E) → H^{(σ + τ) d - m}(M; F)` is Fredholm with the index of `P`.
* `exists_index_sectionChartSobolevExtension_comp_negPow_symm_eq`:
  `P A^σ : H^{(σ + τ) d}(M; E) → H^{τ d - m}(M; F)` is Fredholm with the index of `P`.
* `exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_eq`:
  `P (1 + P' P)^{-1/2} : H^{2 τ m}(M; E) → H^{2 τ m}(M; F)` is Fredholm with the index of `P`.
* `exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_comp_negPow_symm_eq`:
  `P (1 + P' P)^{-1/2} A^σ : H^{r + σ d}(M; E) → H^r(M; F)` is Fredholm with the index of `P`,
  for every real `r`.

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
  (hd : 0 ≤ d)
  (hA : IsSelfAdjoint
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd))
  (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
    hd).HasCompactResolvent)
  (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
    Q hd).domain,
    0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd
      u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E] in
/-- **Composing with an isomorphism keeps the index.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`. For real `a`
and an isomorphism `L : X ≃ H^a(M; E)`, the composite `P L : X → H^{a - m}(M; F)` is Fredholm,
with the index of the extension `H^s(M; E) → H^{s - m}(M; F)` of `P` for every real `s`. -/
theorem IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension_comp_equiv_and_index_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {a : ℝ} (L : X ≃L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b a) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P a (a - m) ∘L
        L.toContinuousLinearMap).IsFredholm ∧
      ∀ s, (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P a (a - m) ∘L
          L.toContinuousLinearMap).index =
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  refine ⟨(hPe.isFredholm_sectionChartSobolevExtension hP hψ hρψ hφ hχφ a).comp L.isFredholm,
    fun s ↦ ?_⟩
  rw [ContinuousLinearMap.index_comp_equiv]
  exact hPe.index_sectionChartSobolevExtension_eq hP hψ hρψ hφ hχφ s a

include hpos

/-- **Lowering the order by `A^{-σ}` keeps the index.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, and let
`Q : Γ(E) → Γ(E)` be elliptic of order `d ≥ 0` with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent. For real `σ, τ ≥ 0`, let
`L : H^{τ d}(M; E) ≃ H^{(σ + τ) d}(M; E)` be the isomorphism given by `A^{-σ}`. Then
`P A^{-σ} : H^{τ d}(M; E) → H^{(σ + τ) d - m}(M; F)`, which shifts the Sobolev degree by
`m - σ d`, is Fredholm with the index of `P`. -/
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
  exact ⟨L, hL, hPe.isFredholm_sectionChartSobolevExtension_comp_equiv_and_index_eq (t' := t')
    (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ L⟩

/-- **Raising the order by `A^σ` keeps the index.** On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m`, and let
`Q : Γ(E) → Γ(E)` be elliptic of order `d ≥ 0` with a strictly positive self-adjoint realization
`A` in `L²(E, μ)` that has compact resolvent. For real `σ, τ ≥ 0`, let
`L : H^{τ d}(M; E) ≃ H^{(σ + τ) d}(M; E)` be the isomorphism given by `A^{-σ}`, whose inverse is
`A^σ`. Then `P A^σ : H^{(σ + τ) d}(M; E) → H^{τ d - m}(M; F)`, which shifts the Sobolev degree by
`m + σ d`, is Fredholm with the index of `P`. -/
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
  exact ⟨L, hL, hPe.isFredholm_sectionChartSobolevExtension_comp_equiv_and_index_eq (t' := t')
    (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ L.symm⟩

end Power

/-! ### The normalization `P (1 + P' P)^{-1/2}` -/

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

/-- **The normalization `P (1 + P' P)^{-1/2}` keeps the index.** On a compact manifold, let `E`,
`F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an elliptic classical
pseudodifferential operator of order `m` with `2 m` a positive natural number, and
`P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Let `A` be the realization of `1 + P' P` in
`L²(E, μ)`, and for real `τ ≥ 0` let `L : H^{2 τ m}(M; E) ≃ H^{(2 τ + 1) m}(M; E)` be the
isomorphism given by `A^{-1/2}`. Then `P A^{-1/2} : H^{2 τ m}(M; E) → H^{2 τ m}(M; F)`, which does
not shift the Sobolev degree, is Fredholm with the index of `P`. -/
theorem
    IsSectionClassicalElliptic.exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_eq
    (hmm : 0 ≤ m + m)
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
          (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
          (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
          2⁻¹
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
  exact hPe.exists_index_sectionChartSobolevExtension_comp_negPow_eq hmm _ _
    (re_inner_nonneg_sectionChartSobolevRealization_id_add_comp hmm hP hP' hPP')
    hP hφ hχφ
    (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE
      hF hP hPP' (hk.trans (Nat.cast_succ k).symm))
    (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP' hk)
    (ker_sectionChartSobolevRealization_id_add_comp hmm hP hP' hPP') 2⁻¹ τ

namespace IsSectionClassicalElliptic

/-- **The second normalization `P (1 + P' P)^{-1/2} A^σ` keeps the index.** On a compact manifold,
let `E`, `F` be bundles with smooth Hermitian metrics, `P : Γ(E) → Γ(F)` an elliptic classical
pseudodifferential operator of order `m` with `2 m` a positive natural number, and
`P' : Γ(F) → Γ(E)` a formal adjoint of `P`. Let `Q : Γ(E) → Γ(E)` be elliptic of order `d > 0`
with a strictly positive self-adjoint realization `A` in `L²(E, μ)` that has compact resolvent,
such as `1 + ∇*∇` for a metric connection `∇` (with `d = 2`). For real `σ ≥ 0` and every real `r`,
let `L : H^r(M; E) ≃ H^{r + m}(M; E)` and `L' : H^r(M; E) ≃ H^{r + σ d}(M; E)` be the isomorphisms
extending the spectral powers `(1 + P' P)^{-1/2}` and `A^{-σ}` from smooth sections. Then the
right factor `L L'⁻¹ : H^{r + σ d}(M; E) ≃ H^{r + m}(M; E)`, which extends
`(1 + P' P)^{-1/2} A^σ`, is an isomorphism, and
`P (1 + P' P)^{-1/2} A^σ : H^{r + σ d}(M; E) → H^r(M; F)` is Fredholm with the index of `P`.
For `Q = 1 + ∇*∇` and `σ = 1/2` this is the normalization `P (1 + P' P)^{-1/2} (1 + ∇*∇)^{1/2}`,
from `H^{r + 1}(M; E)` to `H^r(M; F)`. -/
theorem
    exists_index_sectionChartSobolevExtension_comp_negPow_id_add_comp_comp_negPow_symm_eq
    (hmm : 0 ≤ m + m)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1) (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {d : ℝ}
    (hd : 0 < d)
    (hA : IsSelfAdjoint
      (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q hd.le))
    (h : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hd.le).HasCompactResolvent)
    (hpos : ∀ u : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
      Q hd.le).domain,
      0 ≤ RCLike.re ⟪sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
        hd.le u, (u : LpSection ℂ V E 2 μ)⟫_ℂ)
    (hker : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
      hd.le).ker = ⊥)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators d) (hQe : IsSectionClassicalElliptic d Q)
    (σ : ℝ≥0) (r : ℝ) :
    ∃ (L : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + (2⁻¹ : ℝ≥0) * (m + m)))
      (L' : sectionChartSobolevSpace he ψ t ρ hρ b r ≃L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b (r + σ * d)),
      (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 μ v =
            (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
              (LinearMap.id + P' ∘ₗ P) hmm).negPow
              (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
              (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP'
                hk) 2⁻¹ (ContMDiffSection.toLp 2 μ u) →
          L (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + (2⁻¹ : ℝ≥0) * (m + m)) v) ∧
      (∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        ContMDiffSection.toLp 2 μ v =
            (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ Q
              hd.le).negPow hA h σ (ContMDiffSection.toLp 2 μ u) →
          L' (toSectionChartSobolevSpace he ψ t ρ hρ b r u) =
            toSectionChartSobolevSpace he ψ t ρ hρ b (r + σ * d) v) ∧
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P
          (r + (2⁻¹ : ℝ≥0) * (m + m)) (r + (2⁻¹ : ℝ≥0) * (m + m) - m) ∘L
            (L'.symm.trans L).toContinuousLinearMap).IsFredholm ∧
      ∀ s, (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P
          (r + (2⁻¹ : ℝ≥0) * (m + m)) (r + (2⁻¹ : ℝ≥0) * (m + m) - m) ∘L
            (L'.symm.trans L).toContinuousLinearMap).index =
        (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  have hm : 0 < m + m := hk ▸ k.cast_add_one_pos
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE hF
    hP hPP'
  obtain ⟨L, hL⟩ := (hPe.id_add_comp_of_forall_integral_inner_eq hμ hE hF hP hPP' hk
    ).exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow (t := t)
    (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ) hm
    (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
    (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp hmm hE hF hP hPP' hk)
    (re_inner_nonneg_sectionChartSobolevRealization_id_add_comp hmm hP hP' hPP')
    (ker_sectionChartSobolevRealization_id_add_comp hmm hP hP' hPP')
    (id_add_comp_mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE
      hF hP hPP' (hk.trans (Nat.cast_succ k).symm)) 2⁻¹ r
  obtain ⟨L', hL'⟩ :=
    hQe.exists_continuousLinearEquiv_toSectionChartSobolevSpace_eq_of_toLp_eq_negPow hd hA h hpos
      hker hQ σ r
  exact ⟨L, L', hL, hL', hPe.isFredholm_sectionChartSobolevExtension_comp_equiv_and_index_eq
    (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ hφ hχφ (L'.symm.trans L)⟩

end IsSectionClassicalElliptic

end OneAddComp

end TauCeti
