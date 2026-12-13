/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Index
import TauCeti.Topology.VectorBundle.FiniteDimensional

/-!
# The index of the formal adjoint of an elliptic operator between bundles

Let `M` be a compact manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles of
finite rank over `M` whose fibres carry smooth real inner products invariant under multiplication
by `i`, the real parts of Hermitian metrics, and let `μ` be a measure on `M` with a smooth positive
density (`TauCeti.HasSmoothPositiveDensity`). Let `P : Γ(E) → Γ(F)` be an elliptic classical
pseudodifferential operator of order `m` and `P' : Γ(F) → Γ(E)` a formal adjoint of `P` for `μ`
and the fibre inner products (`LinearMap.IsFormalAdjoint`). This file proves the index formula of
Atiyah and Singer, §6, for the formal adjoint:

`index P' = -index P`

(`IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_neg_of_isFormalAdjoint`, in the
namespace `TauCeti`),
for the extensions `P : H^s(M; E) → H^{s - m}(M; F)` and `P' : H^u(M; F) → H^{u - m}(M; E)` and
all real `s`, `u`. In particular a formally self-adjoint elliptic operator has index `0`
(`IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_zero_of_isFormalAdjoint`, in the
namespace `TauCeti`).

## The argument

The formal adjoint `P'` is a classical pseudodifferential operator of order `m`
(`TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint`), elliptic since `P`
is (`TauCeti.isSectionClassicalElliptic_iff_of_isFormalAdjoint`), and the index is additive under
composition (`TauCeti.IsSectionClassicalElliptic.index_sectionChartSobolevExtension_comp`). So it
suffices that `P' ∘ P` has index `0`
(`TauCeti.index_sectionChartSobolevExtension_comp_eq_zero_of_isFormalAdjoint`).

Its principal symbol is `σ(P')(x, ξ) ∘ σ(P)(x, ξ)`, and `σ(P')` is the adjoint of `σ(P)` for the
fibre inner products (`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint`). Let
`a` be a smooth positive function on the nonzero covectors, homogeneous of degree `2m`, and `Λ` an
operator of order `2m` with principal symbol `a • 1`. For `τ ∈ [0, 1]`, the map
`L = (1 - τ) σ(P')(x, ξ) σ(P)(x, ξ) + τ a(x, ξ) • 1` satisfies

`⟪L v, v⟫ = (1 - τ) ‖σ(P)(x, ξ) v‖² + τ a(x, ξ) ‖v‖²`,

which is positive for `v ≠ 0` and `ξ ≠ 0`, since `σ(P)(x, ξ)` is injective. So the straight line
from the principal symbol of `P' ∘ P` to that of `Λ` consists of elliptic symbols, and `P' ∘ P` has
the index of `Λ` (`TauCeti.index_sectionChartSobolevExtension_eq_of_segment`), which is `0`
(`index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id`, in the
namespace `TauCeti`).

## Main results

* `TauCeti.index_sectionChartSobolevExtension_comp_eq_zero_of_isFormalAdjoint`:
  `P' ∘ P` has index `0`.
* `IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_neg_of_isFormalAdjoint`, in the
  namespace `TauCeti`: the index of the formal adjoint is minus the index of `P`.
* `IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_zero_of_isFormalAdjoint`, in the
  namespace `TauCeti`: formally self-adjoint elliptic operators have index `0`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the index of the adjoint, and the invariance of the index under
  homotopies of the symbol).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §19.2.
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ComplexOrder ContDiff Manifold Distributions RealInnerProductSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F]
  {m : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {κ ι ν ϖ : Type*} [Fintype κ] [Fintype ι] [Fintype ν] [Fintype ϖ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis ϖ ℂ W}

/-- At a nonzero covector `ξ`, every point `(1 - τ) σ(P')(x, ξ) σ(P)(x, ξ) + τ c • 1`, `τ ∈ [0, 1]`,
of the segment from the principal symbol of `P' ∘ P` to a positive multiple `c` of the identity is
bijective: `⟪L v, v⟫ = (1 - τ) ‖σ(P)(x, ξ) v‖² + τ c ‖v‖²` vanishes only at `v = 0`. -/
private theorem bijective_segment_sectionClassicalPrincipalSymbol_comp
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {c : ℂ} (hc : 0 < c)
    {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    Function.Bijective ((1 - (τ : ℂ)) •
        (sectionClassicalPrincipalSymbol m P' x ξ ∘ₗ sectionClassicalPrincipalSymbol m P x ξ) +
      (τ : ℂ) • (c • (LinearMap.id : E x →ₗ[ℂ] E x))) := by
  have := VectorBundle.finiteDimensional ℂ V E x
  obtain ⟨hc, hc'⟩ := Complex.pos_iff.1 hc
  set σP := sectionClassicalPrincipalSymbol m P x ξ
  set L := (1 - (τ : ℂ)) • (sectionClassicalPrincipalSymbol m P' x ξ ∘ₗ σP) +
    (τ : ℂ) • (c • LinearMap.id)
  have hsmul (r : ℝ) (v : E x) : (r : ℂ) • v = r • v := algebraMap_smul ℂ r v
  have hinner (v : E x) : ⟪L v, v⟫ = (1 - τ) * ‖σP v‖ ^ 2 + τ * c.re * ‖v‖ ^ 2 := by
    have hσ : ⟪sectionClassicalPrincipalSymbol m P' x ξ (σP v), v⟫ = ‖σP v‖ ^ 2 := by
      rw [real_inner_comm, ← inner_sectionClassicalPrincipalSymbol_eq_of_isFormalAdjoint hμ hE hF
        hP (.of_compactSpace P') hPP' x ξ v (σP v), real_inner_self_eq_norm_sq]
    have hcv : c • v = c.re • v := by
      rw [← hsmul, show (c.re : ℂ) = c from Complex.ext rfl (by simp [hc'])]
    simp only [L, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.id_apply, hcv, ← Complex.ofReal_one, ← Complex.ofReal_sub, hsmul,
      inner_add_left, real_inner_smul_left, hσ, real_inner_self_eq_norm_sq]
    ring
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun v hv ↦ ?_
    have h := hinner v
    rw [hv, inner_zero_left] at h
    have h₁ : 0 ≤ (1 - τ) * ‖σP v‖ ^ 2 := mul_nonneg (sub_nonneg.2 hτ.2) (sq_nonneg _)
    have h₂ : 0 ≤ τ * c.re * ‖v‖ ^ 2 := mul_nonneg (mul_nonneg hτ.1 hc.le) (sq_nonneg _)
    rcases hτ.1.eq_or_lt with hτ0 | hτ0
    · -- At `τ = 0`, `σ(P)(x, ξ) v = 0`, and `σ(P)(x, ξ)` is injective.
      subst hτ0
      have h₀ : ‖σP v‖ ^ 2 = 0 := by linarith
      exact (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x) ξ hξ).1
        ((norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h₀)).trans (map_zero σP).symm)
    · have : ‖v‖ ^ 2 = 0 :=
        le_antisymm (by nlinarith [mul_pos hτ0 hc]) (sq_nonneg _)
      simpa using this
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **`P' ∘ P` has index zero.** On a compact manifold, let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m` with a formal adjoint `P'` for a measure `μ` with
a smooth positive density and fibre inner products invariant under multiplication by `i`. Then the
extension of `P' ∘ P` to `H^s(M; E) → H^{s - (m + m)}(M; E)` has index `0`, for every real `s` and
any two choices of chart and frame data for `E`. -/
theorem index_sectionChartSobolevExtension_comp_eq_zero_of_isFormalAdjoint
    {ν₂ ϖ₂ : Type*} [Fintype ν₂] [Fintype ϖ₂]
    {e₂ : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ j, e₂ j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂ j).target, (e₂ j).open_target⟩, ℝ)} {t₂ : ν₂ → Trivialization V (π V E)}
    [∀ j, MemTrivializationAtlas (t₂ j)] {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂ j).baseSet} {b₂ : Module.Basis ϖ₂ ℂ V}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂ j).cutoffPullback (he₂ j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂ j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he₂ φ₂ t₂ χ₂ hχ₂ b₂ (P' ∘ₗ P) s
      (s - (m + m))).index = 0 := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace P') hPP'
  -- Reduce to the same data on both sides.
  rw [index_sectionChartSobolevExtension_congr_eq_of_mem (t := t) (hρ := hρ) (b := b) (t' := t)
    (hχ := hρ) (b' := b) (t₂ := t) (hρ₂ := hρ) (b₂ := b) (t₂' := t₂) (hχ₂ := hχ₂) (b₂' := b₂)
    (comp_mem_sectionClassicalPseudodifferentialOperators hP' hP) hψ hρψ hψ hρψ hψ hρψ hφ₂ hχφ₂
    le_rfl]
  -- A positive scalar symbol `a` of order `m + m`, and `Λ` with principal symbol `a • 1`.
  obtain ⟨A, -, hA⟩ :=
    exists_mem_classicalPseudodifferentialOperators_classicalPrincipalSymbol_pos (n := n) (M := M)
      (m + m)
  obtain ⟨Λ, hΛ, hΛσ⟩ :=
    exists_mem_sectionClassicalPseudodifferentialOperators_sectionClassicalPrincipalSymbol_eq
      (smul_id_mem_sectionHomogeneousCotangentSymbols (V := V) (E := E)
        (classicalPrincipalSymbol_mem_homogeneousCotangentSymbols (P := A)))
      isCompact_univ fun x hx ↦ (hx (Set.mem_univ x)).elim
  -- `P' ∘ P` is joined to `Λ` by a segment of elliptic symbols, and `Λ` has index `0`.
  rw [index_sectionChartSobolevExtension_eq_of_segment
      (comp_mem_sectionClassicalPseudodifferentialOperators hP' hP) hΛ ?_ hψ hρψ hψ hρψ s,
    index_sectionChartSobolevExtension_eq_zero_of_sectionClassicalPrincipalSymbol_eq_smul_id hΛ
      (classicalPrincipalSymbol_mem_homogeneousCotangentSymbols (P := A))
      (fun x ξ hξ ↦ Complex.mem_slitPlane_iff.2 (Or.inl (Complex.pos_iff.1 (hA x ξ hξ)).1))
      (fun x ξ ↦ by rw [hΛσ]) hψ hρψ hψ hρψ s]
  intro τ hτ x ξ hξ
  rw [hΛσ, sectionClassicalPrincipalSymbol_comp hP' hP]
  exact bijective_segment_sectionClassicalPrincipalSymbol_comp hμ hE hF hP hPe hPP' hξ
    (hA x ξ hξ) hτ

/-- **The index of the formal adjoint** (Atiyah and Singer, §6). On a compact manifold, let
`P : Γ(E) → Γ(F)` be an elliptic classical pseudodifferential operator of order `m` with a formal
adjoint `P'` for a measure `μ` with a smooth positive density and fibre inner products invariant
under multiplication by `i`. Then the extension `H^u(M; F) → H^{u - m}(M; E)` of `P'` has minus the
index of the extension `H^s(M; E) → H^{s - m}(M; F)` of `P`, for all real `s` and `u` and any
choices of chart and frame data for the two extensions. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_neg_of_isFormalAdjoint
    {κ₂ ι₂ ν₂ ϖ₂ : Type*} [Fintype κ₂] [Fintype ι₂] [Fintype ν₂] [Fintype ϖ₂]
    {e₂ : κ₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : κ₂ → Trivialization W (π W F)}
    [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : κ₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis ι₂ ℂ W}
    {e₂' : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
    {t₂' : ν₂ → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t₂' j)]
    {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet} {b₂' : Module.Basis ϖ₂ ℂ V}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hF : ∀ x (v w : F x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPP' : (P.restrictScalars ℝ).IsFormalAdjoint (P'.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1) (s u : ℝ) :
    (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' P' u (u - m)).index =
      -(sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m)).index := by
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_isFormalAdjoint hμ hE hF hP
    (.of_compactSpace P') hPP'
  -- Measure `P'` with the data of `P`, swapped.
  rw [index_sectionChartSobolevExtension_congr_eq_of_mem (t := t') (hρ := hχ) (b := b') (t' := t)
    (hχ := hρ) (b' := b) hP' hφ hχφ hψ₂ hρψ₂ hψ hρψ hφ₂ hχφ₂ le_rfl]
  have hP'e : IsSectionClassicalElliptic m P' :=
    (isSectionClassicalElliptic_iff_of_isFormalAdjoint hμ hE hF hP (.of_compactSpace P') hPP').2
      hPe
  -- `index (P' ∘ P) = index P' + index P`, and `P' ∘ P` has index `0`.
  have h := hP'e.index_sectionChartSobolevExtension_comp (t := t) (hρ := hρ) (b := b) (t' := t')
    (hχ := hχ) (b' := b') (t'' := t) (hσ := hρ) (b'' := b) hP' hP hPe hψ hρψ hφ hχφ hψ hρψ s
  have h₀ := index_sectionChartSobolevExtension_comp_eq_zero_of_isFormalAdjoint (t := t) (hρ := hρ)
    (b := b) (t₂ := t) (hχ₂ := hρ) (b₂ := b) hμ hE hF hP hPe hPP' hψ hρψ hψ hρψ s
  rw [show s - (m + m) = s - m - m by ring] at h₀
  rw [h₀] at h
  rw [hP'e.index_sectionChartSobolevExtension_eq hP' hφ hχφ hψ hρψ (s - m) u]
  omega

/-- **Formally self-adjoint elliptic operators have index zero.** On a compact manifold, let
`A : Γ(E) → Γ(E)` be an elliptic classical pseudodifferential operator of order `m` which is its own
formal adjoint for a measure `μ` with a smooth positive density and fibre inner products invariant
under multiplication by `i`. Then its extension `H^s(M; E) → H^{s - m}(M; E)` has index `0`, for
every real `s` and any two choices of chart and frame data for `E`. -/
theorem IsSectionClassicalElliptic.index_sectionChartSobolevExtension_eq_zero_of_isFormalAdjoint
    {ν₂ ϖ₂ : Type*} [Fintype ν₂] [Fintype ϖ₂]
    {e₂ : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ j, e₂ j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂ j).target, (e₂ j).open_target⟩, ℝ)} {t₂ : ν₂ → Trivialization V (π V E)}
    [∀ j, MemTrivializationAtlas (t₂ j)] {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂ j).baseSet} {b₂ : Module.Basis ϖ₂ ℂ V}
    {A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : ∀ x (v w : E x), ⟪Complex.I • v, Complex.I • w⟫ = ⟪v, w⟫)
    (hA : A ∈ sectionClassicalPseudodifferentialOperators m) (hAe : IsSectionClassicalElliptic m A)
    (hAA : (A.restrictScalars ℝ).IsFormalAdjoint (A.restrictScalars ℝ) μ)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂ j).cutoffPullback (he₂ j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂ j).symm y) = 1) (s : ℝ) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he₂ φ₂ t₂ χ₂ hχ₂ b₂ A s (s - m)).index = 0 := by
  have h := hAe.index_sectionChartSobolevExtension_eq_neg_of_isFormalAdjoint (t := t) (hρ := hρ)
    (b := b) (t' := t₂) (hχ := hχ₂) (b' := b₂) (t₂ := t) (hρ₂ := hρ) (b₂ := b) (t₂' := t₂)
    (hχ₂ := hχ₂) (b₂' := b₂) hμ hE hE hA hAA hψ hρψ hφ₂ hχφ₂ hψ hρψ hφ₂ hχφ₂ s s
  omega

end TauCeti
