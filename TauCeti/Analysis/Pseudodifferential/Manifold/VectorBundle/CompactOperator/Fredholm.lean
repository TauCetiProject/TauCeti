/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.Composition
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous.Comp

/-!
# Elliptic operators in the norm closure of the pseudodifferential operators

Let `E` and `F` be smooth complex vector bundles of finite rank over a compact manifold `M`
modelled on `ℝⁿ`. The classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m` extend to
bounded operators `H^s(M; E) → H^{s - m}(M; F)`, and their closure `𝒫^m_s` in the operator norm
(`TauCeti.sectionClassicalPseudodifferentialOperatorClosure`) carries a continuous homogeneous
principal symbol (`TauCeti.sectionClassicalClosurePrincipalSymbol`). This file proves that an
operator `T ∈ 𝒫^m_s` whose symbol `σ(T)(x, ξ) : E_x → F_x` is bijective at every nonzero covector
has a parametrix in `𝒫^{-m}_{s - m}` and is therefore Fredholm, and that being Fredholm and the
index depend only on the symbol.

The symbol map is multiplicative, surjective, and vanishes exactly on the compact operators. So an
operator with symbol `σ(T)⁻¹` inverts `T` modulo compact operators, and `T` is Fredholm by
Atkinson's theorem. No operator in this argument has to be a pseudodifferential operator itself:
the symbols are only continuous.

## Main results

* `exists_isCompactOperator_comp_sub_one_of_bijective_sectionClassicalClosurePrincipalSymbol`:
  an operator in the closure with invertible symbol has a two-sided inverse modulo compact
  operators, which lies in the closure of the operators of the opposite order.
* `TauCeti.isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol`: an operator in the
  closure with invertible symbol is Fredholm.
* `TauCeti.isFredholm_and_index_eq_of_sectionClassicalClosurePrincipalSymbol_eq`: an operator in the
  closure with the symbol of a Fredholm operator is Fredholm, with the same index.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.2), and §6.
-/

public section

noncomputable section

open Bundle Set
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι κ ν τ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis τ ℂ W}
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {m s q : ℝ} (hq : q = s - m)

/-! ### Operators with invertible symbols -/

/-- An operator in the closure of the operators of order `m₀ = 0` whose symbol is the identity at
the nonzero covectors is the identity up to a compact operator. The order is a variable because
compositions have order `m' + m`, which is `0` only up to a propositional equality. -/
private theorem isCompactOperator_sub_one_of_symbol_eq_id {m₀ : ℝ} (hm₀ : m₀ = 0)
    (hs : s = s - m₀)
    (T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he ψ t ρ hρ b hψ hρψ m₀ s
      hs)
    (hT : ∀ x ξ, ξ ≠ 0 → (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he ψ t ρ hρ b hψ hρψ
      hψ hρψ m₀ s hs T).val x ξ = LinearMap.id) :
    IsCompactOperator (T.val - 1 : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b s) := by
  subst hm₀
  refine (sectionClassicalClosurePrincipalSymbol_eq_zero_iff_isCompactOperator hψ hρψ hψ hρψ 0 s hs
    (T := T - ⟨1, one_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ⟩)).1 ?_
  rw [map_sub, sub_eq_zero]
  refine Subtype.ext (funext₂ fun x ξ ↦ ?_)
  by_cases hξ : ξ = 0
  · rw [hξ, (mem_continuousSectionHomogeneousCotangentSymbols_iff.1 (Subtype.property _)).1,
      (mem_continuousSectionHomogeneousCotangentSymbols_iff.1 (Subtype.property _)).1]
  · rw [hT x ξ hξ, sectionClassicalClosurePrincipalSymbol_one hψ hρψ x hξ]

variable {T : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ
  hρψ m s hq}

/-- **A parametrix in the closure.** Let `T : H^s(M; E) → H^q(M; F)`, `q = s - m`, lie in the
closure of the operators of order `m`, with symbol `σ(T)(x, ξ) : E_x → F_x` bijective at every
nonzero covector. Then there is an operator `S : H^q(M; F) → H^s(M; E)` in the closure of the
operators of order `-m` such that `S ∘ T - 1` and `T ∘ S - 1` are compact. -/
theorem exists_isCompactOperator_comp_sub_one_of_bijective_sectionClassicalClosurePrincipalSymbol
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b
      he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq T).val x ξ)) :
    ∃ S ∈ sectionClassicalPseudodifferentialOperatorClosure he' φ t' χ hχ b' he ψ t ρ hρ b hφ hχφ
        (-m) q (show s = q - -m by linarith),
      IsCompactOperator (S ∘L T.val - 1 : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he ψ t ρ hρ b s) ∧
      IsCompactOperator (T.val ∘L S - 1 : sectionChartSobolevSpace he' φ t' χ hχ b' q →L[ℂ]
        sectionChartSobolevSpace he' φ t' χ hχ b' q) := by
  have ha :=
    sectionSymbolInverse_mem_continuousSectionHomogeneousCotangentSymbols (Subtype.property _) hT
  have hq' : s = q - -m := by linarith
  obtain ⟨S, hS⟩ := sectionClassicalClosurePrincipalSymbol_surjective (he := he') (ψ := φ) (t := t')
    (hρ := hχ) (b := b') (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) hφ hχφ hψ hρψ (-m) q
    hq' ⟨_, ha⟩
  have hSσ := congrArg Subtype.val hS
  refine ⟨S.val, S.property,
    isCompactOperator_sub_one_of_symbol_eq_id hψ hρψ (neg_add_cancel m) (by linarith)
      ⟨S.val ∘L T.val, comp_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ hφ hχφ hq
        hq' S.property T.property⟩ fun x ξ hξ ↦ ?_,
    isCompactOperator_sub_one_of_symbol_eq_id hφ hχφ (add_neg_cancel m) (by linarith)
      ⟨T.val ∘L S.val, comp_mem_sectionClassicalPseudodifferentialOperatorClosure hφ hχφ hψ hρψ hq'
        hq T.property S.property⟩ fun x ξ hξ ↦ ?_⟩
  · rw [sectionClassicalClosurePrincipalSymbol_comp hψ hρψ hφ hχφ hq hq' hψ hρψ, hSσ]
    exact sectionSymbolInverse_comp_self hξ (hT x ξ hξ)
  · rw [sectionClassicalClosurePrincipalSymbol_comp hφ hχφ hψ hρψ hq' hq hφ hχφ, hSσ]
    exact self_comp_sectionSymbolInverse hξ (hT x ξ hξ)

/-- **Operators with invertible symbols are Fredholm.** An operator `T : H^s(M; E) → H^q(M; F)`,
`q = s - m`, in the norm closure of the classical pseudodifferential operators of order `m` whose
symbol `σ(T)(x, ξ) : E_x → F_x` is bijective at every nonzero covector is Fredholm. -/
theorem isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol
    (hT : ∀ x ξ, ξ ≠ 0 → Function.Bijective ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b
      he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq T).val x ξ)) :
    T.val.IsFredholm := by
  obtain ⟨S, -, hST, hTS⟩ :=
    exists_isCompactOperator_comp_sub_one_of_bijective_sectionClassicalClosurePrincipalSymbol hψ hρψ
      hφ hχφ hq hT
  exact .of_isCompactOperator_comp_sub_one hST hTS

/-! ### Dependence on the symbol -/

variable {T' : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ
  hρψ m s hq}

/-- **Fredholmness and the index depend only on the symbol.** If `T` and `T'` in the closure of the
operators of order `m` have the same symbol and `T` is Fredholm, then `T'` is Fredholm, with the
same index as `T`. -/
theorem isFredholm_and_index_eq_of_sectionClassicalClosurePrincipalSymbol_eq
    (hT : T.val.IsFredholm)
    (h : sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T' =
      sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T) :
    T'.val.IsFredholm ∧ T'.val.index = T.val.index := by
  have hK : IsCompactOperator (T'.val - T.val) :=
    (sectionClassicalClosurePrincipalSymbol_eq_zero_iff_isCompactOperator hψ hρψ hφ hχφ m s hq
      (T := T' - T)).1 (by rw [map_sub, h, sub_self])
  exact ⟨hT.of_isCompactOperator_sub hK,
    by simpa using ContinuousLinearMap.index_add_of_isCompactOperator hT hK⟩

end TauCeti
