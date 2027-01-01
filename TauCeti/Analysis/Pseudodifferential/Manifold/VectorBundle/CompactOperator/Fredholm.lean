/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CompactOperator.Composition
import TauCeti.Analysis.Normed.Operator.Compact.Parametrix
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous.Comp
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Continuous.Concentration

/-!
# Fredholm operators in the norm closure of the pseudodifferential operators

Let `E` and `F` be smooth complex vector bundles of finite rank over a compact manifold `M`
modelled on `ℝⁿ`. The classical pseudodifferential operators `Γ(E) → Γ(F)` of order `m` extend to
bounded operators `H^s(M; E) → H^{s - m}(M; F)`, and their closure `𝒫^m_s` in the operator norm
(`TauCeti.sectionClassicalPseudodifferentialOperatorClosure`) carries a continuous homogeneous
principal symbol (`TauCeti.sectionClassicalClosurePrincipalSymbol`). This file proves that
`T ∈ 𝒫^m_s` is Fredholm if and only if `σ(T)(x, ξ) : E_x → F_x` is bijective at every nonzero
covector, and that its index depends only on its symbol. In particular a classical
pseudodifferential operator is elliptic if and only if its extension to one Sobolev space is
Fredholm.

**Invertible symbols.** The symbol map is multiplicative, surjective, and vanishes exactly on the
compact operators. So an operator with symbol `σ(T)⁻¹` inverts `T` modulo compact operators, and `T`
is Fredholm by Atkinson's theorem. No operator in this argument has to be a pseudodifferential
operator itself: the symbols are only continuous.

**Inverses modulo compact operators.** Let `S ∘ T = 1 + K` with `K` compact and suppose
`σ(T)(x₀, ξ₀) ∘ L = 0` for an endomorphism `L` of `E_{x₀}`. There are operators `A_k ∈ 𝒫^0_s` with
symbol `L` at `(x₀, ξ₀)` such that `σ(T ∘ A_k) → 0` uniformly on the unit covectors
(`TauCeti.exists_concentrating_mem_sectionHomogeneousCotangentSymbols`). The distance from `T ∘ A_k`
to the compact operators then tends to `0`, and so does that from `A_k = S ∘ T ∘ A_k - K ∘ A_k`.
But the latter bounds the size of `σ(A_k)(x₀, ξ₀) = L`, so `L = 0`, and `σ(T)(x₀, ξ₀)` is injective.
The same argument on the other side shows that it is surjective if `T ∘ S - 1` is compact. A
Fredholm operator has a two-sided inverse modulo compact operators.

## Main results

* `exists_isCompactOperator_comp_sub_one_of_bijective_sectionClassicalClosurePrincipalSymbol`:
  an operator in the closure with invertible symbol has a two-sided inverse modulo compact
  operators, which lies in the closure of the operators of the opposite order.
* `TauCeti.isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol`: an operator in the
  closure with invertible symbol is Fredholm.
* `injective_sectionClassicalClosurePrincipalSymbol_of_isCompactOperator_comp_sub_one` and
  `surjective_sectionClassicalClosurePrincipalSymbol_of_isCompactOperator_comp_sub_one`: the symbol
  of an operator in the closure with a left inverse modulo compact operators is injective at the
  nonzero covectors, and with a right inverse it is surjective.
* `TauCeti.isFredholm_iff_forall_bijective_sectionClassicalClosurePrincipalSymbol`: an operator in
  the closure is Fredholm if and only if its symbol is invertible at the nonzero covectors.
* `TauCeti.isFredholm_sectionChartSobolevExtension_iff`: a classical operator is elliptic if and
  only if its extension `H^s(M; E) → H^{s - m}(M; F)` is Fredholm.
* `TauCeti.isFredholm_and_index_eq_of_sectionClassicalClosurePrincipalSymbol_eq`: an operator in the
  closure with the symbol of a Fredholm operator is Fredholm, with the same index.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.2), and §6.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  §19.5.
-/

public section

noncomputable section

open Bundle Set Filter
open scoped ContDiff Manifold Distributions Topology

namespace TauCeti

open Bundle.Trivialization (tsupport_prod_sphere_subset_chartFrameDomain)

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

/-! ### Fredholm operators have invertible symbols -/

/-- A sequence of operators in the closure whose symbols decay geometrically at every covector
approaches the compact operators. -/
private theorem exists_isCompactOperator_norm_sub_le_of_geometric
    (T : ℕ → sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      m s hq)
    (hT : ∀ x ξ, ∃ a ∈ Ico (0 : ℝ) 1, ∀ k,
      (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        (T k)).val x ξ = ((a ^ k : ℝ) : ℂ) •
      (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        (T 0)).val x ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∃ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' q, IsCompactOperator K ∧ ‖(T k).val - K‖ ≤ ε := by
  obtain ⟨N, x, θ, hθ, hθT⟩ :=
    exists_sum_cutoffPullback_eq_one_and_image_subset_baseSet_inter (EM := CoordinateSpace n) V E
      W F
  obtain ⟨C, hC₀, hC⟩ :=
    exists_forall_exists_isCompactOperator_norm_sub_le_of_sectionClassicalClosurePrincipalSymbol
    (t := t) (hρ := hρ) (b := b) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ hχφ m s hq
    (fun i ↦ IsManifold.chart_mem_maximalAtlas (x i)) (fun i ↦ trivializationAt V E (x i))
    (fun i ↦ trivializationAt W F (x i)) hθ hθT
  have hr : 0 < ε / (C + 1) := by positivity
  obtain ⟨k, hk⟩ := (eventually_all.2 fun i ↦
    eventually_forall_norm_chartFrameReading_lt_of_geometric (fun k ↦ Subtype.property _) hT
      (IsManifold.chart_mem_maximalAtlas (x i)) (trivializationAt V E (x i))
      (trivializationAt W F (x i)) ((θ i).hasCompactSupport.isCompact.prod (isCompact_sphere 0 1))
      (tsupport_prod_sphere_subset_chartFrameDomain (hθT i)) hr).exists
  obtain ⟨K, hK, hKT⟩ := hC (T k) _ hr.le fun i y hy u hu ↦
    (hk i (y, u) ⟨hy, by simpa using hu⟩).le
  refine ⟨k, K, hK, hKT.trans ?_⟩
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- If operators in the closure with the same symbol `L` at a covector approach the compact
operators, then `L = 0`. -/
private theorem eq_zero_of_forall_exists_isCompactOperator_norm_sub_le
    (T : ℕ → sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      m s hq) {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} {L : E x →ₗ[ℂ] F x}
    (hL : ∀ k, (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ
      m s hq (T k)).val x ξ = L) {C : ℝ}
    (hT : ∀ ε > 0, ∃ k, ∃ K : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' q, IsCompactOperator K ∧
        ‖(T k).val - K‖ ≤ C * ε) : L = 0 := by
  choose k K hK hKT using fun j : ℕ ↦ hT (1 / ((j : ℝ) + 1)) Nat.one_div_pos_of_nat
  -- The differences `S j` have symbol `L` at `(x, ξ)` and tend to `0`.
  let S (j : ℕ) : sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he' φ t' χ hχ b'
      hψ hρψ m s hq :=
    T (k j) - ⟨K j, compactOperator_le_sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ
      b he' φ t' χ hχ b' hψ hρψ m s hq (mem_compactOperator.2 (hK j))⟩
  have hSL (j : ℕ) : (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ
      hφ hχφ m s hq (S j)).val x ξ = L := by
    rw [map_sub, (sectionClassicalClosurePrincipalSymbol_eq_zero_iff_isCompactOperator hψ hρψ hφ hχφ
      m s hq (T := ⟨K j, _⟩)).2 (hK j), sub_zero, hL]
  have hSK (j : ℕ) : ‖S j‖ ≤ C * (1 / ((j : ℝ) + 1)) := by
    rw [← Submodule.norm_coe, Submodule.coe_sub, Submodule.coe_mk]
    exact hKT j
  have hS : Tendsto S atTop (𝓝 0) := squeeze_zero_norm hSK <| by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  refine (Module.forall_dual_apply_eq_zero_iff ℂ L).1 fun ℓ ↦ ?_
  have h := ((continuous_apply_sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b'
    hψ hρψ hφ hχφ m s hq x ξ ℓ).tendsto 0).comp hS
  simp only [Function.comp_def, hSL, map_zero] at h
  exact tendsto_nhds_unique tendsto_const_nhds (h.trans_eq (by simp))

/-- Operators of order `0` in the closure with symbols concentrating on the ray of `ξ`. -/
private theorem exists_concentrating_sectionClassicalPseudodifferentialOperatorClosure
    (x : M) {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0)
    (L : E x →ₗ[ℂ] E x) :
    ∃ A : ℕ → sectionClassicalPseudodifferentialOperatorClosure he ψ t ρ hρ b he ψ t ρ hρ b hψ hρψ
        0 s (sub_zero s).symm,
      (∀ k (r : ℝ), 0 < r → (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he ψ t ρ hρ b hψ
        hρψ hψ hρψ 0 s (sub_zero s).symm (A k)).val x (r • ξ) = L) ∧
      ∀ y ζ, (∃ r : ℝ, 0 < r ∧
          (⟨y, ζ⟩ : Σ x : M, TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) = ⟨x, r • ξ⟩) ∨
        ∃ a ∈ Ico (0 : ℝ) 1, ∀ k,
          (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he ψ t ρ hρ b hψ hρψ hψ hρψ 0 s
            (sub_zero s).symm (A k)).val y ζ = ((a ^ k : ℝ) : ℂ) •
          (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he ψ t ρ hρ b hψ hρψ hψ hρψ 0 s
            (sub_zero s).symm (A 0)).val y ζ := by
  obtain ⟨a, ha, haL, hageo⟩ :=
    exists_concentrating_mem_sectionHomogeneousCotangentSymbols (V := V) (W := V) x hξ L
  choose A hA using fun k ↦ sectionClassicalClosurePrincipalSymbol_surjective (he := he) (ψ := ψ)
    (t := t) (hρ := hρ) (b := b) (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) hψ hρψ hψ hρψ 0
    s (sub_zero s).symm
    ⟨a k, sectionHomogeneousCotangentSymbols_le_continuousSectionHomogeneousCotangentSymbols (ha k)⟩
  refine ⟨A, ?_⟩
  simp only [hA]
  exact ⟨haL, hageo⟩

/-- The symbol of an operator with a left inverse modulo compact operators annihilates no nonzero
endomorphism of `E_x` on the right. -/
private theorem eq_zero_of_symbol_comp_eq_zero
    {S : sectionChartSobolevSpace he' φ t' χ hχ b' q →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s}
    (hST : IsCompactOperator ⇑(S ∘L T.val - 1)) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {L : E x →ₗ[ℂ] E x}
    (hL : (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s
      hq T).val x ξ ∘ₗ L = 0) : L = 0 := by
  have hs : s = s - 0 := (sub_zero s).symm
  have hq' : q = s - (m + 0) := by linarith
  obtain ⟨A, hAL, hAgeo⟩ := exists_concentrating_sectionClassicalPseudodifferentialOperatorClosure
    (he := he) (t := t) (hρ := hρ) (b := b) hψ hρψ x hξ L
  have hσ := (mem_continuousSectionHomogeneousCotangentSymbols_iff.1
    (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
      T).property).2.1
  refine eq_zero_of_forall_exists_isCompactOperator_norm_sub_le hψ hρψ hψ hρψ hs A
    (fun k ↦ by simpa using hAL k 1 one_pos) (C := ‖S‖) fun ε hε ↦ ?_
  have hgeo := exists_forall_apply_eq_smul_of_concentrating
    (f := fun y ζ ↦ LinearMap.llcomp ℂ (E y) (E y) (F y)
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val y ζ))
    (fun r hr ↦ by rw [LinearMap.llcomp_apply', hσ x ξ r hr, LinearMap.smul_comp, hL, smul_zero])
    hAL hAgeo
  obtain ⟨k, K, hK, hKA⟩ := exists_isCompactOperator_norm_sub_le_of_geometric hψ hρψ hφ hχφ hq'
    (fun k ↦ ⟨T.val ∘L (A k).val, comp_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ
      hψ hρψ hs hq T.property (A k).property⟩) (fun y ζ ↦ by
      simpa only [sectionClassicalClosurePrincipalSymbol_comp hψ hρψ hψ hρψ hs hq hφ hχφ,
        LinearMap.llcomp_apply'] using hgeo y ζ) hε
  exact ⟨k, hST.exists_isCompactOperator_norm_sub_le_of_comp_left hK hKA⟩

/-- The symbol of an operator with a right inverse modulo compact operators annihilates no nonzero
endomorphism of `F_x` on the left. -/
private theorem eq_zero_of_comp_symbol_eq_zero
    {S : sectionChartSobolevSpace he' φ t' χ hχ b' q →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s}
    (hTS : IsCompactOperator ⇑(T.val ∘L S - 1)) {x : M}
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) {L : F x →ₗ[ℂ] F x}
    (hL : L ∘ₗ (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ
      m s hq T).val x ξ = 0) : L = 0 := by
  have hs : q = q - 0 := (sub_zero q).symm
  have hq' : q = s - (0 + m) := by linarith
  obtain ⟨A, hAL, hAgeo⟩ := exists_concentrating_sectionClassicalPseudodifferentialOperatorClosure
    (he := he') (t := t') (hρ := hχ) (b := b') hφ hχφ x hξ L
  have hσ := (mem_continuousSectionHomogeneousCotangentSymbols_iff.1
    (sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
      T).property).2.1
  refine eq_zero_of_forall_exists_isCompactOperator_norm_sub_le hφ hχφ hφ hχφ hs A
    (fun k ↦ by simpa using hAL k 1 one_pos) (C := ‖S‖) fun ε hε ↦ ?_
  have hgeo := exists_forall_apply_eq_smul_of_concentrating
    (f := fun y ζ ↦ LinearMap.lcomp ℂ (F y)
      ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq
        T).val y ζ))
    (fun r hr ↦ by rw [LinearMap.lcomp_apply', hσ x ξ r hr, LinearMap.comp_smul, hL, smul_zero])
    hAL hAgeo
  obtain ⟨k, K, hK, hKA⟩ := exists_isCompactOperator_norm_sub_le_of_geometric hψ hρψ hφ hχφ hq'
    (fun k ↦ ⟨(A k).val ∘L T.val, comp_mem_sectionClassicalPseudodifferentialOperatorClosure hψ hρψ
      hφ hχφ hq hs (A k).property T.property⟩) (fun y ζ ↦ by
      simpa only [sectionClassicalClosurePrincipalSymbol_comp hψ hρψ hφ hχφ hq hs hφ hχφ,
        LinearMap.lcomp_apply'] using hgeo y ζ) hε
  exact ⟨k, hTS.exists_isCompactOperator_norm_sub_le_of_comp_right hK hKA⟩

/-- **A left inverse modulo compact operators makes the symbol injective.** Let
`T : H^s(M; E) → H^q(M; F)`, `q = s - m`, lie in the norm closure of the classical
pseudodifferential operators of order `m`. If `S ∘ T - 1` is compact for a bounded operator `S`,
then the symbol `σ(T)(x, ξ) : E_x → F_x` is injective at every nonzero covector. -/
theorem injective_sectionClassicalClosurePrincipalSymbol_of_isCompactOperator_comp_sub_one
    {S : sectionChartSobolevSpace he' φ t' χ hχ b' q →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s}
    (hST : IsCompactOperator ⇑(S ∘L T.val - 1)) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Injective ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ
      hρψ hφ hχφ m s hq T).val x ξ) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv0 ↦ ?_
  -- The rank-one endomorphism `f(·) v` of `E_x`, where `f v ≠ 0`.
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hv0
  have h := eq_zero_of_symbol_comp_eq_zero hψ hρψ hφ hχφ hq hST hξ (L := f.smulRight v)
    (by ext w; simp [hv])
  simpa [hf, hv0] using LinearMap.congr_fun h v

/-- **A right inverse modulo compact operators makes the symbol surjective.** Let
`T : H^s(M; E) → H^q(M; F)`, `q = s - m`, lie in the norm closure of the classical
pseudodifferential operators of order `m`. If `T ∘ S - 1` is compact for a bounded operator `S`,
then the symbol `σ(T)(x, ξ) : E_x → F_x` is surjective at every nonzero covector. -/
theorem surjective_sectionClassicalClosurePrincipalSymbol_of_isCompactOperator_comp_sub_one
    {S : sectionChartSobolevSpace he' φ t' χ hχ b' q →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s}
    (hTS : IsCompactOperator ⇑(T.val ∘L S - 1)) (x : M)
    {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    Function.Surjective ((sectionClassicalClosurePrincipalSymbol he ψ t ρ hρ b he' φ t' χ hχ b' hψ
      hρψ hφ hχφ m s hq T).val x ξ) := by
  refine LinearMap.range_eq_top.1 (by_contra fun hne ↦ ?_)
  -- The rank-one endomorphism `f(·) w` of `F_x`, where `f` vanishes on the range and `f w ≠ 0`.
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 hf0
  have h := eq_zero_of_comp_symbol_eq_zero hψ hρψ hφ hχφ hq hTS hξ (L := f.smulRight w) (by
    ext v
    simp [LinearMap.mem_ker.1 (hf (LinearMap.mem_range_self _ v))])
  have hfw : f w ≠ 0 := by simpa using hw
  have hw0 : w ≠ 0 := fun h0 ↦ hfw (by rw [h0, map_zero])
  simpa [hfw, hw0] using LinearMap.congr_fun h w

/-- **Atiyah and Singer's Fredholm criterion.** An operator `T : H^s(M; E) → H^q(M; F)`,
`q = s - m`, in the norm closure of the classical pseudodifferential operators of order `m` is
Fredholm if and only if its symbol `σ(T)(x, ξ) : E_x → F_x` is bijective at every nonzero
covector. -/
theorem isFredholm_iff_forall_bijective_sectionClassicalClosurePrincipalSymbol :
    T.val.IsFredholm ↔ ∀ x ξ, ξ ≠ 0 → Function.Bijective ((sectionClassicalClosurePrincipalSymbol he
      ψ t ρ hρ b he' φ t' χ hχ b' hψ hρψ hφ hχφ m s hq T).val x ξ) := by
  refine ⟨fun hT x ξ hξ ↦ ?_,
    isFredholm_of_bijective_sectionClassicalClosurePrincipalSymbol hψ hρψ hφ hχφ hq⟩
  obtain ⟨S, hST, hTS⟩ := hT.exists_isCompactOperator_comp_sub_one
  exact ⟨injective_sectionClassicalClosurePrincipalSymbol_of_isCompactOperator_comp_sub_one hψ hρψ
      hφ hχφ hq hST x hξ,
    surjective_sectionClassicalClosurePrincipalSymbol_of_isCompactOperator_comp_sub_one hψ hρψ hφ
      hχφ hq hTS x hξ⟩

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

include hψ hρψ hφ hχφ hq in
/-- **Ellipticity is Fredholmness on one Sobolev space.** A classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m` on a compact manifold is elliptic if and only if its extension
`H^s(M; E) → H^q(M; F)`, `q = s - m`, is Fredholm. -/
theorem isFredholm_sectionChartSobolevExtension_iff
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q).IsFredholm ↔
      IsSectionClassicalElliptic m P := by
  rw [isFredholm_iff_forall_bijective_sectionClassicalClosurePrincipalSymbol hψ hρψ hφ hχφ hq
      (T := ⟨_, sectionChartSobolevExtension_mem_sectionClassicalPseudodifferentialOperatorClosure
        hψ hρψ hq ⟨P, hP⟩⟩),
    coe_sectionClassicalClosurePrincipalSymbol_of_eq hψ hρψ hφ hχφ hq _ rfl]
  simp only [isSectionClassicalElliptic_iff, isSectionClassicalEllipticAt_iff]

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
