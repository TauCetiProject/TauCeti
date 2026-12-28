/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology

/-!
# Localized pieces of operators between bundles are determined by finitely many symbols

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres, over a
manifold `M` modelled on `ℝⁿ`, not necessarily compact. The classical pseudodifferential operators
`P : Γ(E) → Γ(F)` of order `m` carry the topology of the coefficient and remainder seminorms of the
local symbols of all their matrix entries
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`), which need not be
metrizable when `M` is not compact. For `n ≠ 0`, a localized piece `f P g`, for smooth functions
`f` and `g` of compact support, only involves finitely many of these symbols. More precisely, there
are finitely many classical symbols `a(P) = (aᵢ(P))ᵢ` of order `m`, depending linearly and
continuously on `P`, and a continuous linear map `S` from the tuples of classical symbols to the
operators, with

`S (a(P)) = f P g` for every `P`

(`TauCeti.sectionClassicalPseudodifferentialOperators.exists_forall_apply_eq_smul_comp_smul`). All
operators in the range of `S` have outputs supported in the support of `f`, and vanish on sections
vanishing on the support of `g`. Since the classical symbols form a Fréchet space
(`TauCeti.ClassicalSymbol.instCompleteSpace`), the closed graph and Banach–Steinhaus theorems apply
to localized pieces of operators over every manifold modelled on `ℝⁿ`, `n ≠ 0`.

The map `a` consists of the chart compression symbols of finitely many matrix entries of `P`, and
`S` tensors chart quantizations with cut-off frames.

## Main results

All are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `exists_forall_apply_eq_sum_entry_apply_smul`: near a compact set, the values of `P` on the
  sections supported in a compact set are sums of finitely many matrix entries of `P`, tensored with
  cut-off frames. This holds for every `n`.
* `continuous_coe_apply_of_isCompact_tsupport`: for `n ≠ 0` and a compactly supported section `u`,
  the values `(P u)(x)` depend continuously on `P`.
* `exists_forall_apply_eq_smul_comp_smul`: for `n ≠ 0`, the factorization of `P ↦ f P g` through
  finitely many classical symbols.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1.
-/

public section

noncomputable section

open Bundle Module OpenPartialHomeomorph Set TauCeti
open scoped ContDiff Manifold Distributions Topology

universe u

namespace TauCeti.sectionClassicalPseudodifferentialOperators

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {m : ℝ} [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W]

variable (n V E W F) in
/-- **Finitely many matrix entries determine the operator between compact sets.** For compact sets
`K, K' ⊆ M` there are finitely many cut-off frame coefficients `u ↦ ρₐ ℓₐ(tₐ u)` of the sections `u`
of `E`, matrix entries `P ↦ Pₐ` and smooth sections `σₐ` of `F` such that every classical
pseudodifferential operator `P` from `Γ(E)` to `Γ(F)`, of any order `m`, satisfies
`P u = ∑ₐ Pₐ(ρₐ ℓₐ(tₐ u)) σₐ` on `K'` for every smooth section `u` vanishing off `K`. The
trivializations are the preferred ones at points `xₐ` for `E` and `yₐ` for `F`. -/
theorem exists_forall_apply_eq_sum_entry_apply_smul {K K' : Set M} (hK : IsCompact K)
    (hK' : IsCompact K') :
    ∃ (α : Type u) (_ : Fintype α) (x y : α → M)
      (ρ θ χ : α → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hρ : ∀ a, tsupport (ρ a) ⊆ (trivializationAt V E (x a)).baseSet)
      (hθ : ∀ a, tsupport (θ a) ⊆ (trivializationAt V E (x a)).baseSet)
      (hχ : ∀ a, tsupport (χ a) ⊆ (trivializationAt W F (y a)).baseSet)
      (v : α → V) (ℓ : α → V →L[ℂ] ℂ) (ℓ' : α → W →L[ℂ] ℂ)
      (σ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      ∀ {m : ℝ} (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
          (W := W) (F := F) m) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯), (∀ z ∉ K, u z = 0) →
        ∀ z ∈ K', P.val u z = ∑ a, (entry (trivializationAt V E (x a)) (θ a) (hθ a) (v a)
          (trivializationAt W F (y a)) (χ a) (hχ a) (ℓ' a) P).val
            ((trivializationAt V E (x a)).cutoffFrameCoeff (ρ a) (hρ a) (ℓ a) u) z • σ a z := by
  let b := finBasis ℂ V
  let b' := finBasis ℂ W
  obtain ⟨κ, _, x, ρ, θ, hρ, hθ, hE⟩ :=
    hK.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := E) b
  obtain ⟨κ', _, y, χ, θ', hχ, hθ', hF⟩ :=
    hK'.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F) b'
  refine ⟨(κ' × κ) × (Fin (finrank ℂ W) × Fin (finrank ℂ V)), inferInstance, fun a ↦ x a.1.2,
    fun a ↦ y a.1.1, fun a ↦ ρ a.1.2, fun a ↦ θ a.1.2, fun a ↦ χ a.1.1, fun a ↦ hρ _,
    fun a ↦ hθ _, fun a ↦ hχ _, fun a ↦ b a.2.2,
    fun a ↦ (b.coord a.2.2).toContinuousLinearMap, fun a ↦ (b'.coord a.2.1).toContinuousLinearMap,
    fun a ↦ (trivializationAt W F (y a.1.1)).cutoffFrameSection (θ' a.1.1) (hθ' _) (b' a.2.1),
    fun P u huK z hz ↦ ?_⟩
  -- Expand `u` and `P u` in the cut-off frames; the coefficients of `P u` are sums of entries.
  have hu : ∑ j, ∑ k, (trivializationAt V E (x j)).cutoffFrameCoeff (ρ j) (hρ j)
      (b.coord k).toContinuousLinearMap u •
        (trivializationAt V E (x j)).cutoffFrameSection (θ j) (hθ j) (b k) = u := by
    refine ContMDiffSection.ext fun z ↦ ?_
    by_cases hzK : z ∈ K
    · exact hE u z hzK
    · simp [huK z hzK]
  have hcoeff (i : κ') (l : Fin (finrank ℂ W)) :
      ∑ j, ∑ k, sectionEntry (trivializationAt V E (x j)) (θ j) (hθ j) (b k)
          (trivializationAt W F (y i)) (χ i) (hχ i) (b'.coord l).toContinuousLinearMap P.val
          ((trivializationAt V E (x j)).cutoffFrameCoeff (ρ j) (hρ j)
            (b.coord k).toContinuousLinearMap u) =
        (trivializationAt W F (y i)).cutoffFrameCoeff (χ i) (hχ i)
          (b'.coord l).toContinuousLinearMap (P.val u) := by
    conv_rhs => rw [← hu]
    simp only [map_sum, sectionEntry_apply_eq_cutoffFrameCoeff]
  rw [← hF (P.val u) z hz]
  simp only [Fintype.sum_prod_type, coe_entry_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
    ContMDiffSection.smul_apply_of_normedAlgebra]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← hcoeff i l]
  simp only [ContMDiffMap.coe_sum, Finset.sum_apply, Finset.sum_smul]

variable [NeZero n]

/-- **The values of an operator between bundles depend continuously on it.** Over a manifold
modelled on `ℝⁿ`, `n ≠ 0`, not necessarily compact, for a compactly supported smooth section `u` of
`E` and a point `x`, the value `(P u)(x)` in the fibre of `F` is a continuous function of the
classical pseudodifferential operator `P` of order `m`. -/
theorem continuous_coe_apply_of_isCompact_tsupport {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hu : IsCompact u.tsupport) (x : M) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦ P.val u x := by
  obtain ⟨α, _, a, b, ρ, θ, χ, hρ, hθ, hχ, v, ℓ, ℓ', σ, h⟩ :=
    exists_forall_apply_eq_sum_entry_apply_smul n V E W F hu (isCompact_singleton (x := x))
  have := VectorBundle.continuousSMul ℂ W F x
  have := VectorBundle.isTopologicalAddGroup ℂ W F x
  simp only [h _ u (fun _ hz ↦ u.eq_zero_of_notMem_tsupport hz) x rfl]
  have hc (i : α) : HasCompactSupport
      ((trivializationAt V E (a i)).cutoffFrameCoeff (ρ i) (hρ i) (ℓ i) u) :=
    hu.of_isClosed_subset (isClosed_tsupport _) <| closure_minimal (fun _ hz ↦ by
      by_contra hzu
      exact hz (by simp [u.eq_zero_of_notMem_tsupport hzu])) u.isClosed_tsupport
  exact continuous_finsetSum _ fun i _ ↦
    ((classicalPseudodifferentialOperators.continuous_apply_of_hasCompactSupport (hc i) x).comp
      (continuous_entry _ _ _ _ _ _ _ _)).smul continuous_const

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  [NeZero n] in
/-- Tensoring finitely many scalar operators `Rᵢ(a)`, depending continuously and linearly on `a`,
with cut-off frames, and cutting off by `f` and `g`, gives an operator between bundles depending
continuously and linearly on `a`. -/
private theorem exists_forall_apply_eq_smul_sum {A α : Type*} [AddCommGroup A] [Module ℂ A]
    [TopologicalSpace A] [Fintype α]
    (R : α → A →L[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m)
    (t : α → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : α → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (ℓ : α → V →L[ℂ] ℂ) (σ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    ∃ S : A →L[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m, ∀ a u, (S a).val u =
      f • ∑ i, (R i a).val ((t i).cutoffFrameCoeff (ρ i) (hρ i) (ℓ i) (g • u)) • σ i := by
  let T (a : A) : sectionClassicalPseudodifferentialOperators
      (n := n) (V := V) (E := E) (W := W) (F := F) m := ∑ i, ⟨_,
    toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
      (R i a).property (t i) (ρ i) (hρ i) (ℓ i) (σ i)⟩
  have hT : Continuous T := continuous_finsetSum _ fun i _ ↦
    (continuous_toSpanSingleton_comp_comp_cutoffFrameCoeff (t i) (ρ i) (hρ i) (ℓ i) (σ i)).comp
      (R i).continuous
  have hT_apply (a u) : (T a).val u =
      ∑ i, (R i a).val ((t i).cutoffFrameCoeff (ρ i) (hρ i) (ℓ i) u) • σ i := by
    simp [T, LinearMap.sum_apply]
  exact ⟨{
    toFun a := ⟨f • ((T a).val ∘ₗ (g • LinearMap.id)),
      smul_mem_sectionClassicalPseudodifferentialOperators
        (comp_smul_mem_sectionClassicalPseudodifferentialOperators (T a).property g) f⟩
    map_add' a b := Subtype.ext <| LinearMap.ext fun u ↦ ContMDiffSection.ext fun z ↦ by
      simp [hT_apply, add_smul, Finset.sum_add_distrib]
    map_smul' c a := Subtype.ext <| LinearMap.ext fun u ↦ ContMDiffSection.ext fun z ↦ by
      simp [hT_apply, ← Finset.smul_sum, smul_comm _ c]
    cont := (continuous_smul_left _).comp ((continuous_comp_smul _).comp hT) },
    fun a u ↦ congrArg (f • ·) (hT_apply a (g • u))⟩

/-- **Localized pieces of operators factor through finitely many classical symbols.** Let `f` and
`g` be compactly supported smooth functions on a manifold modelled on `ℝⁿ`, `n ≠ 0`, not necessarily
compact. There are continuous linear maps `L`, from the classical pseudodifferential operators
`Γ(E) → Γ(F)` of order `m` to a finite power of the classical symbols of order `m`, and `S`, in the
other direction, with `S (L P) = f P g` for every `P`. For all tuples `a` of symbols, the outputs of
`S a` are supported in the support of `f`, and `S a` vanishes on the sections vanishing on the
support of `g`. -/
theorem exists_forall_apply_eq_smul_comp_smul {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    ∃ (α : Type u) (_ : Fintype α)
      (L : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m →L[ℂ] (α → ClassicalSymbol n ℂ ℂ m))
      (S : (α → ClassicalSymbol n ℂ ℂ m) →L[ℂ]
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
          (F := F) m),
      (∀ P, (S (L P)).val =
        ContMDiffMap.ofReal f • (P.val ∘ₗ (ContMDiffMap.ofReal g • LinearMap.id))) ∧
      (∀ a u, ((S a).val u).tsupport ⊆ tsupport f) ∧
      ∀ a u, (∀ x ∈ tsupport g, u x = 0) → (S a).val u = 0 := by
  obtain ⟨α, _, x, y, ρ, θ, χ, hρ, hθ, hχ, v, ℓ, ℓ', σ, h⟩ :=
    exists_forall_apply_eq_sum_entry_apply_smul n V E W F hg.isCompact hf.isCompact
  obtain ⟨ι, _, e, he, φ, ψ, φ₁, ψ₁, hQ⟩ :=
    exists_forall_mulLeft_comp_comp_mulLeft_eq_sum_chartQuantization (m := m)
      (ContMDiffMap.hasCompactSupport_ofReal.2 hf) (ContMDiffMap.hasCompactSupport_ofReal.2 hg)
  -- The scalar operator `Q i a`, quantizing the symbols `a (i, ·)`, replaces the entry `Pᵢ`.
  let Q (i : α) : (α × ι → ClassicalSymbol n ℂ ℂ m) →L[ℂ]
      classicalPseudodifferentialOperators (n := n) (M := M) m :=
    ∑ j, ((e j).chartQuantizationCLM (he j) (φ₁ j) (ψ₁ j)).comp (.proj (i, j))
  obtain ⟨S, hS⟩ := exists_forall_apply_eq_smul_sum Q (fun i ↦ trivializationAt V E (x i)) ρ hρ ℓ σ
    (ContMDiffMap.ofReal f) (ContMDiffMap.ofReal g)
  let L : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m →L[ℂ] (α × ι → ClassicalSymbol n ℂ ℂ m) := .pi fun p ↦
    ⟨(e p.2).chartCompressionSymbol (he p.2) (φ p.2) (ψ p.2) ∘ₗ
      entry (trivializationAt V E (x p.1)) (θ p.1) (hθ p.1) (v p.1)
        (trivializationAt W F (y p.1)) (χ p.1) (hχ p.1) (ℓ' p.1),
      (classicalPseudodifferentialOperators.continuous_chartCompressionSymbol _ _ _).comp
        (continuous_entry _ _ _ _ _ _ _ _)⟩
  refine ⟨α × ι, inferInstance, L, S, fun P ↦ ?_, fun a u ↦ ?_, fun a u hu ↦ ?_⟩
  · refine LinearMap.ext fun u ↦ ContMDiffSection.ext fun z ↦ ?_
    rw [hS]
    by_cases hz : f z = 0
    · simp [hz]
    -- At `z`, both sides are `f(z)` times a sum of scalar operators applied to `g ρᵢ ℓᵢ(tᵢ u)`.
    have hgu : ∀ z ∉ tsupport g, (ContMDiffMap.ofReal g • u) z = 0 := fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz]
    simp only [ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffSection.coe_sum,
      Finset.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
      h P _ hgu z (subset_tsupport _ hz), Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg (· • σ i z) ?_
    have := congrArg (fun A ↦ A ((trivializationAt V E (x i)).cutoffFrameCoeff (ρ i) (hρ i)
      (ℓ i) u) z) (hQ (entry (trivializationAt V E (x i)) (θ i) (hθ i) (v i)
        (trivializationAt W F (y i)) (χ i) (hχ i) (ℓ' i) P))
    simpa [Q, L, hz, ← Finset.mul_sum] using this.symm
  · rw [ContMDiffSection.tsupport_def, hS]
    refine closure_mono fun z hz h0 ↦ hz ?_
    simp [ContMDiffSection.smul_apply_of_normedAlgebra, h0]
  · have h0 : ContMDiffMap.ofReal g • u = 0 := ContMDiffSection.ext fun z ↦ by
      by_cases hz : z ∈ tsupport g
      · simp [hu z hz]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    simp [hS, h0]

end TauCeti.sectionClassicalPseudodifferentialOperators
