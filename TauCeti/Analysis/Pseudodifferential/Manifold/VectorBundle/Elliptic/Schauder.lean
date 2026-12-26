/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Zygmund.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Interior.Basic

/-!
# Schauder estimates between vector bundles

Let `M` be a manifold modelled on `ℝⁿ`, let `E`, `F` be smooth complex vector bundles over `M`
with finite-dimensional model fibres `V` and `W`, and let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of integer order `m`, for instance an elliptic differential
operator. A smooth section `u` of `E` is read in a chart `e` through a cutoff `φ`, a trivialization
`t'` of `E` with a cutoff `χ` supported in its base set, and a functional `ℓ` on `V`, as the
Schwartz function `φ · (χ ℓ(t' u) ∘ e⁻¹)` on `ℝⁿ`. For integers `k ≥ 0` and `k' = k + m ≥ 0` and
`0 < α < 1`, this file proves the **Schauder estimates** in the Hölder norms
`‖f‖_{C^{k,α}} = ∑_{i ≤ k} ‖D^i f‖_∞ + [D^k f]_α` of these readings: the `C^{k',α}` norm of the
readings of `u` is bounded by the `C^{k,α}` norms of the readings of `P u` and an arbitrarily weak
norm of `u`, the Hölder–Zygmund norm `‖·‖_{B^r_{∞,∞}}` for any real `r`.

A Schwartz function `f` lies in the Hölder–Zygmund space `𝒞^{k+α} = B^{k+α}_{∞,∞}`
(`SchwartzMap.toBesovSpaceCLM`), and its image under the identification `𝒞^{k+α} → C_b^{k,α}`
(`TauCeti.BesovSpace.toCkHolderSpace`) is `f` itself as a bounded `C^{k,α}` map, since a continuous
function is determined by its tempered distribution
(`TauCeti.BesovSpace.coe_toCkHolderSpace_eq_of_toDistr_eq`). The `C^{k,α}` norm of `f` is the norm
of this element, and the estimates are stated with it.

* On a σ-compact manifold there is a compact set `K ⊆ M`, depending only on `P`, `e` and `φ`, such
  that for readings of `P u` and of `u` through cutoffs adding up to `1` on `K`,

  `‖φ · (χ ℓ(t' u) ∘ e⁻¹)‖_{C^{k',α}} ≤`
  `  C (∑ᵢ ∑ⱼ ‖ψᵢ · (ρᵢ c_j*(tᵢ (P u)) ∘ e'ᵢ⁻¹)‖_{C^{k,α}} +`
  `    ∑ᵢ ∑ⱼ ‖ψ'ᵢ · (ρ'ᵢ b_j*(t''ᵢ u) ∘ e''ᵢ⁻¹)‖_{B^r_{∞,∞}})`

  for every smooth section `u` of `E`
  (`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toCkHolderSpace_le_add`):
  the **interior Schauder estimate**, with no global hypothesis on `u`.
* For an operator `P` with a left parametrix `Q` of order `-m`, `Q ∘ P - 1` having order `-N`,
  and cutoffs adding up to `1` on all of `M`, the same estimate bounds any finite sum of readings
  of `u` in `C^{k',α}`, for `k + α + m ≤ r + N`
  (`TauCeti.exists_sum_norm_toCkHolderSpace_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`).
  On a compact manifold an elliptic operator has such a parametrix for every `N`, and this is the
  global Schauder estimate.

Both are deduced from the corresponding estimates in the Hölder–Zygmund norms of order `k + α` and
`k' + α` (`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add`,
`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`), since
for `0 < α < 1` the Hölder–Zygmund norm `‖·‖_{B^{k+α}_{∞,∞}}` and the Hölder norm `‖·‖_{C^{k,α}}`
are equivalent: `TauCeti.BesovSpace.toCkHolderSpace` is an isomorphism, with inverse
`TauCeti.BesovSpace.ofCkHolderSpace` (`TauCeti.BesovSpace.ckHolderSpaceEquiv`). The orders must be
integers for the Hölder norms to apply on both sides, which is why `m` is.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toCkHolderSpace_le_add`: the
  interior Schauder estimate between bundles on a σ-compact manifold.
* `TauCeti.exists_sum_norm_toCkHolderSpace_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`:
  the Schauder estimate between bundles for an operator with a left parametrix, with cutoffs adding
  up to `1` on the whole manifold.

## References

* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I,
  (3.32)–(3.34) and (4.6)–(4.11).
* D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.1 (interior Schauder estimates).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap ENNReal NNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
  {m N : ℝ} {e : OpenPartialHomeomorph M (CoordinateSpace n)}

/-- A Hölder–Zygmund estimate of order `k + α` on the right-hand side becomes a Hölder estimate: if
`X ≤ C (∑ᵢ ∑ⱼ ‖gᵢⱼ‖_{𝒞^{k+α}} + ∑ᵢ ∑ⱼ aᵢⱼ)`, then `X` is at most `max C 0 · max ‖ofCkHolderSpace‖ 1`
times the same sum with each `gᵢⱼ` replaced by its `C^{k,α}` representative. -/
private theorem le_mul_sum_add_sum_of_le_mul (β : ContDiffBump (0 : CoordinateSpace n)) (k : ℕ)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ]
    [Fintype ι'] [Fintype κ'] (g : ι → κ → BesovSpace ℂ β (k + α) ∞ ∞) (a : ι' → κ' → ℝ)
    (ha : ∀ i j, 0 ≤ a i j) {X C : ℝ} (h : X ≤ C * (∑ i, ∑ j, ‖g i j‖ + ∑ i, ∑ j, a i j)) :
    X ≤ max C 0 * max ‖BesovSpace.ofCkHolderSpace ℂ β k α‖ 1 *
        (∑ i, ∑ j, ‖BesovSpace.toCkHolderSpace ℂ β k hα0 hα1 (g i j)‖ + ∑ i, ∑ j, a i j) := by
  have hS : ∑ i, ∑ j, ‖g i j‖ + ∑ i, ∑ j, a i j ≤
      max ‖BesovSpace.ofCkHolderSpace ℂ β k α‖ 1 *
        (∑ i, ∑ j, ‖BesovSpace.toCkHolderSpace ℂ β k hα0 hα1 (g i j)‖ + ∑ i, ∑ j, a i j) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun i _ ↦ ?_) <;>
      rw [Finset.mul_sum] <;> refine Finset.sum_le_sum fun j _ ↦ ?_
    · conv_lhs => rw [← BesovSpace.ofCkHolderSpace_toCkHolderSpace β k hα0 hα1 (g i j)]
      exact ((BesovSpace.ofCkHolderSpace ℂ β k α).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact le_mul_of_one_le_left (ha i j) (le_max_right _ _)
  rw [mul_assoc]
  exact h.trans (mul_le_mul (le_max_left _ _) hS
    (add_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ha i j))
    (le_max_right _ _))

/-- **The interior Schauder estimate between bundles.** Let `P : Γ(E) → Γ(F)` be an elliptic
classical pseudodifferential operator of order `m` between bundles on a σ-compact manifold, and
`φ` a cutoff in a chart `e`. There is a compact set `K ⊆ M` with the following property. Read `P u`
and `u` through two families of cutoffs `ψᵢ`, `ψ'ᵢ` in charts adding up to `1` on `K`, with
trivializations `tᵢ` of `F` and `t''ᵢ` of `E` and bases `(c_j)` of `W` and `(b_j)` of `V`, as in
`TauCeti.IsSectionClassicalElliptic.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add`. For a
trivialization `t'` of `E` with a cutoff `χ`, a functional `ℓ` on `V`, natural numbers `k` and `k'`
with `k' = k + m`, `0 < α < 1` and real `r`, there is a constant `C` such that every smooth section
`u` of `E` satisfies

`‖φ · (χ ℓ(t' u) ∘ e⁻¹)‖_{C^{k',α}} ≤`
`  C (∑ᵢ ∑ⱼ ‖ψᵢ · (ρᵢ c_j*(tᵢ (P u)) ∘ e'ᵢ⁻¹)‖_{C^{k,α}} +`
`    ∑ᵢ ∑ⱼ ‖ψ'ᵢ · (ρ'ᵢ b_j*(t''ᵢ u) ∘ e''ᵢ⁻¹)‖_{B^r_{∞,∞}})`. -/
theorem IsSectionClassicalElliptic.exists_isCompact_forall_norm_toCkHolderSpace_le_add
    [SigmaCompactSpace M] (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) :
    ∃ K : Set M, IsCompact K ∧
      ∀ (t' : Trivialization V (π V E)) [MemTrivializationAtlas t']
        (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : V →L[ℂ] ℂ)
        {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
        (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)),
        (∀ x ∈ K, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) →
      ∀ (t : κ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
        (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet),
        (∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) →
      ∀ {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
        {κ' : Type*} [Fintype κ'] {e'' : κ' → OpenPartialHomeomorph M (CoordinateSpace n)}
        (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
        (ψ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ)),
        (∀ x ∈ K, ∑ i, (e'' i).cutoffPullback (he'' i) (ψ' i) 1 x = 1) →
      ∀ (t'' : κ' → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t'' i)]
        (ρ' : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
        (hρ' : ∀ i, tsupport (ρ' i) ⊆ (t'' i).baseSet),
        (∀ i, ∀ y ∈ tsupport (ψ' i), ρ' i ((e'' i).symm y) = 1) →
      ∀ {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ V)
        (β : ContDiffBump (0 : CoordinateSpace n)) {k k' : ℕ} (_ : (k' : ℝ) = k + m)
        {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) (r : ℝ), ∃ C,
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
          ‖BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1 (SchwartzMap.toBesovSpaceCLM ℂ β (k' + α) ∞ ∞
              (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ u)))‖ ≤
            C * (∑ i, ∑ j, ‖BesovSpace.toCkHolderSpace ℂ β k hα0 hα1
                (SchwartzMap.toBesovSpaceCLM ℂ β (k + α) ∞ ∞
                  ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
                    ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord j).toContinuousLinearMap
                      (P u))))‖ +
              ∑ i, ∑ j, ‖SchwartzMap.toBesovSpaceCLM ℂ β r ∞ ∞
                ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
                  ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord j).toContinuousLinearMap
                    u))‖) := by
  obtain ⟨K, hK, hKest⟩ := hPe.exists_isCompact_forall_norm_toBesovSpaceCLM_le_add hP he φ
  refine ⟨K, hK, fun t' _ χ hχ ℓ κ _ e' he' ψ hψ t _ ρ hρ hρψ ι _ c κ' _ e'' he'' ψ' hψ' t'' _ ρ'
    hρ' hρψ' ι' _ b β k k' hk α hα0 hα1 r ↦ ?_⟩
  -- The estimate in the Hölder–Zygmund norms of orders `k + α + m = k' + α` and `k + α`.
  obtain ⟨C, hC⟩ := hKest t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b β ∞
    (k + α) r
  have hkm : (k : ℝ) + α + m = k' + α := by rw [hk]; ring
  refine ⟨‖BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1‖ *
    (max C 0 * max ‖BesovSpace.ofCkHolderSpace ℂ β k α‖ 1), fun u ↦ ?_⟩
  refine ((BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1).le_opNorm _).trans ?_
  rw [mul_assoc]
  gcongr
  rw [← hkm]
  exact le_mul_sum_add_sum_of_le_mul β k hα0 hα1 _ _ (fun _ _ ↦ norm_nonneg _) (hC u)

/-- **The Schauder estimate between bundles for an operator with a left parametrix.** Let
`P : Γ(E) → Γ(F)` be linear with a left parametrix `Q : Γ(F) → Γ(E)`, a classical
pseudodifferential operator of order `-m` such that `Q ∘ P - 1` has order `-N`. Read `P u` and `u`
through two families of cutoffs `ψᵢ`, `ψ'ᵢ` in charts, adding up to `1` on `M`, with
trivializations `tᵢ` of `F` and `t''ᵢ` of `E` and bases `(c_j)` of `W` and `(b_j)` of `V`, as in
`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add`. For
finitely many target readings `φⱼ · (χⱼ ℓₗ(t'ⱼ u) ∘ eⱼ⁻¹)` of `u`, natural numbers `k` and `k'` with
`k' = k + m`, `0 < α < 1` and real `r` with `k + α + m ≤ r + N`, there is a constant `C` such that
every smooth section `u` of `E` satisfies

`∑ⱼ ∑ₗ ‖φⱼ · (χⱼ ℓₗ(t'ⱼ u) ∘ eⱼ⁻¹)‖_{C^{k',α}} ≤`
`  C (∑ᵢ ∑ⱼ ‖ψᵢ · (ρᵢ c_j*(tᵢ (P u)) ∘ e'ᵢ⁻¹)‖_{C^{k,α}} +`
`    ∑ᵢ ∑ⱼ ‖ψ'ᵢ · (ρ'ᵢ b_j*(t''ᵢ u) ∘ e''ᵢ⁻¹)‖_{B^r_{∞,∞}})`. -/
theorem exists_sum_norm_toCkHolderSpace_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators (-m))
    (hQP : Q ∘ₗ P - LinearMap.id ∈ sectionClassicalPseudodifferentialOperators (-N))
    {ν : Type*} [Fintype ν] {e : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) (t' : ν → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) {μ : Type*} [Fintype μ] (ℓ : μ → V →L[ℂ] ℂ)
    {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization W (π W F)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1)
    {ι : Type*} [Fintype ι] (c : Module.Basis ι ℂ W)
    {κ' : Type*} [Fintype κ'] {e'' : κ' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he'' : ∀ i, e'' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ' : ∀ i, 𝓓(⟨(e'' i).target, (e'' i).open_target⟩, ℝ))
    (hψ' : ∀ x, ∑ i, (e'' i).cutoffPullback (he'' i) (ψ' i) 1 x = 1)
    (t'' : κ' → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t'' i)]
    (ρ' : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ' : ∀ i, tsupport (ρ' i) ⊆ (t'' i).baseSet)
    (hρψ' : ∀ i, ∀ y ∈ tsupport (ψ' i), ρ' i ((e'' i).symm y) = 1)
    {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' ℂ V)
    (β : ContDiffBump (0 : CoordinateSpace n)) {k k' : ℕ} (hk : (k' : ℝ) = k + m) {α : ℝ≥0}
    (hα0 : 0 < α) (hα1 : α < 1) {r : ℝ} (hr : k + α + m ≤ r + N) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ∑ l, ‖BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1
          (SchwartzMap.toBesovSpaceCLM ℂ β (k' + α) ∞ ∞
            ((e j).cutoffPushforwardSchwartz (he j) (φ j)
              ((t' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) u)))‖ ≤
        C * (∑ i, ∑ j, ‖BesovSpace.toCkHolderSpace ℂ β k hα0 hα1
            (SchwartzMap.toBesovSpaceCLM ℂ β (k + α) ∞ ∞ ((e' i).cutoffPushforwardSchwartz (he' i)
              (ψ i) ((t i).cutoffFrameCoeff (ρ i) (hρ i) (c.coord j).toContinuousLinearMap
                (P u))))‖ +
          ∑ i, ∑ j, ‖SchwartzMap.toBesovSpaceCLM ℂ β r ∞ ∞
            ((e'' i).cutoffPushforwardSchwartz (he'' i) (ψ' i)
              ((t'' i).cutoffFrameCoeff (ρ' i) (hρ' i) (b.coord j).toContinuousLinearMap u))‖) := by
  -- The estimate in the Hölder–Zygmund norms of orders `k + α + m = k' + α` and `k + α`.
  obtain ⟨C, hC⟩ :=
    exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_add hQ hQP he φ
      t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ c he'' ψ' hψ' t'' ρ' hρ' hρψ' b β ∞ hr
  have hkm : (k : ℝ) + α + m = k' + α := by rw [hk]; ring
  refine ⟨‖BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1‖ *
    (max C 0 * max ‖BesovSpace.ofCkHolderSpace ℂ β k α‖ 1), fun u ↦ ?_⟩
  -- Each target reading has `C^{k',α}` norm at most `‖toCkHolderSpace‖` times its `𝒞^{k'+α}` norm.
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦
    (BesovSpace.toCkHolderSpace ℂ β k' hα0 hα1).le_opNorm _).trans ?_
  simp_rw [← Finset.mul_sum]
  rw [mul_assoc]
  gcongr
  rw [← hkm]
  exact le_mul_sum_add_sum_of_le_mul β k hα0 hα1 _ _ (fun _ _ ↦ norm_nonneg _) (hC u)

end TauCeti
