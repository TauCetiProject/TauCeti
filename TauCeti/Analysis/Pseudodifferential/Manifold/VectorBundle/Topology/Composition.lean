/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
import TauCeti.Analysis.Pseudodifferential.Manifold.Topology.Composition
import TauCeti.Geometry.Manifold.PartitionOfUnity.Complex

/-!
# Continuity of the composition of pseudodifferential operators between bundles

Let `E`, `F` and `G` be smooth complex vector bundles over a manifold `M` modelled on `ℝⁿ`, `n ≠ 0`,
not necessarily compact, and let the fibres of `F` be finite-dimensional. This file gives the
bundle forms of the results of `TauCeti.Analysis.Pseudodifferential.Manifold.Topology.Composition`
on the composites `P ∘ Q : Γ(E) → Γ(G)` of classical pseudodifferential operators
`Q : Γ(E) → Γ(F)` of order `m'` and `P : Γ(F) → Γ(G)` of order `m`, in the topology given by the
localized coefficient and remainder seminorms of the matrix entries
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`).

Over the support of a compactly supported smooth function `h`, finitely many cut-off frames expand
the sections of `F`. So every matrix entry of `P h Q` is a finite sum of operators `Pₐ h Qₐ`, where
`Pₐ` and `Qₐ` are matrix entries of `P` and `Q`, and the results for operators on functions apply.

As for operators on functions, composition is not jointly continuous over a noncompact manifold,
because the topology does not control the supports of the kernels.

## Main results

All declarations are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `continuous_comp_smul_comp`: `P h Q` depends jointly continuously on `P` and `Q`.
* `tendsto_comp_of_eventually_eqOn` and `tendsto_comp_of_eventually_tsupport_subset`: if `P y → P₀`
  and `Q y → Q₀`, and one of the two families is properly supported uniformly in `y`, then
  `P y ∘ Q y → P₀ ∘ Q₀`.
* `continuous_const_comp` and `continuous_comp_const`: composition is continuous in each variable.
* `continuous_comp`: over a compact manifold, composition is jointly continuous.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Theorems 18.1.8
  and 18.1.23.
-/

public section

noncomputable section

open Bundle Filter Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace TauCeti.sectionClassicalPseudodifferentialOperators

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [NeZero n]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]
  {m m' : ℝ}

/-- The classical pseudodifferential operators `Γ(F) → Γ(G)`, by their order. -/
local notation "ΨFG" => sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F)
  (W := U) (F := G)

/-- The classical pseudodifferential operators `Γ(E) → Γ(F)`, by their order. -/
local notation "ΨEF" => sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
  (W := W) (F := F)

/-- The classical pseudodifferential operators `Γ(E) → Γ(G)`, by their order. -/
local notation "ΨEG" => sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
  (W := U) (F := G)

/-! ### Composition through a compactly supported function -/

/-- **Composition through a compactly supported function is jointly continuous.** Over a manifold
modelled on `ℝⁿ`, `n ≠ 0`, not necessarily compact, let `h` be a compactly supported smooth
function. For classical pseudodifferential operators `Q : Γ(E) → Γ(F)` of order `m'` and
`P : Γ(F) → Γ(G)` of order `m`, the operator `P h Q` of order `m + m'` depends jointly continuously
on `P` and `Q`. -/
theorem continuous_comp_smul_comp {h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hh : HasCompactSupport h) :
    Continuous fun R : ΨFG m × ΨEF m' ↦
      (⟨R.1.val ∘ₗ (h • R.2.val), comp_mem_sectionClassicalPseudodifferentialOperators R.1.property
        (smul_mem_sectionClassicalPseudodifferentialOperators R.2.property h)⟩ : ΨEG (m + m')) := by
  refine continuous_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦ ?_
  let b := finBasis ℂ W
  obtain ⟨ι, _, c, ρ, θ, hρ, hθ, hF⟩ :=
    hh.isCompact.exists_sum_sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
      (I := 𝓘(ℝ, CoordinateSpace n)) (F := F) b
  -- Expanding the outputs of `Q` in cut-off frames over the support of `h` writes the entry of
  -- `P h Q` as a sum of composites `Pᵢⱼ h Qᵢⱼ` of entries.
  have hc (i : ι) (j : Fin (finrank ℂ W)) :=
    (classicalPseudodifferentialOperators.continuous_comp_mulLeft_comp (m := m) (m' := m') hh).comp
      ((continuous_entry (trivializationAt W F (c i)) (θ i) (hθ i) (b j) t' χ hχ ℓ).prodMap
        (continuous_entry (m := m') t ψ hψ v (trivializationAt W F (c i)) (ρ i) (hρ i)
          (b.coord j).toContinuousLinearMap))
  refine (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
    hc i j).congr fun R ↦ Subtype.ext <| LinearMap.ext fun f ↦ ?_
  have hsum (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      h • σ = ∑ i, ∑ j, (h * (trivializationAt W F (c i)).cutoffFrameCoeff (ρ i) (hρ i)
        (b.coord j).toContinuousLinearMap σ) •
          (trivializationAt W F (c i)).cutoffFrameSection (θ i) (hθ i) (b j) := by
    simp only [mul_smul, ← Finset.smul_sum]
    refine ContMDiffSection.ext fun x ↦ ?_
    simp only [ContMDiffSection.smul_apply_of_normedAlgebra]
    by_cases hx : x ∈ tsupport h
    · rw [hF σ x hx]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, Submodule.coe_sum,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, coe_entry_apply,
    sectionEntry_apply_eq_cutoffFrameCoeff, LinearMap.smul_apply, hsum, map_sum]

/-! ### Composition -/

/-- If, between any two compact sets, `P y ∘ Q y` and `P₀ ∘ Q₀` factor through one compactly
supported function, eventually in `y`, then `P y ∘ Q y` converges to `P₀ ∘ Q₀`. -/
private theorem tendsto_comp_of_forall_exists_hasCompactSupport {Y : Type*} {l : Filter Y}
    {P : Y → ΨFG m} {P₀ : ΨFG m} {Q : Y → ΨEF m'} {Q₀ : ΨEF m'}
    (hP : Tendsto P l (𝓝 P₀)) (hQ : Tendsto Q l (𝓝 Q₀))
    (H : ∀ K K' : Set M, IsCompact K → IsCompact K' →
      ∃ h : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport h ∧
        (∀ᶠ y in l, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, u.tsupport ⊆ K → ∀ x ∈ K',
          (P y).val ((Q y).val u) x = (P y).val (h • (Q y).val u) x) ∧
        ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, u.tsupport ⊆ K → ∀ x ∈ K',
          P₀.val (Q₀.val u) x = P₀.val (h • Q₀.val u) x) :
    Tendsto (fun y ↦ (⟨(P y).val ∘ₗ (Q y).val,
      comp_mem_sectionClassicalPseudodifferentialOperators (P y).property (Q y).property⟩ :
        ΨEG (m + m'))) l
      (𝓝 ⟨P₀.val ∘ₗ Q₀.val,
        comp_mem_sectionClassicalPseudodifferentialOperators P₀.property Q₀.property⟩) := by
  refine tendsto_nhds_iff.2 fun t _ ψ hψ v t' _ χ hχ ℓ ↦
    classicalPseudodifferentialOperators.tendsto_of_forall_isCompact fun K K' hK hK' ↦ ?_
  obtain ⟨h, hh, h₁, h₂⟩ := H K K' hK hK'
  have hs {f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : tsupport f ⊆ K) :
      (f • t.cutoffFrameSection ψ hψ v).tsupport ⊆ K :=
    (ContMDiffSection.tsupport_smul_function_subset_of_normedAlgebra _ _).trans
      (inter_subset_left.trans hf)
  refine ⟨_, _, (tendsto_nhds_iff.1 (((continuous_comp_smul_comp hh).tendsto (P₀, Q₀)).comp
    (hP.prodMk_nhds hQ))) t ψ hψ v t' χ hχ ℓ, h₁.mono fun y hy f hf x hx ↦ ?_, fun f hf x hx ↦ ?_⟩
  · simp [hy _ (hs hf) x hx]
  · simp [h₂ _ (hs hf) x hx]

/-- **Convergence of composites, with uniform proper support on the left.** Let `P y → P₀` and
`Q y → Q₀` be convergent families of classical pseudodifferential operators `Γ(F) → Γ(G)` of order
`m` and `Γ(E) → Γ(F)` of order `m'`, over a manifold modelled on `ℝⁿ`, `n ≠ 0`. Suppose that for
every compact set `K` there is a compact set `K'` such that eventually the outputs of `P y` over `K`
depend only on the inputs on `K'`. Then `P y ∘ Q y → P₀ ∘ Q₀` in the operators of order `m + m'`. -/
theorem tendsto_comp_of_eventually_eqOn {Y : Type*} {l : Filter Y}
    {P : Y → ΨFG m} {P₀ : ΨFG m} {Q : Y → ΨEF m'} {Q₀ : ΨEF m'}
    (hP : Tendsto P l (𝓝 P₀)) (hQ : Tendsto Q l (𝓝 Q₀))
    (hK : ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      ∀ᶠ y in l, ∀ u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
        (∀ x ∈ K', u x = v x) → ∀ x ∈ K, (P y).val u x = (P y).val v x) :
    Tendsto (fun y ↦ (⟨(P y).val ∘ₗ (Q y).val,
      comp_mem_sectionClassicalPseudodifferentialOperators (P y).property (Q y).property⟩ :
        ΨEG (m + m'))) l
      (𝓝 ⟨P₀.val ∘ₗ Q₀.val,
        comp_mem_sectionClassicalPseudodifferentialOperators P₀.property Q₀.property⟩) := by
  refine tendsto_comp_of_forall_exists_hasCompactSupport hP hQ fun _ K' _ hK' ↦ ?_
  obtain ⟨K₁, hK₁, h₁⟩ := hK K' hK'
  obtain ⟨K₂, hK₂, h₂⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1 P₀.property).1
    |>.exists_isCompact_forall_eqOn hK'
  obtain ⟨h, hhc, hh⟩ := (hK₁.union hK₂).exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  have hu (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (x : M) (hx : x ∈ K₁ ∪ K₂) :
      u x = (h • u) x := by
    simp [hh.self_of_nhdsSet x hx]
  exact ⟨h, hhc, h₁.mono fun y hy u _ ↦ hy _ _ fun x hx ↦ hu _ x (.inl hx),
    fun u _ ↦ h₂ _ _ fun x hx ↦ hu _ x (.inr hx)⟩

/-- **Convergence of composites, with uniform proper support on the right.** Let `P y → P₀` and
`Q y → Q₀` be convergent families of classical pseudodifferential operators `Γ(F) → Γ(G)` of order
`m` and `Γ(E) → Γ(F)` of order `m'`, over a manifold modelled on `ℝⁿ`, `n ≠ 0`. Suppose that for
every compact set `K` there is a compact set `K'` such that eventually `Q y` sends the sections
supported in `K` to sections supported in `K'`. Then `P y ∘ Q y → P₀ ∘ Q₀` in the operators of order
`m + m'`. -/
theorem tendsto_comp_of_eventually_tsupport_subset {Y : Type*} {l : Filter Y}
    {P : Y → ΨFG m} {P₀ : ΨFG m} {Q : Y → ΨEF m'} {Q₀ : ΨEF m'}
    (hP : Tendsto P l (𝓝 P₀)) (hQ : Tendsto Q l (𝓝 Q₀))
    (hK : ∀ K : Set M, IsCompact K → ∃ K' : Set M, IsCompact K' ∧
      ∀ᶠ y in l, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
        u.tsupport ⊆ K → ((Q y).val u).tsupport ⊆ K') :
    Tendsto (fun y ↦ (⟨(P y).val ∘ₗ (Q y).val,
      comp_mem_sectionClassicalPseudodifferentialOperators (P y).property (Q y).property⟩ :
        ΨEG (m + m'))) l
      (𝓝 ⟨P₀.val ∘ₗ Q₀.val,
        comp_mem_sectionClassicalPseudodifferentialOperators P₀.property Q₀.property⟩) := by
  refine tendsto_comp_of_forall_exists_hasCompactSupport hP hQ fun K _ hKc _ ↦ ?_
  obtain ⟨K₁, hK₁, h₁⟩ := hK K hKc
  obtain ⟨K₂, hK₂, h₂, -⟩ := isSectionProperlySupported_iff.1
    (mem_sectionClassicalPseudodifferentialOperators_iff.1 Q₀.property).1 K hKc
  obtain ⟨h, hhc, hh⟩ := (hK₁.union hK₂).exists_contMDiffMap_complex_one_nhds_hasCompactSupport
    𝓘(ℝ, CoordinateSpace n)
  have hu {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} (hu : u.tsupport ⊆ K₁ ∪ K₂) : h • u = u :=
    ContMDiffSection.ext fun x ↦ by
      by_cases hx : x ∈ u.tsupport
      · simp [hh.self_of_nhdsSet x (hu hx)]
      · simp [u.eq_zero_of_notMem_tsupport hx]
  exact ⟨h, hhc, h₁.mono fun y hy u huK _ _ ↦ by rw [hu ((hy u huK).trans subset_union_left)],
    fun u huK _ _ ↦ by rw [hu ((h₂ u huK).trans subset_union_right)]⟩

/-- **Composition with a fixed operator on the left is continuous.** Over a manifold modelled on
`ℝⁿ`, `n ≠ 0`, not necessarily compact, for a fixed classical pseudodifferential operator
`P : Γ(F) → Γ(G)` of order `m` the composite `P ∘ Q`, of order `m + m'`, depends continuously on the
operator `Q : Γ(E) → Γ(F)` of order `m'`. -/
theorem continuous_const_comp (P : ΨFG m) :
    Continuous fun Q : ΨEF m' ↦ (⟨P.val ∘ₗ Q.val,
      comp_mem_sectionClassicalPseudodifferentialOperators P.property Q.property⟩ : ΨEG (m + m')) :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_comp_of_eventually_eqOn tendsto_const_nhds tendsto_id fun _ hK ↦
      let ⟨K', hK', h⟩ := (mem_sectionClassicalPseudodifferentialOperators_iff.1 P.property).1
        |>.exists_isCompact_forall_eqOn hK
      ⟨K', hK', .of_forall fun _ ↦ h⟩

/-- **Composition with a fixed operator on the right is continuous.** Over a manifold modelled on
`ℝⁿ`, `n ≠ 0`, not necessarily compact, for a fixed classical pseudodifferential operator
`Q : Γ(E) → Γ(F)` of order `m'` the composite `P ∘ Q`, of order `m + m'`, depends continuously on
the operator `P : Γ(F) → Γ(G)` of order `m`. -/
theorem continuous_comp_const (Q : ΨEF m') :
    Continuous fun P : ΨFG m ↦ (⟨P.val ∘ₗ Q.val,
      comp_mem_sectionClassicalPseudodifferentialOperators P.property Q.property⟩ : ΨEG (m + m')) :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_comp_of_eventually_tsupport_subset tendsto_id tendsto_const_nhds fun K hK ↦
      let ⟨K', hK', h, _⟩ := isSectionProperlySupported_iff.1
        (mem_sectionClassicalPseudodifferentialOperators_iff.1 Q.property).1 K hK
      ⟨K', hK', .of_forall fun _ ↦ h⟩

/-- **Composition is continuous over a compact manifold.** Over a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, the composite `P ∘ Q` of classical pseudodifferential operators `Q : Γ(E) → Γ(F)` of order
`m'` and `P : Γ(F) → Γ(G)` of order `m`, an operator of order `m + m'`, depends jointly continuously
on `P` and `Q`. -/
theorem continuous_comp [CompactSpace M] :
    Continuous fun R : ΨFG m × ΨEF m' ↦ (⟨R.1.val ∘ₗ R.2.val,
      comp_mem_sectionClassicalPseudodifferentialOperators R.1.property R.2.property⟩ :
        ΨEG (m + m')) :=
  (continuous_comp_smul_comp (h := 1) (.of_compactSpace _)).congr fun R ↦ Subtype.ext <| by simp

end TauCeti.sectionClassicalPseudodifferentialOperators
