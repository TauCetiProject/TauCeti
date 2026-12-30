/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.FilteredAlgebra
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Manifold.Topology.Compact
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology.Localization
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.ScalarTopology
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.SmoothFamily
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# The Fréchet space of pseudodifferential operators between bundles on a compact manifold

Let `E`, `F` be smooth complex vector bundles, with finite-dimensional model fibres `V`, `W`, over a
compact manifold `M` modelled on `ℝⁿ`, `n ≠ 0`. The classical pseudodifferential operators
`Γ(E) → Γ(F)` of order `m` carry the coarsest topology for which all matrix entries, operators of
order `m` on functions, are continuous
(`TauCeti.sectionClassicalPseudodifferentialOperators.instTopologicalSpace`). On a compact manifold
finitely many entries determine the operator: there are finitely many cut-off frame coefficients
`ρₐ ℓₐ(tₐ u)` of the sections `u` of `E`, smooth sections `σₐ` of `F` and matrix entries `P ↦ Pₐ`
such that

`P u = ∑ₐ Pₐ(ρₐ ℓₐ(tₐ u)) σₐ`

for every `P` and `u`
(`TauCeti.sectionClassicalPseudodifferentialOperators.exists_forall_eq_sum_comp_entry_comp`). So the
operators of order `m` between the bundles are a closed subspace of a finite power of the Fréchet
space of operators of order `m` on functions, and form a Fréchet space.

As for operators on functions, the extension `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, depends
continuously on the operator in the operator norm
(`TauCeti.sectionClassicalPseudodifferentialOperators.continuous_sectionChartSobolevExtension`). So
every family of operators that is continuous for the coefficient and remainder seminorms of its
local symbols, for instance a continuous lift of a homotopy of principal symbols
(`TauCeti.exists_continuous_sectionClassicalPrincipalSymbolLinearMap_eq`), is continuous in the
operator norm between Sobolev spaces of all orders, for all choices of chart and frame data.
Conversely, by the closed graph theorem a linear map `L` from a Fréchet space to the operators of
order `m` is continuous when, for one order `q`, `a ↦ (L a) u` is continuous into `H^q(M; F)` for
every smooth section `u`, in particular when one of the extensions of `L a` depends continuously on
`a` in the operator norm. It follows that composition is jointly continuous. Likewise `P u` depends
jointly continuously on the operator `P` and on the smooth section `u`, in the `C^∞` topology
`ContMDiffSection.frameTopology`: its class in one Sobolev space depends continuously on `P` and on
`u` separately, and separately continuous bilinear maps of Fréchet spaces are continuous.

The hypothesis `n ≠ 0` cannot be dropped, already for operators on functions: see
`TauCeti.Analysis.Pseudodifferential.Manifold.Topology.Compact`.

## Main results

All declarations are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `exists_forall_eq_sum_comp_entry_comp`: an operator is a sum of finitely many of its matrix
  entries, tensored with cut-off frames.
* `instFirstCountableTopology` and `instCompleteSpace`: the operators of order `m` form a Fréchet
  space. They are Hausdorff over every manifold modelled on `ℝⁿ`, `n ≠ 0` (`instT2Space`, in
  `TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology`).
* `continuous_sectionChartSobolevExtension`: the extension to Sobolev spaces is continuous for the
  operator norm.
* `continuous_of_forall_continuous_toSectionChartSobolevSpace` and
  `continuous_of_continuous_sectionChartSobolevExtension`: automatic continuity of linear maps from
  Fréchet spaces, tested on smooth sections in one Sobolev space, or in one Sobolev operator norm.
* `continuous_eval`: joint continuity of `(P, u) ↦ P u`.
* `continuous_comp`: composition is jointly continuous.
* `instContinuousMul` and `continuous_pow_of_continuous`: multiplication of operators of order `0`
  is jointly continuous, and the powers `P ^ k`, of order `k m`, of a continuous family are
  continuous.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
* R. B. Melrose, *Introduction to Microlocal Analysis*, §5.3.
* W. Rudin, *Functional Analysis*, 2nd ed., Theorems 2.15 and 2.17 (the closed graph theorem and
  separately continuous bilinear maps).
-/

public section

noncomputable section

open Bundle Filter Module OpenPartialHomeomorph Set TauCeti Topology
open scoped ContDiff Manifold Distributions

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
  {m : ℝ}

/-! ### The Fréchet space of operators on a compact manifold -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W]

variable (n V E W F) in
/-- **Finitely many matrix entries determine the operator.** On a compact manifold there are
finitely many cut-off frame coefficients `u ↦ ρₐ ℓₐ(tₐ u)` of the sections `u` of `E`, matrix
entries `P ↦ Pₐ` and smooth sections `σₐ` of `F` such that every classical pseudodifferential
operator `P` from `Γ(E)` to `Γ(F)`, of any order `m`, is `u ↦ ∑ₐ Pₐ(ρₐ ℓₐ(tₐ u)) σₐ`. The
trivializations are the preferred ones at points `xₐ` for `E` and `yₐ` for `F`. -/
theorem exists_forall_eq_sum_comp_entry_comp :
    ∃ (α : Type u) (_ : Fintype α) (x y : α → M)
      (ρ θ χ : α → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hρ : ∀ a, tsupport (ρ a) ⊆ (trivializationAt V E (x a)).baseSet)
      (hθ : ∀ a, tsupport (θ a) ⊆ (trivializationAt V E (x a)).baseSet)
      (hχ : ∀ a, tsupport (χ a) ⊆ (trivializationAt W F (y a)).baseSet)
      (v : α → V) (ℓ : α → V →L[ℂ] ℂ) (ℓ' : α → W →L[ℂ] ℂ)
      (σ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      ∀ {m : ℝ} (P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
          (W := W) (F := F) m),
        P.val = ∑ a, (LinearMap.toSpanSingleton _ _ (σ a)).restrictScalars ℂ ∘ₗ
          (entry (trivializationAt V E (x a)) (θ a) (hθ a) (v a) (trivializationAt W F (y a)) (χ a)
            (hχ a) (ℓ' a) P).val ∘ₗ
          (trivializationAt V E (x a)).cutoffFrameCoeff (ρ a) (hρ a) (ℓ a) := by
  obtain ⟨α, _, x, y, ρ, θ, χ, hρ, hθ, hχ, v, ℓ, ℓ', σ, h⟩ :=
    exists_forall_apply_eq_sum_entry_apply_smul n V E W F (M := M) isCompact_univ isCompact_univ
  exact ⟨α, inferInstance, x, y, ρ, θ, χ, hρ, hθ, hχ, v, ℓ, ℓ', σ, fun P ↦ LinearMap.ext fun u ↦
    ContMDiffSection.ext fun z ↦ by
      simpa [LinearMap.sum_apply] using h P u (fun z hz ↦ (hz (mem_univ z)).elim) z (mem_univ z)⟩

variable [NeZero n]

variable (n V E W F m) in
/-- The operators of order `m` between bundles over a compact manifold are, as a topological vector
space, a closed subspace of a finite power of the operators of order `m` on functions. -/
private theorem exists_isClosedEmbedding :
    ∃ (α : Type u) (S : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m →ₗ[ℂ] (α → classicalPseudodifferentialOperators (n := n) (M := M) m)),
      Finite α ∧ IsClosedEmbedding S := by
  obtain ⟨α, _, x, y, ρ, θ, χ, hρ, hθ, hχ, v, ℓ, ℓ', σ, h⟩ :=
    exists_forall_eq_sum_comp_entry_comp n V E W F
  refine ⟨α, LinearMap.pi fun a ↦ entry (trivializationAt V E (x a)) (θ a) (hθ a) (v a)
    (trivializationAt W F (y a)) (χ a) (hχ a) (ℓ' a), inferInstance, ?_⟩
  -- Tensoring with the cut-off frames is a continuous left inverse.
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun A ↦ ∑ a, ⟨_,
      toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
        (A a).property (trivializationAt V E (x a)) (ρ a) (hρ a) (ℓ a) (σ a)⟩)
    (fun P ↦ Subtype.ext ?_) ?_ ?_
  · rw [AddSubmonoidClass.coe_finsetSum]
    exact (h P).symm
  · exact continuous_finsetSum _ fun a _ ↦
      (continuous_toSpanSingleton_comp_comp_cutoffFrameCoeff (trivializationAt V E (x a)) (ρ a)
        (hρ a) (ℓ a) (σ a)).comp (continuous_apply a)
  · exact continuous_pi fun a ↦ continuous_entry (trivializationAt V E (x a)) (θ a) (hθ a) (v a)
      (trivializationAt W F (y a)) (χ a) (hχ a) (ℓ' a)

instance instFirstCountableTopology :
    FirstCountableTopology (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
      (W := W) (F := F) m) :=
  let ⟨_, _, _, hS⟩ := exists_isClosedEmbedding n V E W F m
  hS.isInducing.firstCountableTopology

/-- **The pseudodifferential operators between bundles over a compact manifold are complete.** Over
a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, the classical pseudodifferential operators of order
`m` between two bundles are complete for the coefficient and remainder seminorms of the chart
symbols of their matrix entries, hence form a Fréchet space. -/
instance instCompleteSpace :
    CompleteSpace (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m) :=
  let ⟨_, _, _, hS⟩ := exists_isClosedEmbedding n V E W F m
  (completeSpace_iff_isComplete_range (AddMonoidHom.isUniformInducing_of_isInducing
    hS.isInducing)).2 hS.isClosed_range.isComplete

/-! ### Sobolev operator norms -/

section Sobolev

variable {ι κ ν μ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W} {s q : ℝ}

omit [CompactSpace M] in
/-- **The Sobolev extension is continuous in the operator norm.** Over a compact manifold modelled
on `ℝⁿ`, `n ≠ 0`, the extension `H^s(M; E) → H^q(M; F)`, `q ≤ s - m`, of a classical
pseudodifferential operator of order `m` depends continuously on the operator, in the operator norm.
In particular the extensions of a continuous family of operators form a norm continuous family. -/
theorem continuous_sectionChartSobolevExtension
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P.val s q := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he ψ hψ
  obtain ⟨α, _, x, y, ρ₀, θ₀, χ₀, hρ₀, hθ₀, hχ₀, v, ℓ, ℓ', σ, h⟩ :=
    exists_forall_eq_sum_comp_entry_comp n V E W F
  obtain ⟨N, c, φ₀, hφ₀⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one
    (E := CoordinateSpace n) (M := M)
  replace hφ₀ := fun x ↦ hφ₀ x (mem_univ x)
  -- Each term is a scalar operator, depending continuously on `P`, tensored with cut-off frames.
  have hterm (a : α) :=
    continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff (t := t)
    (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hφ₀ hφ₀
    (fun P ↦ Subtype.property _) hq
    ((classicalPseudodifferentialOperators.continuous_chartSobolevExtension (m := m)
      (hc := fun i ↦ IsManifold.chart_mem_maximalAtlas (c i))
      (hc' := fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) hφ₀ hq).comp
      (continuous_entry (trivializationAt V E (x a)) (θ₀ a) (hθ₀ a) (v a)
        (trivializationAt W F (y a)) (χ₀ a) (hχ₀ a) (ℓ' a)))
    (trivializationAt V E (x a)) (ρ₀ a) (hρ₀ a) (ℓ a) (σ a)
  refine (sum_mem_and_continuous_sectionChartSobolevExtension Finset.univ hψ hρψ hq fun a _ ↦
    ⟨fun P ↦
      toSpanSingleton_comp_comp_cutoffFrameCoeff_mem_sectionClassicalPseudodifferentialOperators
        (Subtype.property _) _ _ _ _ _, hterm a⟩).2.congr fun P ↦ ?_
  exact congrArg (fun A ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' A s q)
    (h P).symm

variable (he' φ t' χ hχ b' q) in
/-- For every smooth section `u` of `E`, the image of `P u` in `H^q(M; F)` depends continuously on
the operator `P` of order `m`. -/
theorem continuous_toSectionChartSobolevSpace_apply (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    Continuous fun P : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m ↦
      toSectionChartSobolevSpace he' φ t' χ hχ b' q (P.val u) := by
  obtain ⟨_, _, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  have hq : q ≤ q + m - m := by simp
  exact ((continuous_sectionChartSobolevExtension (hρ := hρ) (b := finBasis ℂ V) hψ hρψ
    hq).clm_apply continuous_const).congr fun P ↦
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem P.property hψ hρψ hq u

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A] [ContinuousSMul ℂ A]

omit [CompactSpace M] in
/-- **Automatic continuity, tested on smooth sections in one Sobolev space.** Let `L` be a linear
map from a Fréchet space `A`, or more generally a complete metrizable topological vector space, to
the classical pseudodifferential operators of order `m` between two bundles over a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`. If for one order `q` and every smooth section `u` the image of `(L a) u`
in `H^q(M; F)` depends continuously on `a`, then `L` is continuous. -/
theorem continuous_of_forall_continuous_toSectionChartSobolevSpace
    (L : A →ₗ[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hL : ∀ u, Continuous fun a ↦ toSectionChartSobolevSpace he' φ t' χ hχ b' q ((L a).val u)) :
    Continuous L := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one he' φ hφ
  exact L.continuous_of_injective_comp_eq (continuous_pi hL)
    (continuous_pi (continuous_toSectionChartSobolevSpace_apply he' φ t' χ hχ b' q))
    (fun _ _ h ↦ Subtype.ext <| LinearMap.ext fun u ↦
      toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ q (congrFun h u)) fun _ ↦ rfl

omit [CompactSpace M] in
/-- **Automatic continuity, tested in one Sobolev operator norm.** Let `L` be a linear map from a
Fréchet space `A`, or more generally a complete metrizable topological vector space, to the
classical pseudodifferential operators of order `m` between two bundles over a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`. If for one pair `q ≤ s - m` the extension `H^s(M; E) → H^q(M; F)` of
`L a` depends continuously on `a` in the operator norm, then `L` is continuous. -/
theorem continuous_of_continuous_sectionChartSobolevExtension
    (L : A →ₗ[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m)
    (hL : Continuous fun a ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (L a).val s q) :
    Continuous L :=
  continuous_of_forall_continuous_toSectionChartSobolevSpace L hφ hχφ fun u ↦
    (hL.clm_apply continuous_const).congr fun a ↦
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (L a).property hψ hρψ hq u

end Sobolev

/-! ### Action on smooth sections -/

open ContMDiffSection TopologicalSpace in
/-- **Joint continuity of the action on smooth sections.** Over a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`, the section `P u` depends jointly continuously on the classical pseudodifferential operator
`P : Γ(E) → Γ(F)` of order `m`, in the topology of the local symbols, and on the smooth section `u`,
in the `C^∞` topology. The topologies on sections are the `ContMDiffSection.frameTopology` of any
covering families of smooth frames. -/
theorem continuous_eval {κ : Type*} (f : κ → Trivialization W (π W F))
    [∀ j, MemTrivializationAtlas (f j)] (U : κ → Opens M)
    (hU : ∀ j, (U j : Set M) ⊆ (f j).baseSet) (hcover : ∀ x, ∃ j, x ∈ U j)
    {ι : Type*} (e : ι → Trivialization V (π V E))
    [∀ i, MemTrivializationAtlas (e i)] (O : ι → Opens M)
    (hO : ∀ i, (O i : Set M) ⊆ (e i).baseSet) (hcoverO : ∀ x, ∃ i, x ∈ O i) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
    Continuous fun z : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
        (W := W) (F := F) m × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ↦ z.1.val z.2 := by
  let := frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO
  have := isUniformAddGroup_frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO
  have := completeSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO hcoverO
  have := metrizableSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) e O hO hcoverO
  have := continuousSMul_frameTopology_ofNormedAlgebra (𝕜' := ℂ) (I := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) e O hO
  let := frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  have := isUniformAddGroup_frameUniformSpace (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  have := completeSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU hcover
  have := metrizableSpace_frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU hcover
  have := polynormableSpace_frameTopology_ofNormedAlgebra (𝕜' := ℂ)
    (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  obtain ⟨_, _, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  obtain ⟨_, _, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  -- Test `P u` in `H^0(M; F)`.
  refine (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
    m).subtype.continuous_uncurry_of_injective
      (continuous_toSectionChartSobolevSpace _ φ _ χ hχ (finBasis ℂ W) f U hU hcover 0)
      (toSectionChartSobolevSpace_injective _ φ _ χ hχ _ hφ hχφ 0)
      (continuous_toSectionChartSobolevSpace_apply _ φ _ χ hχ _ 0) fun P ↦ ?_
  exact ((sectionChartSobolevExtension _ ψ _ ρ hρ (finBasis ℂ V) _ φ _ χ hχ (finBasis ℂ W) P.val m
    0).continuous.comp (continuous_toSectionChartSobolevSpace _ ψ _ ρ hρ _ e O hO hcoverO m)).congr
      fun u ↦ sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem P.property hψ hρψ
        (sub_self m).ge u

/-! ### Composition -/

/-- **Composition is continuous.** Over a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, the composite
`P ∘ Q` of classical pseudodifferential operators `Q : Γ(E) → Γ(F)` of order `m'` and
`P : Γ(F) → Γ(G)` of order `m`, an operator of order `m + m'`, depends jointly continuously on `P`
and `Q`. -/
theorem continuous_comp {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [FiniteDimensional ℂ U] {G : M → Type*} [TopologicalSpace (TotalSpace U G)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle U G] [VectorBundle ℝ U G] [VectorBundle ℂ U G]
    [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)] {m' : ℝ} :
    Continuous fun R : sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F)
          (W := U) (F := G) m ×
        sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
          m' ↦
      (⟨R.1.val ∘ₗ R.2.val,
        comp_mem_sectionClassicalPseudodifferentialOperators R.1.property R.2.property⟩ :
          sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := U) (F := G)
            (m + m')) := by
  let B : sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := U) (F := G)
        m →ₗ[ℂ]
      sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m' →ₗ[ℂ]
      sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := U) (F := G)
        (m + m') :=
    LinearMap.mk₂ ℂ (fun P Q ↦ ⟨P.val ∘ₗ Q.val,
        comp_mem_sectionClassicalPseudodifferentialOperators P.property Q.property⟩)
      (fun _ _ _ ↦ Subtype.ext (LinearMap.add_comp _ _ _))
      (fun _ _ _ ↦ Subtype.ext (LinearMap.smul_comp _ _ _))
      (fun _ _ _ ↦ Subtype.ext (LinearMap.comp_add _ _ _))
      (fun _ _ _ ↦ Subtype.ext (LinearMap.comp_smul _ _ _))
  obtain ⟨_, _, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  obtain ⟨_, _, ϑ, σ, hϑ, hσ, hσϑ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := U) (V := G)
  -- Test the composite on smooth sections `u` in `H^0(M; G)`: `P (Q u)` is the value at
  -- `Q u ∈ H^m(M; F)` of the extension of `P` to `H^m(M; F) → H^0(M; G)`.
  refine LinearMap.continuous_uncurry_of_injective (𝕜 := ℂ)
    (E := sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := U)
      (F := G) m)
    (F := sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m')
    (G := sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := U)
      (F := G) (m + m'))
    B (g := fun R u ↦ toSectionChartSobolevSpace _ ϑ _ σ hσ (finBasis ℂ U) 0 (R.val u))
    (continuous_pi (continuous_toSectionChartSobolevSpace_apply _ ϑ _ σ hσ _ 0))
    (fun _ _ h ↦ Subtype.ext <| LinearMap.ext fun u ↦
      toSectionChartSobolevSpace_injective _ ϑ _ σ hσ _ hϑ hσϑ 0 (congrFun h u))
    (fun Q ↦ continuous_pi fun u ↦ ?_) fun P ↦ continuous_pi fun u ↦ ?_
  · exact continuous_toSectionChartSobolevSpace_apply _ ϑ _ σ hσ _ 0 (Q.val u)
  exact ((sectionChartSobolevExtension _ φ _ χ hχ (finBasis ℂ W) _ ϑ _ σ hσ (finBasis ℂ U) P.val m
    0).continuous.comp (continuous_toSectionChartSobolevSpace_apply _ φ _ χ hχ _ m u)).congr
      fun Q : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
          (F := F) m' ↦
        sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem P.property hφ hχφ
          (sub_self m).ge (Q.val u)

/-- The classical pseudodifferential operators on the sections of `E`, by their order. -/
local notation "Ψ" => sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E)
  (W := V) (F := E)

/-- Composition of classical pseudodifferential operators of order `0` is jointly continuous. -/
instance instContinuousMul : ContinuousMul (Ψ 0) where
  continuous_mul := (continuous_mk_congr (add_zero 0) continuous_comp).congr fun _ ↦
    Subtype.ext (coe_mul_eq_comp _ _)

/-- The powers `P x ^ k`, `k : ℕ`, of a continuous family of classical pseudodifferential operators
of order `m` form a continuous family of operators of order `k m`, on a compact manifold. -/
theorem continuous_pow_of_continuous {X : Type*} [TopologicalSpace X]
    {P : X → Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : ∀ x, P x ∈ Ψ m) (hc : Continuous fun x ↦ (⟨P x, hP x⟩ : Ψ m)) (k : ℕ) :
    Continuous fun x ↦ (⟨P x ^ k, pow_mem_sectionClassicalPseudodifferentialOperators (hP x) k⟩ :
      Ψ (k * m)) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact continuous_of_const fun _ _ ↦ rfl
  | succ k ih =>
    simp only [pow_succ, Module.End.mul_eq_comp]
    exact continuous_mk_congr (m := k * m + m) (by push_cast; ring)
      (continuous_comp.comp (ih.prodMk hc))

end TauCeti.sectionClassicalPseudodifferentialOperators
