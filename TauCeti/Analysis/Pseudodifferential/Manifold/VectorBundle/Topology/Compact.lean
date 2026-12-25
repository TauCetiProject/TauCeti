/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Topology
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Manifold.Topology.Compact
import TauCeti.Topology.Algebra.Group.Baire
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
Conversely, by the closed graph theorem a linear map from a Fréchet space to the operators of order
`m` is continuous when one of these extensions depends continuously on the parameter, and it follows
that composition is jointly continuous.

The hypothesis `n ≠ 0` cannot be dropped, already for operators on functions: see
`TauCeti.Analysis.Pseudodifferential.Manifold.Topology.Compact`.

## Main results

All declarations are in the namespace `TauCeti.sectionClassicalPseudodifferentialOperators`.

* `exists_forall_eq_sum_comp_entry_comp`: an operator is a sum of finitely many of its matrix
  entries, tensored with cut-off frames.
* `instT2Space`, `instFirstCountableTopology` and `instCompleteSpace`: the operators of order `m`
  form a Fréchet space.
* `continuous_sectionChartSobolevExtension`: the extension to Sobolev spaces is continuous for the
  operator norm.
* `continuous_of_continuous_sectionChartSobolevExtension`: automatic continuity of linear maps from
  Fréchet spaces, tested in one Sobolev operator norm.
* `continuous_comp`: composition is jointly continuous.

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

/-! ### The uniform structure -/

/-- The uniform structure of the additive group of the classical pseudodifferential operators of
order `m` between bundles. -/
instance instUniformSpace :
    UniformSpace
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance instIsUniformAddGroup :
    IsUniformAddGroup
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  isUniformAddGroup_of_addCommGroup

open scoped ComplexOrder in
instance instPolynormableSpace :
    PolynormableSpace ℂ
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
  have : LocallyConvexSpace ℂ
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
    locallyConvexSpace_RCLike_iff.2 inferInstance
  have : ContinuousSMul ℝ
      (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W) (F := F)
        m) :=
    IsScalarTower.continuousSMul ℂ
  LocallyConvexSpace.toPolynormableSpace

/-! ### The Fréchet space of operators on a compact manifold -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W]

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [VectorBundle ℝ V E]
  [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, AddCommGroup (F x)] [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [VectorBundle ℝ W F]
  [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  [NormedSpace ℂ V] [NormedSpace ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
variable (n V E W F) in
/-- On a compact manifold there are finitely many smooth functions `ρₓ` adding up to `1`, and
cutoffs `θₓ` equal to `1` on the support of `ρₓ`, all supported in the common base sets of the
preferred trivializations of `E` and `F` at the points `x`. -/
private theorem exists_finset_sum_eq_one_cutoff :
    ∃ (S : Finset M) (ρ θ : M → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯),
      (∀ x, tsupport (θ x) ⊆ (trivializationAt V E x).baseSet) ∧
        (∀ x, tsupport (θ x) ⊆ (trivializationAt W F x).baseSet) ∧
        (∀ x, ∀ y ∈ tsupport (ρ x), θ x y = 1) ∧
        (∀ x, tsupport (ρ x) ⊆ (trivializationAt V E x).baseSet) ∧
        (∀ x, tsupport (ρ x) ⊆ (trivializationAt W F x).baseSet) ∧ ∀ y, ∑ x : S, ρ x y = 1 := by
  obtain ⟨ρ, θ, hρF, hθE, hθF, -, hθf, hθρ, hρ1⟩ :=
    exists_finsum_eq_one_cutoff_eq_one_on_tsupport_subset_baseSet (n := n) V E W F
  have hρθ (x : M) : tsupport (ρ x) ⊆ tsupport (θ x) := fun y hy ↦
    subset_tsupport _ (by simp [hθρ x y hy])
  -- By compactness only finitely many of the `ρₓ` are nonzero.
  have hfin : {x | (tsupport (θ x)).Nonempty}.Finite := hθf.finite_nonempty_of_compact
  refine ⟨hfin.toFinset, ρ, θ, hθE, hθF, hθρ, fun x ↦ (hρθ x).trans (hθE x), hρF, fun y ↦ ?_⟩
  rw [Finset.sum_coe_sort hfin.toFinset fun x ↦ ρ x y, ← hρ1 y]
  exact (finsum_eq_sum_of_support_subset _ fun x hx ↦
    hfin.mem_toFinset.2 ⟨y, hρθ x (subset_tsupport _ hx)⟩).symm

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
  obtain ⟨S, ρ, θ, hθE, hθF, hθρ, hρE, hρF, hS⟩ := exists_finset_sum_eq_one_cutoff n V E W F
  let b := finBasis ℂ V
  let b' := finBasis ℂ W
  refine ⟨(S × S) × (Fin (finrank ℂ W) × Fin (finrank ℂ V)), inferInstance, fun a ↦ a.1.2,
    fun a ↦ a.1.1, fun a ↦ ρ a.1.2, fun a ↦ θ a.1.2, fun a ↦ ρ a.1.1, fun a ↦ hρE _,
    fun a ↦ hθE _, fun a ↦ hρF _, fun a ↦ b a.2.2,
    fun a ↦ (b.coord a.2.2).toContinuousLinearMap, fun a ↦ (b'.coord a.2.1).toContinuousLinearMap,
    fun a ↦ (trivializationAt W F (a.1.1 : M)).cutoffFrameSection (θ a.1.1) (hθF _) (b' a.2.1),
    fun P ↦ LinearMap.ext fun u ↦ ?_⟩
  -- The entries over the `j`-th trivialization of `E` give `P (ρⱼ u)`, and `∑ⱼ ρⱼ u = u`.
  have hu : ∑ j : S, ContMDiffMap.ofReal (ρ j) • u = u := ContMDiffSection.ext fun z ↦ by
    simp only [ContMDiffSection.coe_sum, Finset.sum_apply,
      ContMDiffSection.smul_apply_of_normedAlgebra, ContMDiffMap.ofReal_apply]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hS z, Complex.ofReal_one, one_smul]
  have hcoeff (i : S) (l : Fin (finrank ℂ W)) :
      ∑ j : S, ∑ k, sectionEntry (trivializationAt V E (j : M)) (θ j) (hθE _) (b k)
          (trivializationAt W F (i : M)) (ρ i) (hρF _) (b'.coord l).toContinuousLinearMap P.val
          ((trivializationAt V E (j : M)).cutoffFrameCoeff (ρ j) (hρE _)
            (b.coord k).toContinuousLinearMap u) =
        (trivializationAt W F (i : M)).cutoffFrameCoeff (ρ i) (hρF _)
          (b'.coord l).toContinuousLinearMap (P.val u) := by
    conv_rhs => rw [← hu, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cutoffFrameCoeff_map_smul_eq_sum_sectionEntry (trivializationAt V E (j : M)) (θ j) (hθE _)
      (trivializationAt W F (i : M)) (ρ i) (hρF _) _ P.val (hθρ j) b u]
    simp only [(trivializationAt V E (j : M)).ofReal_mul_cutoffFrameCoeff_of_eq_one (ρ j) (hρE _)
      (θ j) (hθE _) (hθρ j)]
  -- The coefficients over the `i`-th trivialization of `F` give `ρᵢ P u`, and `∑ᵢ ρᵢ P u = P u`.
  have hP : P.val u = ∑ i : S, ∑ l, (trivializationAt W F (i : M)).cutoffFrameCoeff (ρ i) (hρF _)
      (b'.coord l).toContinuousLinearMap (P.val u) •
        (trivializationAt W F (i : M)).cutoffFrameSection (θ i) (hθF _) (b' l) :=
    ContMDiffSection.ext fun z ↦ by
      rw [ContMDiffSection.coe_sum, Finset.sum_apply, Finset.sum_congr rfl fun (i : S) _ ↦
        (trivializationAt W F (i : M)).sum_cutoffFrameCoeff_smul_cutoffFrameSection_apply
          (ρ i) (hρF _) (θ i) (hθF _) (hθρ i) b' (P.val u) z,
        ← Finset.sum_smul, ← Complex.ofReal_sum, hS z, Complex.ofReal_one, one_smul]
  refine hP.trans ?_
  simp only [Fintype.sum_prod_type, LinearMap.sum_apply, LinearMap.comp_apply, coe_entry_apply,
    LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← hcoeff i l]
  simp only [Finset.sum_smul]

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

instance instT2Space :
    T2Space (sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m) :=
  let ⟨_, _, _, hS⟩ := exists_isClosedEmbedding n V E W F m
  hS.isEmbedding.t2Space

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

/-- **Automatic continuity, tested in one Sobolev operator norm.** Let `L` be a linear map from a
Fréchet space `A`, or more generally a complete metrizable topological vector space, to the
classical pseudodifferential operators of order `m` between two bundles over a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`. If for one pair `q ≤ s - m` the extension `H^s(M; E) → H^q(M; F)` of
`L a` depends continuously on `a` in the operator norm, then `L` is continuous. -/
theorem continuous_of_continuous_sectionChartSobolevExtension {A : Type*} [AddCommGroup A]
    [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]
    [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A] [ContinuousSMul ℂ A]
    (L : A →ₗ[ℂ] sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m)
    (hL : Continuous fun a ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (L a).val s q) :
    Continuous L := by
  refine LinearMap.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits (R := ℂ) (E := A)
    (F := sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m) L fun a a₀ P ha hP ↦ ?_
  -- The extensions of `P` and of `L a₀` are limits of the same sequence, and an operator is
  -- determined by its extension.
  have h := tendsto_nhds_unique (((continuous_sectionChartSobolevExtension (t := t) (hρ := hρ)
      (b := b) (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') hψ hρψ hq).tendsto P).comp hP)
    ((hL.tendsto a₀).comp ha)
  refine Subtype.ext <| LinearMap.ext fun u ↦
    toSectionChartSobolevSpace_injective he' φ t' χ hχ b' hφ hχφ q ?_
  rw [← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (t := t) (hρ := hρ)
      (b := b) P.property hψ hρψ hq,
    ← sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (t := t) (hρ := hρ)
      (b := b) (L a₀).property hψ hρψ hq, h]

end Sobolev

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
  obtain ⟨_, _, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := V) (V := E)
  obtain ⟨_, _, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := W) (V := F)
  obtain ⟨_, _, ϑ, σ, hϑ, hσ, hσϑ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (F := U) (V := G)
  -- The extension of `P ∘ Q` to `H^0(M; E) → H^{-m'-m}(M; G)` is the composite of the extensions.
  have hB (P : sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := U)
        (F := G) m)
      (Q : sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
        (F := F) m') :=
    sectionChartSobolevExtension_comp_of_mem (s := 0) (q := 0 - m') (r := 0 - m' - m) (hρ := hρ)
      (hχ := hχ) (he'' := fun _ ↦ IsManifold.chart_mem_maximalAtlas _) (hσ := hσ) (ϑ := ϑ)
      (b := finBasis ℂ V) (b' := finBasis ℂ W) (b'' := finBasis ℂ U)
      Q.property P.property hψ hρψ hφ hχφ le_rfl le_rfl
  have : BaireSpace (sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F)
      (W := U) (F := G) m) :=
    baireSpace_of_complete_isUniformAddGroup
  refine LinearMap.continuous_uncurry_of_barrelledSpace (𝕜 := ℂ)
    (E := sectionClassicalPseudodifferentialOperators (n := n) (V := W) (E := F) (W := U)
      (F := G) m)
    (F := sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := W)
      (F := F) m')
    (G := sectionClassicalPseudodifferentialOperators (n := n) (V := V) (E := E) (W := U)
      (F := G) (m + m'))
    B (fun Q ↦ ?_) fun P ↦ ?_
  · exact continuous_of_continuous_sectionChartSobolevExtension (s := 0) (q := 0 - m' - m)
      (B.flip Q) hψ hρψ hϑ hσϑ (by linarith)
      (((continuous_sectionChartSobolevExtension hφ hχφ le_rfl).clm_comp
        continuous_const).congr fun P ↦ hB P Q)
  · exact continuous_of_continuous_sectionChartSobolevExtension (s := 0) (q := 0 - m' - m)
      (B P) hψ hρψ hϑ hσϑ (by linarith)
      ((continuous_const.clm_comp
        (continuous_sectionChartSobolevExtension hψ hρψ le_rfl)).congr fun Q ↦ hB P Q)

end TauCeti.sectionClassicalPseudodifferentialOperators
