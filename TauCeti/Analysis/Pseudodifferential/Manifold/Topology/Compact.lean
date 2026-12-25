/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Topology
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Manifold.ContinuousQuantization
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Splitting
import TauCeti.Topology.Algebra.Group.Baire
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# The Fréchet space of pseudodifferential operators on a compact manifold

Let `M` be a compact manifold modelled on `ℝⁿ`, `n ≠ 0`. The classical pseudodifferential operators
of order `m` on `M` carry the coarsest topology for which the symbols of all chart compressions are
continuous (`TauCeti.classicalPseudodifferentialOperators.instTopologicalSpace`). On a compact
manifold finitely many of these symbols determine the operator: there are finitely many charts `eᵢ`
of the maximal atlas and cutoffs `φᵢ`, `ψᵢ`, `φ'ᵢ`, `ψ'ᵢ` in their targets such that

`P = ∑ᵢ Op_{eᵢ}(aᵢ(P))`

for every `P`, where `aᵢ(P)` is the symbol of the compression of `P` to `eᵢ` by `φᵢ` and `ψᵢ`, and
its chart quantization is localized by `φ'ᵢ` and `ψ'ᵢ`
(`TauCeti.classicalPseudodifferentialOperators.exists_forall_eq_sum_chartQuantizationCLM`). Both
`P ↦ (aᵢ(P))ᵢ` and `(aᵢ)ᵢ ↦ ∑ᵢ Op_{eᵢ}(aᵢ)` are continuous, so the operators of order `m` are a
closed subspace of a finite power of the Fréchet space of classical symbols. They form a Fréchet
space.

## Sobolev operator norms

The extension `H^s(M) → H^t(M)`, `t ≤ s - m`, of an operator of order `m` depends continuously on
the operator, in the operator norm
(`TauCeti.classicalPseudodifferentialOperators.continuous_chartSobolevExtension`). Conversely, by
the closed graph theorem, a *linear* map from a Fréchet space to the operators of order `m` is
continuous as soon as one of these extensions depends continuously on the parameter in the operator
norm: the operator norm controls all coefficient and remainder seminorms of the symbols
(`TauCeti.classicalPseudodifferentialOperators.continuous_of_continuous_chartSobolevExtension`).
Since the extensions of a composite are the composites of the extensions, composition is separately
continuous, and it is jointly continuous because Fréchet spaces are barrelled
(`TauCeti.classicalPseudodifferentialOperators.continuous_comp`).

## Dimension zero

The hypothesis `n ≠ 0` cannot be dropped. If `n = 0`, then `M` is a finite set and the source of a
chart has at most one point, so the chart compressions do not see the off-diagonal entries of an
operator. If `M` has two points, the topology is therefore not Hausdorff, and the extensions to
Sobolev spaces do not depend continuously on the operator.

## Main results

* `TauCeti.classicalPseudodifferentialOperators.exists_forall_eq_sum_chartQuantizationCLM`:
  an operator is the sum of the chart quantizations of finitely many of its compression symbols.
* `TauCeti.classicalPseudodifferentialOperators.instT2Space`,
  `TauCeti.classicalPseudodifferentialOperators.instFirstCountableTopology` and
  `TauCeti.classicalPseudodifferentialOperators.instCompleteSpace`: the operators of order `m` form
  a Fréchet space.
* `TauCeti.classicalPseudodifferentialOperators.continuous_chartSobolevExtension`: the
  extension to Sobolev spaces is continuous for the operator norm.
* `TauCeti.classicalPseudodifferentialOperators.continuous_of_continuous_chartSobolevExtension`:
  automatic continuity of linear maps from Fréchet spaces, tested in one Sobolev operator norm.
* `TauCeti.classicalPseudodifferentialOperators.continuous_comp`: composition is jointly continuous.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1, Definition
  18.1.20 and Theorems 18.1.8, 18.1.13 and 18.1.23.
* R. B. Melrose, *Introduction to Microlocal Analysis*, §5.3.
* W. Rudin, *Functional Analysis*, 2nd ed., Theorems 2.15 and 2.17 (the closed graph theorem and
  separately continuous bilinear maps).
-/

public section

noncomputable section

open Filter Set TauCeti Topology
open scoped ContDiff Manifold Distributions SchwartzMap Topology

universe u

variable {n : ℕ} {m : ℝ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]

/-- The symbol of the chart compression by `φ` and `ψ` vanishes at positions outside the support of
`φ`. -/
theorem OpenPartialHomeomorph.coefficient_chartCompressionSymbol_eq_zero_of_notMem_tsupport
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (P : classicalPseudodifferentialOperators (n := n) (M := M) m) {x : CoordinateSpace n}
    (hx : x ∉ tsupport φ) (ξ : CoordinateSpace n) :
    (e.chartCompressionSymbol he φ ψ P).toSymbol.coefficient (x, ξ) = 0 := by
  obtain ⟨C, hC⟩ := (e.chartCompressionSymbol he φ ψ P).toSymbol.exists_norm_coefficient_le {x}
    isCompact_singleton
  exact eq_zero_of_forall_quantizeSchwartzValue_eq_zero (Symbol.continuous_coefficient_slice _ x)
    (hC x rfl) (fun u _ ↦ by simp [image_eq_zero_of_notMem_tsupport hx]) ξ

namespace TauCeti.classicalPseudodifferentialOperators

open OpenPartialHomeomorph

/-! ### The uniform structure -/

/-- The uniform structure of the additive group of the classical pseudodifferential operators of
order `m`. -/
instance instUniformSpace :
    UniformSpace (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  IsTopologicalAddGroup.rightUniformSpace _

instance instIsUniformAddGroup :
    IsUniformAddGroup (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  isUniformAddGroup_of_addCommGroup

open scoped ComplexOrder in
instance instPolynormableSpace :
    PolynormableSpace ℂ (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  have : LocallyConvexSpace ℂ (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
    locallyConvexSpace_RCLike_iff.2 inferInstance
  LocallyConvexSpace.toPolynormableSpace

/-! ### The Fréchet space of operators on a compact manifold -/

section Compact

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [NeZero n]

variable (n M) in
/-- **Finitely many compression symbols determine the operator.** On a compact manifold modelled on
`ℝⁿ`, `n ≠ 0`, there are finitely many charts `eᵢ` of the maximal atlas and cutoffs `φᵢ`, `ψᵢ`,
`φ'ᵢ`, `ψ'ᵢ` in their targets such that every classical pseudodifferential operator `P`, of any
order `m`, is the sum of the chart quantizations, localized by `φ'ᵢ` and `ψ'ᵢ`, of the symbols of
the compressions of `P` by `φᵢ` and `ψᵢ`. -/
theorem exists_forall_eq_sum_chartQuantizationCLM :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ ψ φ' ψ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
      ∀ {m : ℝ} (P : classicalPseudodifferentialOperators (n := n) (M := M) m),
        P = ∑ i, (e i).chartQuantizationCLM (he i) (φ' i) (ψ' i)
          ((e i).chartCompressionSymbol (he i) (φ i) (ψ i) P) := by
  obtain ⟨ι, _, e, he, φ, ψ, h⟩ :=
    exists_forall_eq_sum_mulLeft_comp_comp_mulLeft (E := CoordinateSpace n) (M := M)
  obtain ⟨φ', hφ'⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) φ
  obtain ⟨ψ', hψ'⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ
  refine ⟨ι, inferInstance, e, he, φ, ψ, φ', ψ', fun P ↦ Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  refine (h P.val).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [coe_chartQuantizationCLM_apply]
  exact ((e i).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he i)
    (quantizeSchwartzValue_chartCompressionSymbol (he i) (φ i) (ψ i) P) (hφ' i) (hψ' i)).symm

variable (n M m) in
/-- The operators of order `m` on a compact manifold are, as a topological vector space, a closed
subspace of a finite power of the classical symbols of order `m`. -/
private theorem exists_isClosedEmbedding :
    ∃ (ι : Type u) (S : classicalPseudodifferentialOperators (n := n) (M := M) m →ₗ[ℂ]
      (ι → ClassicalSymbol n ℂ ℂ m)), Finite ι ∧ IsClosedEmbedding S := by
  obtain ⟨ι, _, e, he, φ, ψ, φ', ψ', h⟩ := exists_forall_eq_sum_chartQuantizationCLM n M
  refine ⟨ι, LinearMap.pi fun i ↦ (e i).chartCompressionSymbol (he i) (φ i) (ψ i),
    inferInstance, ?_⟩
  -- The sum of the chart quantizations is a continuous left inverse.
  refine Function.LeftInverse.isClosedEmbedding
    (f := fun a ↦ ∑ i, (e i).chartQuantizationCLM (he i) (φ' i) (ψ' i) (a i)) (fun P ↦ (h P).symm)
    ?_ ?_
  · exact continuous_finsetSum _ fun i _ ↦
      ((e i).chartQuantizationCLM (he i) (φ' i) (ψ' i)).continuous.comp (continuous_apply i)
  · exact continuous_pi fun i ↦ continuous_chartCompressionSymbol (he i) (φ i) (ψ i)

instance instT2Space : T2Space (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  let ⟨_, _, _, hS⟩ := exists_isClosedEmbedding n m M
  hS.isEmbedding.t2Space

instance instFirstCountableTopology :
    FirstCountableTopology (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  let ⟨_, _, _, hS⟩ := exists_isClosedEmbedding n m M
  hS.isInducing.firstCountableTopology

/-- **The pseudodifferential operators on a compact manifold are complete.** On a compact manifold
modelled on `ℝⁿ`, `n ≠ 0`, the classical pseudodifferential operators of order `m` are complete for
the coefficient and remainder seminorms of their chart symbols, hence form a Fréchet space. -/
instance instCompleteSpace :
    CompleteSpace (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
  let ⟨_, _, _, hS⟩ := exists_isClosedEmbedding n m M
  (completeSpace_iff_isComplete_range (AddMonoidHom.isUniformInducing_of_isInducing
    hS.isInducing)).2 hS.isClosed_range.isComplete

/-! ### Sobolev operator norms -/

section Sobolev

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {c' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)} {s t : ℝ}

/-- **The Sobolev extension is continuous in the operator norm.** On a compact manifold modelled on
`ℝⁿ`, `n ≠ 0`, the extension `H^s(M) → H^t(M)`, `t ≤ s - m`, of a classical pseudodifferential
operator of order `m` depends continuously on the operator, in the operator norm. -/
theorem continuous_chartSobolevExtension
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1) (ht : t ≤ s - m) :
    Continuous fun P : classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      chartSobolevExtension hc ψ hc' φ P.val s t := by
  obtain ⟨ι₀, _, e, he, φ₀, ψ₀, φ₁, ψ₁, h⟩ := exists_forall_eq_sum_chartQuantizationCLM n M
  have hP (P : classicalPseudodifferentialOperators (n := n) (M := M) m) :
      chartSobolevExtension hc ψ hc' φ P.val s t =
        ∑ i, chartSobolevExtension hc ψ hc' φ ((e i).chartQuantization (he i) (φ₁ i) (ψ₁ i)
          ((e i).chartCompressionSymbol (he i) (φ₀ i) (ψ₀ i) P)) s t := by
    rw [← chartSobolevExtension_sum_of_mem _ (fun i _ ↦
      (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ _) hψ ht]
    conv_lhs => rw [h P, AddSubmonoidClass.coe_finsetSum]
    simp only [coe_chartQuantizationCLM_apply]
  simp only [hP]
  -- The symbols of the compressions vanish outside the supports of the cutoffs `φ₀ᵢ`.
  exact continuous_finsetSum _ fun i _ ↦
    continuous_chartSobolevExtension_chartQuantization (he i) (φ₁ i) (ψ₁ i)
      ⟨tsupport (φ₀ i), (φ₀ i).hasCompactSupport.isCompact⟩ hψ ht
      (ClassicalSymbol.continuous_toSymbol.comp
        (continuous_chartCompressionSymbol (he i) (φ₀ i) (ψ₀ i)))
      fun P _ hx ↦ coefficient_chartCompressionSymbol_eq_zero_of_notMem_tsupport (he i) _ _ P hx

/-- **Automatic continuity, tested in one Sobolev operator norm.** Let `L` be a linear map from a
Fréchet space `A`, or more generally a complete metrizable topological vector space, to the
classical pseudodifferential operators of order `m` on a compact manifold modelled on `ℝⁿ`, `n ≠ 0`.
If for one pair `t ≤ s - m` the extension `H^s(M) → H^t(M)` of `L a` depends continuously on `a` in
the operator norm, then `L` is continuous: the symbol of `L a` in every chart depends continuously
on `a` in every coefficient and remainder seminorm. -/
theorem continuous_of_continuous_chartSobolevExtension {A : Type*} [AddCommGroup A] [Module ℂ A]
    [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated]
    [T0Space A] [ContinuousSMul ℂ A]
    (L : A →ₗ[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1) (ht : t ≤ s - m)
    (hL : Continuous fun a ↦ chartSobolevExtension hc ψ hc' φ (L a).val s t) : Continuous L := by
  refine LinearMap.continuous_of_seq_closed_graph_of_hasZeroSequenceOfUnits (R := ℂ) (E := A)
    (F := classicalPseudodifferentialOperators (n := n) (M := M) m) L fun a a₀ P ha hP ↦ ?_
  -- The extensions of `P` and of `L a₀` are limits of the same sequence, and an operator is
  -- determined by its extension.
  have h := tendsto_nhds_unique
    (((continuous_chartSobolevExtension (hc' := hc') (φ := φ) hψ ht).tendsto P).comp hP)
    ((hL.tendsto a₀).comp ha)
  refine Subtype.ext <| LinearMap.ext fun u ↦ toChartSobolevSpace_injective hc' φ hφ t ?_
  rw [← chartSobolevExtension_toChartSobolevSpace_of_mem P.property hψ ht,
    ← chartSobolevExtension_toChartSobolevSpace_of_mem (L a₀).property hψ ht, h]

end Sobolev

/-! ### Composition -/

/-- **Composition is continuous.** On a compact manifold modelled on `ℝⁿ`, `n ≠ 0`, the composite
`P ∘ Q` of classical pseudodifferential operators of orders `m` and `m'`, an operator of order
`m + m'`, depends jointly continuously on `P` and `Q`: the coefficient and remainder seminorms of
the chart symbols of `P ∘ Q` are controlled by those of `P` and of `Q`. -/
theorem continuous_comp {m' : ℝ} :
    Continuous fun R : classicalPseudodifferentialOperators (n := n) (M := M) m ×
        classicalPseudodifferentialOperators (n := n) (M := M) m' ↦
      (⟨R.1.val ∘ₗ R.2.val,
        comp_mem_classicalPseudodifferentialOperators R.1.property R.2.property⟩ :
          classicalPseudodifferentialOperators (n := n) (M := M) (m + m')) := by
  let B : classicalPseudodifferentialOperators (n := n) (M := M) m →ₗ[ℂ]
      classicalPseudodifferentialOperators (n := n) (M := M) m' →ₗ[ℂ]
        classicalPseudodifferentialOperators (n := n) (M := M) (m + m') :=
    LinearMap.mk₂ ℂ (fun P Q ↦ ⟨P.val ∘ₗ Q.val,
        comp_mem_classicalPseudodifferentialOperators P.property Q.property⟩)
      (fun _ _ _ ↦ Subtype.ext (LinearMap.add_comp _ _ _))
      (fun _ _ _ ↦ Subtype.ext (LinearMap.smul_comp _ _ _))
      (fun _ _ _ ↦ Subtype.ext (LinearMap.comp_add _ _ _))
      (fun _ _ _ ↦ Subtype.ext (LinearMap.comp_smul _ _ _))
  obtain ⟨N, c, ψ, hψ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one
    (E := CoordinateSpace n) (M := M)
  replace hψ := fun x ↦ hψ x (mem_univ x)
  -- The extension of `P ∘ Q` to `H^0(M) → H^{-m'-m}(M)` is the composite of the extensions.
  have hB (P : classicalPseudodifferentialOperators (n := n) (M := M) m)
      (Q : classicalPseudodifferentialOperators (n := n) (M := M) m') :=
    chartSobolevExtension_comp_of_mem (s := 0) (t := 0 - m') (r := 0 - m' - m)
      (hc'' := fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) (χ := ψ) P.property Q.property
      hψ hψ le_rfl le_rfl
  have : BaireSpace (classicalPseudodifferentialOperators (n := n) (M := M) m) :=
    baireSpace_of_complete_isUniformAddGroup
  refine LinearMap.continuous_uncurry_of_barrelledSpace (𝕜 := ℂ)
    (E := classicalPseudodifferentialOperators (n := n) (M := M) m)
    (F := classicalPseudodifferentialOperators (n := n) (M := M) m')
    (G := classicalPseudodifferentialOperators (n := n) (M := M) (m + m'))
    B (fun Q ↦ ?_) fun P ↦ ?_
  · exact continuous_of_continuous_chartSobolevExtension (s := 0) (t := 0 - m' - m) (B.flip Q)
      hψ hψ (by linarith) (((continuous_chartSobolevExtension hψ le_rfl).clm_comp
        continuous_const).congr fun P ↦ hB P Q)
  · exact continuous_of_continuous_chartSobolevExtension (s := 0) (t := 0 - m' - m) (B P)
      hψ hψ (by linarith) ((continuous_const.clm_comp
        (continuous_chartSobolevExtension hψ le_rfl)).congr fun Q ↦ hB P Q)

end Compact

end TauCeti.classicalPseudodifferentialOperators
