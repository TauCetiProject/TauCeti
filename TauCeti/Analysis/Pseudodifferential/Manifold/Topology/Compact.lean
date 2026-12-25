/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Composition
public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.Topology
import TauCeti.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Analysis.Pseudodifferential.Manifold.ContinuousQuantization
import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.Complete
import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Splitting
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
the closed graph theorem, a *linear* map `L` from a Fréchet space to the operators of order `m` is
continuous as soon as, for one order `t`, `a ↦ (L a) u` is continuous into `H^t(M)` for every smooth
`u`
(`TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_continuous_toChartSobolevSpace`)
and in particular when one of the extensions of `L a` depends continuously on `a` in the operator
norm
(`TauCeti.classicalPseudodifferentialOperators.continuous_of_continuous_chartSobolevExtension`).
This is a statement about linear maps from Fréchet spaces, not an estimate of the coefficient and
remainder seminorms by an operator norm. It shows that composition is separately continuous, and
composition is jointly continuous because Fréchet spaces are barrelled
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
* `TauCeti.classicalPseudodifferentialOperators.continuous_of_forall_continuous_toChartSobolevSpace`
  and `TauCeti.classicalPseudodifferentialOperators.continuous_of_continuous_chartSobolevExtension`:
  automatic continuity of linear maps from Fréchet spaces, tested on smooth functions in one Sobolev
  space, or in one Sobolev operator norm.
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

namespace TauCeti.classicalPseudodifferentialOperators

open OpenPartialHomeomorph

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

omit [CompactSpace M] in
/-- **The Sobolev extension is continuous in the operator norm.** On a compact manifold modelled on
`ℝⁿ`, `n ≠ 0`, the extension `H^s(M) → H^t(M)`, `t ≤ s - m`, of a classical pseudodifferential
operator of order `m` depends continuously on the operator, in the operator norm. -/
theorem continuous_chartSobolevExtension
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1) (ht : t ≤ s - m) :
    Continuous fun P : classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      chartSobolevExtension hc ψ hc' φ P.val s t := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one hc ψ hψ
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
      fun P _ hx ↦ coefficient_chartCompressionSymbol_eq_zero (he i) _ _ P
        (image_eq_zero_of_notMem_tsupport hx)

variable (hc' φ t) in
/-- For every smooth `u`, the image of `P u` in `H^t(M)` depends continuously on the operator `P` of
order `m`. -/
theorem continuous_toChartSobolevSpace_apply (u : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) :
    Continuous fun P : classicalPseudodifferentialOperators (n := n) (M := M) m ↦
      toChartSobolevSpace hc' φ t (P.val u) := by
  obtain ⟨N, c, ψ, hψ⟩ := isCompact_univ.exists_sum_cutoffPullback_eq_one
    (E := CoordinateSpace n) (M := M)
  replace hψ := fun x ↦ hψ x (mem_univ x)
  have ht : t ≤ t + m - m := by simp
  exact ((continuous_chartSobolevExtension
    (hc := fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) hψ ht).clm_apply
      continuous_const).congr fun P ↦
        chartSobolevExtension_toChartSobolevSpace_of_mem P.property hψ ht u

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [UniformSpace A] [IsUniformAddGroup A]
  [CompleteSpace A] [(𝓝 (0 : A)).IsCountablyGenerated] [T0Space A] [ContinuousSMul ℂ A]

omit [CompactSpace M] in
/-- **Automatic continuity, tested on smooth functions in one Sobolev space.** Let `L` be a linear
map from a Fréchet space `A`, or more generally a complete metrizable topological vector space, to
the classical pseudodifferential operators of order `m` on a compact manifold modelled on `ℝⁿ`,
`n ≠ 0`. If for one order `t` and every smooth `u` the image of `(L a) u` in `H^t(M)` depends
continuously on `a`, then `L` is continuous: the symbol of `L a` in every chart depends continuously
on `a` in every coefficient and remainder seminorm. -/
theorem continuous_of_forall_continuous_toChartSobolevSpace
    (L : A →ₗ[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1)
    (hL : ∀ u, Continuous fun a ↦ toChartSobolevSpace hc' φ t ((L a).val u)) : Continuous L := by
  have := compactSpace_of_forall_sum_cutoffPullback_eq_one hc' φ hφ
  exact L.continuous_of_injective_comp_eq_of_hasZeroSequenceOfUnits (continuous_pi hL)
    (continuous_pi (continuous_toChartSobolevSpace_apply hc' φ t))
    (fun _ _ h ↦ Subtype.ext <| LinearMap.ext fun u ↦
      toChartSobolevSpace_injective hc' φ hφ t (congrFun h u)) fun _ ↦ rfl

omit [CompactSpace M] in
/-- **Automatic continuity, tested in one Sobolev operator norm.** Let `L` be a linear map from a
Fréchet space `A`, or more generally a complete metrizable topological vector space, to the
classical pseudodifferential operators of order `m` on a compact manifold modelled on `ℝⁿ`, `n ≠ 0`.
If for one pair `t ≤ s - m` the extension `H^s(M) → H^t(M)` of `L a` depends continuously on `a` in
the operator norm, then `L` is continuous: the symbol of `L a` in every chart depends continuously
on `a` in every coefficient and remainder seminorm. -/
theorem continuous_of_continuous_chartSobolevExtension
    (L : A →ₗ[ℂ] classicalPseudodifferentialOperators (n := n) (M := M) m)
    (hψ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (ψ i) 1 x = 1)
    (hφ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ j) 1 x = 1) (ht : t ≤ s - m)
    (hL : Continuous fun a ↦ chartSobolevExtension hc ψ hc' φ (L a).val s t) : Continuous L :=
  continuous_of_forall_continuous_toChartSobolevSpace L hφ fun u ↦
    (hL.clm_apply continuous_const).congr fun a ↦
      chartSobolevExtension_toChartSobolevSpace_of_mem (L a).property hψ ht u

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
  -- Test the composite on smooth functions `u` in `H^0(M)`: `P (Q u)` is the value at
  -- `Q u ∈ H^m(M)` of the extension of `P` to `H^m(M) → H^0(M)`.
  have hc (i : Fin N) := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞)
    (c i)
  refine LinearMap.continuous_uncurry_of_injective (𝕜 := ℂ)
    (E := classicalPseudodifferentialOperators (n := n) (M := M) m)
    (F := classicalPseudodifferentialOperators (n := n) (M := M) m')
    (G := classicalPseudodifferentialOperators (n := n) (M := M) (m + m'))
    B (g := fun R u ↦ toChartSobolevSpace hc ψ 0 (R.val u))
    (continuous_pi (continuous_toChartSobolevSpace_apply hc ψ 0))
    (fun _ _ h ↦ Subtype.ext <| LinearMap.ext fun u ↦
      toChartSobolevSpace_injective hc ψ hψ 0 (congrFun h u))
    (fun Q ↦ continuous_pi fun u ↦ ?_) fun P ↦ continuous_pi fun u ↦ ?_
  · exact continuous_toChartSobolevSpace_apply hc ψ 0 (Q.val u)
  exact ((chartSobolevExtension hc ψ hc ψ P.val m 0).continuous.comp
    (continuous_toChartSobolevSpace_apply hc ψ m u)).congr
      fun Q : classicalPseudodifferentialOperators (n := n) (M := M) m' ↦
        chartSobolevExtension_toChartSobolevSpace_of_mem P.property hψ (sub_self m).ge (Q.val u)

end Compact

end TauCeti.classicalPseudodifferentialOperators
