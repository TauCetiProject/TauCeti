/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.AEZeroOff
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Analysis.Sobolev.Wkp.Nonseparable
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Geometry.Manifold.VectorBundle.Section.CompletelyMetrizable
import TauCeti.Geometry.Manifold.VectorBundle.Section.Smoothing
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection.Continuity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# The closure of the smooth sections in `W^{k,∞}(V)`

Let `V → M` be a real vector bundle with finite-dimensional model fibre over a manifold without
boundary modelled on a finite-dimensional real inner product space, and let `A` be a finite bundle
atlas, so that `M` is compact. For `1 ≤ p < ∞` the smooth sections of `V` are dense in `W^{k,p}(V)`
(`TauCeti.SobolevSection.denseRange_ofContMDiffSection_comp_ofLE`). This file describes what happens
at the exponent `∞`, where the norm of `W^{k,∞}(V)` restricts to a `Cᵏ` norm on the `Cᵏ` sections.

* The `Cᵏ` sections form a closed subspace of `W^{k,∞}(V)`, on which the topology of `W^{k,∞}(V)`
  is that of uniform convergence of the derivatives through order `k`
  (`TauCeti.SobolevSection.isClosedEmbedding_ofContMDiffSection_top`).
* For a smooth bundle over a Hausdorff manifold this subspace is the closure of the smooth sections
  (`TauCeti.SobolevSection.closure_range_ofContMDiffSection_comp_ofLE_top`).
* If `M` is nonempty of positive dimension and the fibres of `V` are not zero, then it is a proper
  subspace, so neither the `Cᵏ` sections nor the smooth ones are dense in `W^{k,∞}(V)`
  (`TauCeti.SobolevSection.not_denseRange_ofContMDiffSection_top`,
  `TauCeti.SobolevSection.not_denseRange_ofContMDiffSection_comp_ofLE_top`). For the `Cᵏ` sections
  this only needs extension by zero from a single chart
  (`TauCeti.SobolevSection.not_denseRange_ofContMDiffSection_top_of_hasExtensionByZero`), so it
  also covers `Cⁿ` bundles over surfaces at orders `k ≤ n`.

So the completion of the smooth sections in the `W^{k,∞}` norm is the Banach space of `Cᵏ` sections,
which is smaller than the space `W^{k,∞}(V)` defined by weak derivatives.

The `Cᵏ` sections are the elements of `W^{k,∞}(V)` whose components have `Cᵏ` representatives on the
chart images (`TauCeti.SobolevSection.mem_range_ofContMDiffSection_iff`), and functions with such
representatives form a closed subset of each scalar space `W^{k,∞}`
(`TauCeti.Wkp.isClosed_contDiffOn_representatives_top`). The comparison of the topologies is then
the open mapping theorem, and the closure of the smooth sections is found from their density in the
`Cᵏ` sections (`ContMDiffSection.dense_setOf_contMDiff`). A section in `W^{k,∞}(V)` that is not `Cᵏ`
is obtained by extending by zero, from one chart, a function in `W^{k,∞}` whose derivative of order
`k` jumps across a hyperplane.

## Main results

* `TauCeti.SobolevSection.isClosed_range_ofContMDiffSection_top`: the `Cᵏ` sections are closed in
  `W^{k,∞}(V)`.
* `TauCeti.SobolevSection.isClosedEmbedding_ofContMDiffSection_top`: the `Cᵏ` sections, with their
  `Cᵏ` topology, are closed embedded in `W^{k,∞}(V)`.
* `TauCeti.SobolevSection.closure_range_ofContMDiffSection_comp_ofLE_top`: the closure of the smooth
  sections in `W^{k,∞}(V)` consists of the `Cᵏ` sections.
* `TauCeti.SobolevSection.range_ofContMDiffSection_top_ne_univ_of_hasExtensionByZero`,
  `TauCeti.SobolevSection.range_ofContMDiffSection_top_ne_univ`: some element of `W^{k,∞}(V)` is not
  the class of a `Cᵏ` section.
* `TauCeti.SobolevSection.not_denseRange_ofContMDiffSection_top_of_hasExtensionByZero`,
  `TauCeti.SobolevSection.not_denseRange_ofContMDiffSection_top`,
  `TauCeti.SobolevSection.not_denseRange_ofContMDiffSection_comp_ofLE_top`: the `Cᵏ` sections and
  the smooth sections are not dense in `W^{k,∞}(V)`.

## References

* R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., §3, for the distinction between
  finite and infinite exponents in smooth approximation.
* R. S. Palais, *Foundations of Global Non-linear Analysis*, Benjamin (1968), §9.
-/

public section

noncomputable section

open Bundle ContMDiffSection Filter MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped Manifold ContDiff ENNReal

namespace TauCeti.SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (k : ℕ)

section FiniteOrder

variable [IsManifold 𝓘(ℝ, E) 1 M] [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)]

/-- **The `Cᵏ` sections are closed in `W^{k,∞}(V)`.** A limit in `W^{k,∞}(V)` of `Cᵏ` sections is a
`Cᵏ` section. -/
theorem isClosed_range_ofContMDiffSection_top :
    IsClosed (range (ofContMDiffSection A μ ∞ k)) := by
  refine isClosed_of_closure_subset fun w hw ↦ mem_range_ofContMDiffSection_iff.2 fun i j ↦ ?_
  -- Each component of a limit is the limit of the corresponding components.
  have hc : Continuous fun v : SobolevSection A μ ∞ k ↦
      (v : A.sectionChartData.SobolevData μ ∞ k) i j :=
    ((continuous_apply j).comp (A.sectionChartData.componentsL μ ∞ k i).continuous).congr
      fun v ↦ congrFun (A.sectionChartData.componentsL_apply μ ∞ k i v) j
  exact closure_minimal (fun v hv ↦ mem_range_ofContMDiffSection_iff.1 hv i j)
    ((Wkp.isClosed_contDiffOn_representatives_top k).preimage hc) hw

/-- **`W^{k,∞}` convergence of `Cᵏ` sections is `Cᵏ` convergence.** The `Cᵏ` sections of `V`, with
the topology of uniform convergence of the derivatives through order `k` defined by any covering
family of `Cᵏ` frames, are closed embedded in `W^{k,∞}(V)`. -/
theorem isClosedEmbedding_ofContMDiffSection_top {κ : Type*} (e : κ → Trivialization F (π F V))
    [∀ j, MemTrivializationAtlas (e j)] (U : κ → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (e j).baseSet)
    (hcover : ∀ x, ∃ j, x ∈ U j) :
    letI := frameTopology (I := 𝓘(ℝ, E)) (n := k) e U hU
    IsClosedEmbedding (ofContMDiffSection A μ ∞ k) := by
  have := A.compactSpace
  -- The `Cᵏ` sections form an F-space, so the open mapping theorem applies.
  let _ := frameUniformSpace (I := 𝓘(ℝ, E)) (n := k) e U hU
  have := isUniformAddGroup_frameUniformSpace (I := 𝓘(ℝ, E)) (n := k) e U hU
  have := completeSpace_frameTopology (I := 𝓘(ℝ, E)) (n := k) e U hU hcover
  have := metrizableSpace_frameTopology (I := 𝓘(ℝ, E)) (n := k) e U hU hcover
  have := continuousSMul_frameTopology (I := 𝓘(ℝ, E)) (n := k) e U hU
  let T : Cₛ^k⟮𝓘(ℝ, E); F, V⟯ →L[ℝ] SobolevSection A μ ∞ k :=
    ⟨ofContMDiffSection A μ ∞ k, continuous_ofContMDiffSection A μ ∞ k e U hU hcover⟩
  let L := T.equivRangeOfHasZeroSequenceOfUnits (ofContMDiffSection_injective A μ ∞ k)
    (isClosed_range_ofContMDiffSection_top A μ k)
  have hL : Subtype.val ∘ L = ofContMDiffSection A μ ∞ k :=
    congrArg (Subtype.val ∘ ·) (T.coeFn_equivRangeOfHasZeroSequenceOfUnits _ _)
  exact ⟨hL ▸ IsEmbedding.subtypeVal.comp L.toHomeomorph.isEmbedding,
    isClosed_range_ofContMDiffSection_top A μ k⟩

/-- **Not every element of `W^{k,∞}(V)` is a `Cᵏ` section**, if `W^{k,∞}(V)` admits extension by
zero from a single chart, `M` is nonempty of positive dimension and the fibres of `V` are not
zero. -/
theorem range_ofContMDiffSection_top_ne_univ_of_hasExtensionByZero [Nonempty M] [Nontrivial E]
    [Nontrivial F] (h : HasExtensionByZero A μ ∞ k) :
    range (ofContMDiffSection A μ ∞ k) ≠ univ := by
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨i, hi⟩ := A.exists_mem_dom x
  obtain ⟨r, hr, hri⟩ := Metric.isOpen_iff.1 (A.image i).isOpen _ (A.mem_image.2 ⟨x, hi, rfl⟩)
  -- A function `v` on the chart image with no `Cᵏ` representative, vanishing off a small ball.
  have hsub := closedBall_subset_ball (x := A.chart i x) (half_lt_self hr)
  obtain ⟨v, hv0, hv⟩ := Wkp.exists_forall_contDiffOn_not_value_ae_eq_top (mu := μ) (half_pos hr)
    (ball_subset_closedBall.trans (hsub.trans hri)) k
  -- Multiplied by a nonzero vector `b` of the model fibre, it extends by zero.
  obtain ⟨b, hb⟩ := exists_ne (0 : F)
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hb
  obtain ⟨_, _, hC⟩ := exists_forall_norm_le_and_chartValueL_ae_eq_value h isClosed_closedBall
    (hsub.trans hri) b
  obtain ⟨w, -, hw⟩ := hC v (hv0.mono fun y hy hyb ↦ hy fun hyc ↦ hyb (ball_subset_closedBall hyc))
  refine (ne_univ_iff_exists_notMem _).2 ⟨w, ?_⟩
  rintro ⟨s, rfl⟩
  refine hv _ (ℓ.contDiff.comp_contDiffOn (A.contDiffOn_coord_image s.contMDiff i)) ?_
  filter_upwards [hw, chartValueL_ofContMDiffSection_ae A μ ∞ k s i] with y h₁ h₂
  rw [Function.comp_apply, ← h₂, h₁, map_smul, hℓ, smul_eq_mul, mul_one]

/-- **The `Cᵏ` sections are not dense in `W^{k,∞}(V)`**, if `W^{k,∞}(V)` admits extension by zero
from a single chart, `M` is nonempty of positive dimension and the fibres of `V` are not zero. -/
theorem not_denseRange_ofContMDiffSection_top_of_hasExtensionByZero [Nonempty M] [Nontrivial E]
    [Nontrivial F] (h : HasExtensionByZero A μ ∞ k) : ¬ DenseRange (ofContMDiffSection A μ ∞ k) :=
  fun hd ↦ range_ofContMDiffSection_top_ne_univ_of_hasExtensionByZero A μ k h <|
    (isClosed_range_ofContMDiffSection_top A μ k).closure_eq.symm.trans hd.closure_range

end FiniteOrder

variable [IsManifold 𝓘(ℝ, E) ∞ M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] [T2Space M]

/-- **The closure of the smooth sections in `W^{k,∞}(V)` consists of the `Cᵏ` sections.** For finite
exponents it is all of `W^{k,p}(V)`
(`TauCeti.SobolevSection.denseRange_ofContMDiffSection_comp_ofLE`). -/
theorem closure_range_ofContMDiffSection_comp_ofLE_top :
    closure (range ((ofContMDiffSection A μ ∞ k).comp
      (ContMDiffSection.ofLE (I := 𝓘(ℝ, E)) (F := F) (V := V) ENat.LEInfty.out))) =
      range (ofContMDiffSection A μ ∞ k) := by
  have := A.compactSpace
  refine (closure_minimal ?_ (isClosed_range_ofContMDiffSection_top A μ k)).antisymm ?_
  · rintro _ ⟨s, rfl⟩
    exact ⟨_, rfl⟩
  rintro _ ⟨s, rfl⟩
  -- `s` is a limit of smooth sections in the `Cᵏ` topology, hence in `W^{k,∞}(V)`.
  let U (x : M) : Opens M := ⟨_, (trivializationAt F V x).open_baseSet⟩
  have hcover (x : M) : ∃ y, x ∈ U y := ⟨x, mem_baseSet_trivializationAt F V x⟩
  let _ := frameTopology (I := 𝓘(ℝ, E)) (n := k) (trivializationAt F V) U fun _ ↦ subset_rfl
  refine map_mem_closure
    (continuous_ofContMDiffSection A μ ∞ k (trivializationAt F V) U (fun _ ↦ subset_rfl) hcover)
    (dense_setOf_contMDiff (I := 𝓘(ℝ, E)) (N := k) (trivializationAt F V) U
      (fun _ ↦ subset_rfl) s) fun t ht ↦ ⟨⟨t, ht⟩, ?_⟩
  rw [LinearMap.comp_apply]
  exact congrArg _ (ContMDiffSection.ext fun x ↦ congrFun (ContMDiffSection.coe_ofLE _ ⟨t, ht⟩) x)

variable [Nonempty M] [Nontrivial E] [Nontrivial F]

/-- **Not every element of `W^{k,∞}(V)` is a `Cᵏ` section**, if `M` is nonempty of positive
dimension and the fibres of `V` are not zero. -/
theorem range_ofContMDiffSection_top_ne_univ : range (ofContMDiffSection A μ ∞ k) ≠ univ :=
  range_ofContMDiffSection_top_ne_univ_of_hasExtensionByZero A μ k
    (hasExtensionByZero (A := A) (μ := μ))

/-- **The `Cᵏ` sections are not dense in `W^{k,∞}(V)`**, if `M` is nonempty of positive dimension
and the fibres of `V` are not zero. For finite exponents they are dense
(`TauCeti.SobolevSection.denseRange_ofContMDiffSection`). -/
theorem not_denseRange_ofContMDiffSection_top : ¬ DenseRange (ofContMDiffSection A μ ∞ k) :=
  not_denseRange_ofContMDiffSection_top_of_hasExtensionByZero A μ k
    (hasExtensionByZero (A := A) (μ := μ))

/-- **The smooth sections are not dense in `W^{k,∞}(V)`**, if `M` is nonempty of positive dimension
and the fibres of `V` are not zero. For finite exponents they are dense
(`TauCeti.SobolevSection.denseRange_ofContMDiffSection_comp_ofLE`). -/
theorem not_denseRange_ofContMDiffSection_comp_ofLE_top :
    ¬ DenseRange ((ofContMDiffSection A μ ∞ k).comp
      (ContMDiffSection.ofLE (I := 𝓘(ℝ, E)) (F := F) (V := V) ENat.LEInfty.out)) :=
  fun h ↦ range_ofContMDiffSection_top_ne_univ A μ k <|
    (closure_range_ofContMDiffSection_comp_ofLE_top A μ k).symm.trans h.closure_range

end TauCeti.SobolevSection
