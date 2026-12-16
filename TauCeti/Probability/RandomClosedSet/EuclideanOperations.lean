/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Probability.RandomClosedSet.Operations
import TauCeti.Topology.Algebra.Module.SecondCountable

/-!
# Euclidean operations on random closed sets

In a finite-dimensional real normed space (a seminorm suffices), scaling, Minkowski addition and
convex hulls, followed by the closure, are measurable maps of closed sets for the Fell σ-algebra, so
they turn random closed sets into random closed sets. The first two are instances of the general
measurability of closures of continuous images (`TauCeti.measurable_fell_closure_image`,
`TauCeti.measurable_fell_closure_image2`), the parallel sets `F + εB` of the measurability of the
sum with a fixed set (`TauCeti.measurable_fell_closure_add_const`).

For the closed convex hull, the convex hull of `F` hits an open set `U` exactly when some convex
combination `∑ wᵢ yᵢ` of points of `F` lies in `U`, and then every combination with weights in a
basic neighbourhood of `w` and points in basic neighbourhoods of the `yᵢ` does. Only countably many
such neighbourhoods are needed, and hitting each of them is a measurable condition on `F`.

## Main results

* `TauCeti.measurable_fell_closure_convexHull`: the closed convex hull is a measurable operation on
  closed sets in a locally compact real topological vector space.
* `TauCeti.measurable_euclidean_operations`: in a finite-dimensional real seminormed space, the
  closures of `α F` for every real `α`, of `F + G` and of the convex hull of `F`, and the parallel
  sets `F + εB` for every real `ε`, are measurable maps of closed sets.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 2.4.3
  and the remark after it, p. 39.
-/

public section

open MeasureTheory Set Topology TopologicalSpace
open scoped Pointwise

namespace TauCeti

attribute [local instance] fellMeasurableSpace

section Convex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- A point of the convex hull of `s` in an open set `U` is a convex combination `∑ wᵢ yᵢ` of
points of `s`, and every combination with weights in a basic open neighbourhood `W` of `w` and
points in members `Vᵢ ∋ yᵢ` of a family `B` that refines every open neighbourhood lies in `U`. -/
private theorem exists_basic_of_mem_convexHull_inter {B : Set (Set E)}
    (hB : ∀ x, ∀ O, IsOpen O → x ∈ O → ∃ V ∈ B, x ∈ V ∧ V ⊆ O) {s U : Set E} (hU : IsOpen U)
    {x : E} (hx : x ∈ convexHull ℝ s) (hxU : x ∈ U) :
    ∃ n : ℕ, ∃ W ∈ countableBasis (Fin n → ℝ), ∃ V : Fin n → Set E, (∀ i, V i ∈ B) ∧
      (W ∩ {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}).Nonempty ∧
      (∀ w ∈ W, ∀ y : Fin n → E, (∀ i, y i ∈ V i) → ∑ i, w i • y i ∈ U) ∧
      ∀ i, (s ∩ V i).Nonempty := by
  classical
  obtain ⟨ι, _, w₀, z₀, hw₀, hw₁, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hx
  set e := Fintype.equivFin ι
  set w : Fin (Fintype.card ι) → ℝ := w₀ ∘ e.symm
  set z : Fin (Fintype.card ι) → E := z₀ ∘ e.symm
  have hsum : ∑ i, w i • z i = ∑ j, w₀ j • z₀ j := e.symm.sum_comp fun j ↦ w₀ j • z₀ j
  have hO : IsOpen {p : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card ι) → E) |
      ∑ i, p.1 i • p.2 i ∈ U} :=
    hU.preimage (continuous_finsetSum _ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))
  obtain ⟨W₀, Y, hW₀, hY, hwW₀, hzY, hWY⟩ :=
    isOpen_prod_iff.1 hO w z (by simpa only [mem_ofPred_eq, hsum] using hxU)
  obtain ⟨W, hW, hwW, hWW₀⟩ := (isBasis_countableBasis _).isOpen_iff.1 hW₀ w hwW₀
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 hY z hzY
  have hV (i : Fin (Fintype.card ι)) : ∃ V ∈ B, z i ∈ V ∧ (i ∈ I → V ⊆ u i) := by
    by_cases hi : i ∈ I
    · obtain ⟨V, hV, hzV, hVu⟩ := hB (z i) (u i) (hu i hi).1 (hu i hi).2
      exact ⟨V, hV, hzV, fun _ ↦ hVu⟩
    · obtain ⟨V, hV, hzV, -⟩ := hB (z i) univ isOpen_univ (mem_univ _)
      exact ⟨V, hV, hzV, fun h ↦ (hi h).elim⟩
  choose V hVB hzV hVu using hV
  refine ⟨Fintype.card ι, W, hW, V, hVB, ⟨w, hwW, fun i ↦ hw₀ _, ?_⟩, fun w' hw' y hy ↦
    hWY (mk_mem_prod (hWW₀ hw') (hIu fun i hi ↦ hVu i hi (hy i))), fun i ↦ ⟨z i, hz _, hzV i⟩⟩
  rw [← hw₁]
  exact e.symm.sum_comp w₀

/-- **The closed convex hull** is a measurable operation on the closed sets of a locally compact
real topological vector space. -/
theorem measurable_fell_closure_convexHull [LocallyCompactSpace E] :
    Measurable fun F : Closeds E ↦ Closeds.closure (convexHull ℝ (F : Set E)) := by
  have : SecondCountableTopology E := .of_locallyCompact_module ℝ E
  refine measurable_fell_of_inter_nonempty fun U hU ↦ ?_
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis E
  have := hBc.to_subtype
  have : {F : Closeds E | ((Closeds.closure (convexHull ℝ (F : Set E)) : Set E) ∩ U).Nonempty} =
      ⋃ n : ℕ, ⋃ W ∈ countableBasis (Fin n → ℝ), ⋃ V : Fin n → B,
        ⋃ (_ : (W ∩ {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}).Nonempty ∧
          ∀ w ∈ W, ∀ y : Fin n → E, (∀ i, y i ∈ (V i : Set E)) → ∑ i, w i • y i ∈ U),
            ⋂ i, {F : Closeds E | ((F : Set E) ∩ V i).Nonempty} := by
    ext F
    simp only [mem_ofPred_eq, Closeds.coe_closure, closure_inter_open_nonempty_iff hU,
      mem_iUnion, mem_iInter, exists_prop]
    constructor
    · rintro ⟨x, hx, hxU⟩
      obtain ⟨n, W, hW, V, hVB, hsimp, hgood, hhit⟩ := exists_basic_of_mem_convexHull_inter
        (fun x O hO hxO ↦ hB.isOpen_iff.1 hO x hxO) hU hx hxU
      exact ⟨n, W, hW, fun i ↦ ⟨V i, hVB i⟩, ⟨hsimp, hgood⟩, hhit⟩
    · rintro ⟨n, W, -, V, ⟨⟨w, hwW, hw₀, hw₁⟩, hgood⟩, hhit⟩
      choose y hyF hyV using hhit
      exact ⟨_, mem_convexHull_of_exists_fintype w y hw₀ hw₁ hyF rfl, hgood w hwW y hyV⟩
  rw [this]
  exact .iUnion fun n ↦ .biUnion (countable_countableBasis _) fun W _ ↦ .iUnion fun V ↦
    .iUnion fun _ ↦ .iInter fun i ↦
      measurableSet_fell_setOf_inter_nonempty (hB.isOpen (V i).property)

end Convex

/-- **Euclidean operations on random closed sets.** In a finite-dimensional real seminormed space,
the closures of `α F` for every real `α`, of `F + G` and of the convex hull of `F`, and the
parallel sets `F + εB` for every real `ε` (the empty set for `ε < 0`), are measurable maps of
closed sets for the Fell σ-algebra. -/
theorem measurable_euclidean_operations {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    (∀ α : ℝ, Measurable fun F : Closeds E ↦ Closeds.closure (α • (F : Set E))) ∧
      Measurable (fun p : Closeds E × Closeds E ↦
        Closeds.closure ((p.1 : Set E) + (p.2 : Set E))) ∧
      Measurable (fun F : Closeds E ↦ Closeds.closure (convexHull ℝ (F : Set E))) ∧
      ∀ ε : ℝ, Measurable fun F : Closeds E ↦
        Closeds.closure ((F : Set E) + Metric.closedBall (0 : E) ε) := by
  have : LocallyCompactSpace E := .of_finiteDimensional_of_complete ℝ E
  have : SecondCountableTopology E := .of_locallyCompact_module ℝ E
  refine ⟨fun α ↦ ?_, measurable_fell_closure_add, measurable_fell_closure_convexHull,
    fun ε ↦ measurable_fell_closure_add_const _⟩
  simpa only [image_smul] using measurable_fell_closure_image (continuous_const_smul α)

end TauCeti
