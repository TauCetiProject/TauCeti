/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Address
public import TauCeti.Combinatorics.ButcherTree.RootSplit
public import TauCeti.MeasureTheory.MeasurableSpace.List
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Uniform samples in a rooted tree

A vertex or a leaf sampled uniformly in an ordered representative has a zero-based
address. The address depends on the representative, but `TauCeti.OrderedTree.representative_iso`
transports both laws along a single rooted isometry. Thus distances between samples
do not depend on the order chosen for siblings.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.OrderedTree

open ButcherTree (Size)

/-- The law of the address of a uniform vertex or uniform leaf. -/
def sampleLaw (b : Size) (t : OrderedTree) : Measure (List ℕ) :=
  Measure.uniformOfFinset (if b = .vertices then t.vertices else t.leaves)

/-- Select the finite sampling set according to the size convention. -/
theorem sampleLaw_def (b : Size) (t : OrderedTree) :
    sampleLaw b t = Measure.uniformOfFinset
      (if b = .vertices then t.vertices else t.leaves) := (rfl)

/-- Vertex sampling gives equal weight to all vertices, including the root. -/
@[simp] theorem sampleLaw_vertices (t : OrderedTree) :
    sampleLaw .vertices t = uniformOn (t.vertices : Set (List ℕ)) := by
  simp [sampleLaw_def, Finset.uniformOn_coe_finset_eq_uniformOfFinset]

/-- Leaf sampling gives equal weight to all childless vertices. -/
@[simp] theorem sampleLaw_leaves (t : OrderedTree) :
    sampleLaw .leaves t = uniformOn (t.leaves : Set (List ℕ)) := by
  simp [sampleLaw_def, Finset.uniformOn_coe_finset_eq_uniformOfFinset]

instance (b : Size) (t : OrderedTree) : IsProbabilityMeasure (sampleLaw b t) := by
  cases b
  · rw [sampleLaw_vertices]
    exact isProbabilityMeasure_uniformOn t.vertices.finite_toSet ⟨[], t.nil_mem_vertices⟩
  · rw [sampleLaw_leaves]
    exact isProbabilityMeasure_uniformOn t.leaves.finite_toSet t.leaves_nonempty

/-- The mass of an address is the reciprocal of the size on the chosen set and zero
elsewhere. -/
theorem sampleLaw_apply_singleton (b : Size) (t : OrderedTree) (u : List ℕ) :
    sampleLaw b t {u} = if u ∈ (if b = .vertices then t.vertices else t.leaves) then
      (ButcherTree.size b (ButcherTree.mk t) : ℝ≥0∞)⁻¹ else 0 := by
  cases b <;> simp

/-- Leaf sampling is vertex sampling conditioned on the sample being a leaf. -/
theorem cond_sampleLaw_vertices_leaves (t : OrderedTree) :
    (sampleLaw .vertices t)[|↑t.leaves] = sampleLaw .leaves t := by
  rw [sampleLaw_vertices, sampleLaw_leaves, t.vertices.finite_toSet.cond_uniformOn,
    Set.inter_eq_right.mpr (Finset.coe_subset.mpr t.leaves_subset_vertices)]

/-- In either convention the sample is almost surely a vertex. -/
theorem ae_mem_vertices_sampleLaw (b : Size) (t : OrderedTree) :
    ∀ᵐ u ∂sampleLaw b t, u ∈ t.vertices := by
  cases b
  · rw [sampleLaw_vertices, uniformOn]
    exact ae_cond_mem t.vertices.measurableSet
  · rw [sampleLaw_leaves, uniformOn]
    filter_upwards [ae_cond_mem (μ := Measure.count) t.leaves.measurableSet] with u hu
    exact t.leaves_subset_vertices hu

/-- Any two representatives of the same shape admit a rooted isometry transporting
both sampling laws simultaneously. -/
theorem representative_iso {s t : OrderedTree} (h : ButcherTree.mk s = ButcherTree.mk t) :
    ∃ f : List ℕ → List ℕ, Set.BijOn f s.vertices t.vertices ∧ f [] = [] ∧
      (∀ u ∈ s.vertices, ∀ v ∈ s.vertices, (f u).addressDist (f v) = u.addressDist v) ∧
      ∀ b : Size, (sampleLaw b s).map f = sampleLaw b t := by
  obtain ⟨f, hv, hl, hr, hd⟩ := exists_bijOn_of_mk_eq h
  refine ⟨f, hv, hr, hd, fun b ↦ ?_⟩
  cases b
  · simpa only [sampleLaw_vertices] using hv.map_uniformOn
  · simpa only [sampleLaw_leaves] using hl.map_uniformOn

-- In a cherry the root stays one edge from either leaf, even under leaf sampling.
example :
    let t := node 2 (fun _ ↦ node 0 Fin.elim0)
    sampleLaw .vertices t {[]} = 3⁻¹ ∧ sampleLaw .leaves t {[]} = 0 ∧
      ∀ u ∈ t.leaves, List.addressDist [] u = 1 := by
  dsimp only
  refine ⟨?_, by simp, ?_⟩
  · norm_num [Fin.sum_univ_two]
  · rintro (_ | ⟨i, _ | ⟨j, u⟩⟩) hu <;> simp_all

end TauCeti.OrderedTree
