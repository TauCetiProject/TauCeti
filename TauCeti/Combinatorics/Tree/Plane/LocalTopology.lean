/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Cutset
public import TauCeti.Combinatorics.Tree.Plane.LocallyFinite
import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import TauCeti.MeasureTheory.PiSystem
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Truncation and the local topology

This module characterizes convergence of locally finite plane trees by their finite truncations,
proves that every truncation is locally constant, that every truncation cylinder is clopen and that
the finite trees are dense, and exhibits the range of the truncation cylinders as a countable
topological basis. Consequently the truncation cylinders generate the σ-algebra, and finite measures
on locally finite plane trees are determined by the masses of the truncation cylinders. No topology
instance is installed on finite plane trees.

## Main statements

* `TauCeti.LocallyFiniteTree.tendsto_nhds_iff_truncate`: convergence along an arbitrary filter is
  eventual agreement of the truncations at every fixed height. Specializing the filter to `atTop`
  gives the sequence formulation.
* `TauCeti.LocallyFiniteTree.isLocallyConstant_truncate`: truncation is locally constant. Hence
  `IsLocallyConstant.continuous` makes it continuous into `PlaneTree Unit` with any topology,
  including the discrete one.
* `TauCeti.LocallyFiniteTree.isClopen_setOf_truncate_eq`: every truncation cylinder
  `{T | T.truncate h = t}` is clopen.
* `TauCeti.LocallyFiniteTree.isClopen_singleton_toLocallyFinite`: finite trees are isolated points.
* `TauCeti.LocallyFiniteTree.isLocallyConstant_generationSize`: the size of a fixed generation is
  locally constant, hence measurable (`TauCeti.LocallyFiniteTree.measurable_generationSize`), and
  the finite trees form a measurable set
  (`TauCeti.LocallyFiniteTree.measurableSet_setOf_isFinite`), as do the trees with at most one ray
  (`TauCeti.LocallyFiniteTree.measurableSet_setOf_subsingleton_isRay`).
* `List.isClopen_setOf_isVertex`: the trees with a given vertex form a clopen
  set.
* `TauCeti.LocallyFiniteTree.tendsto_toLocallyFinite_truncate`: a tree is the limit of its
  truncations. Hence the finite trees are dense (`TauCeti.PlaneTree.denseRange_toLocallyFinite`,
  `TauCeti.LocallyFiniteTree.dense_setOf_isFinite`); they are countably many
  (`TauCeti.LocallyFiniteTree.countable_setOf_isFinite`).
* `TauCeti.LocallyFiniteTree.isLocallyConstant_child_iff`: the subtree `T.child j` at
  `[j]`, which is continuous, is locally constant only for `j = 0`, when `[j]` is never a vertex.
* `TauCeti.LocallyFiniteTree.isPiSystem_range_setOf_truncate_eq`: the full range of the
  truncation cylinders forms a π-system.
* `TauCeti.LocallyFiniteTree.hasBasis_nhds_truncate`: the cylinders of trees whose truncations at
  a finite height agree with those of `S` form a neighborhood basis at `S`.
  `TauCeti.LocallyFiniteTree.isOpen_iff_truncate` is the resulting description of the open sets.
* `TauCeti.LocallyFiniteTree.countable_and_isTopologicalBasis_range_setOf_truncate_eq`: the range
  of the truncation cylinders `{T | T.truncate p.1 = p.2}` over `p : ℕ × PlaneTree Unit` is
  countable and forms a topological basis.
* `TauCeti.LocallyFiniteTree.measurableSpace_eq_generateFrom_range_setOf_truncate_eq`: the
  truncation cylinders generate the σ-algebra.
* `MeasureTheory.Measure.ext_of_truncate`: two finite measures that agree on every truncation
  cylinder are equal.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probab. Surveys 9 (2012), Lemma 6.2, p. 19.
* R. Abraham, J.-F. Delmas, *An introduction to Galton–Watson trees and their local limits*,
  arXiv:1506.05571, §2.1, (8)–(9) and the following convergence paragraph, p. 5, and the
  proof of Lemma 2.1 for the density of the finite trees.
* I. Kortchemski, *random-trees-lean*, github.com/igor-kortchemski/random-trees-lean, commit
  2c870a62a4ce3c51a451342f7d4431b7d3a559c1, `BGW.Spine.measurableSet_oneEnded` in
  `BGW/Spine/OneEnded.lean`, for the measurability of the set of trees with one ray.
-/

public section

namespace TauCeti.LocallyFiniteTree

open Filter Topology
open scoped Topology

private theorem eventually_truncate_eq_of_tendsto {ι : Type*} {l : Filter ι}
    {T : ι → LocallyFiniteTree} {S : LocallyFiniteTree} (hT : Tendsto T l (𝓝 S)) (h : ℕ) :
    ∀ᶠ i in l, (T i).truncate h = S.truncate h := by
  have hval (u : List ℕ) : ∀ᶠ i in l, (T i).val u = S.val u :=
    tendsto_nhds_iff_val.1 hT u
  filter_upwards [(S.truncate h).vertices.toFinset.eventually_all.2 fun u _ ↦ hval u] with i hi
  apply truncate_eq_of_val_eq_on_isVertex
  intro u hu hlen
  exact hi u (by simp [hu, Nat.le_of_lt hlen])

/-- Convergence for the local topology is eventual agreement of the truncations at every fixed
height. The arbitrary-filter form gives the sequence statement by specialization to `atTop`. -/
theorem tendsto_nhds_iff_truncate {ι : Type*} {l : Filter ι} {T : ι → LocallyFiniteTree}
    {S : LocallyFiniteTree} :
    Tendsto T l (𝓝 S) ↔ ∀ h : ℕ, ∀ᶠ i in l, (T i).truncate h = S.truncate h := by
  constructor
  · exact fun hT h ↦ eventually_truncate_eq_of_tendsto hT h
  · intro htr
    rw [tendsto_nhds_iff_val]
    intro u
    filter_upwards [htr (u.length + 1)] with i hi
    exact truncate_eq_truncate_iff.1 hi u (Nat.lt_succ_self _)

/-- Truncation at a fixed height is locally constant for the local topology. Each fiber
`{T : LocallyFiniteTree | T.truncate h = t}` is open, so `truncate h` is continuous for any topology
on `PlaneTree Unit`. -/
theorem isLocallyConstant_truncate (h : ℕ) : IsLocallyConstant (truncate h) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro S
  exact tendsto_nhds_iff_truncate.1 tendsto_id h

/-- For every `h : ℕ` and `t : PlaneTree Unit`, the cylinder
`{T : LocallyFiniteTree | T.truncate h = t}` is clopen for the local topology. -/
theorem isClopen_setOf_truncate_eq (h : ℕ) (t : PlaneTree Unit) :
    IsClopen {T : LocallyFiniteTree | T.truncate h = t} :=
  (isLocallyConstant_truncate h).isClopen_fiber t

/-- The singleton of a finite plane tree is clopen for the local topology: finite trees are isolated
points, since `t` is the only tree whose truncation at height `t.height + 1` is `t`. -/
theorem isClopen_singleton_toLocallyFinite (t : PlaneTree Unit) :
    IsClopen {t.toLocallyFinite} := by
  have h : {t.toLocallyFinite} = {T : LocallyFiniteTree | T.truncate (t.height + 1) = t} := by
    ext T
    simp
  rw [h]
  exact isClopen_setOf_truncate_eq _ _

/-- The size of a fixed generation is locally constant for the local topology: it is that of the
truncation at the same height. -/
theorem isLocallyConstant_generationSize (n : ℕ) :
    IsLocallyConstant fun T : LocallyFiniteTree ↦ T.generationSize n := by
  have h : (fun T : LocallyFiniteTree ↦ T.generationSize n) =
      (fun t : PlaneTree Unit ↦ t.generationSize n) ∘ truncate n :=
    funext fun T ↦ by simp [generationSize_truncate]
  rw [h]
  exact (isLocallyConstant_truncate n).comp _

/-- The size of a fixed generation is a measurable function of the tree. -/
@[fun_prop]
theorem measurable_generationSize (n : ℕ) :
    Measurable fun T : LocallyFiniteTree ↦ T.generationSize n :=
  (isLocallyConstant_generationSize n).continuous.measurable

/-- The finite trees form a measurable set. -/
theorem measurableSet_setOf_isFinite : MeasurableSet {T : LocallyFiniteTree | T.IsFinite} := by
  simp only [isFinite_iff_exists_generationSize_eq_zero, Set.ofPred_exists]
  exact .iUnion fun n ↦ measurable_generationSize n (measurableSet_singleton 0)

/-- The trees with at most one ray form a measurable set. -/
theorem measurableSet_setOf_subsingleton_isRay :
    MeasurableSet {T : LocallyFiniteTree | {r | T.IsRay r}.Subsingleton} := by
  simp only [subsingleton_setOf_isRay_iff_forall_isFinite, Set.ofPred_forall]
  exact .iInter fun x ↦ .iInter fun y ↦ .iInter fun _ ↦ .iInter fun _ ↦
    (x.measurable_foldl_child measurableSet_setOf_isFinite).union
      (y.measurable_foldl_child measurableSet_setOf_isFinite)

/-- For a fixed address `u`, the trees that have `u` as a vertex form a clopen set: whether `u` is a
vertex is read off the truncation at height `u.length`. -/
theorem _root_.List.isClopen_setOf_isVertex (u : List ℕ) :
    IsClopen {T : LocallyFiniteTree | T.IsVertex u} := by
  simpa using
    ((isLocallyConstant_truncate u.length).comp fun t ↦ u ∈ t.vertices).isClopen_fiber True

/-! ### Approximation by finite trees -/

/-- A locally finite plane tree is the limit of its truncations. -/
theorem tendsto_toLocallyFinite_truncate (T : LocallyFiniteTree) :
    Tendsto (fun h ↦ (T.truncate h).toLocallyFinite) atTop (𝓝 T) :=
  tendsto_nhds_iff_truncate.2 fun h ↦ (eventually_ge_atTop h).mono fun k hk ↦ by
    rw [truncate_toLocallyFinite_truncate, min_eq_left hk]

/-- The finite plane trees are dense in the space of locally finite plane trees. -/
theorem _root_.TauCeti.PlaneTree.denseRange_toLocallyFinite :
    DenseRange (PlaneTree.toLocallyFinite : PlaneTree Unit → LocallyFiniteTree) := fun T ↦
  mem_closure_of_tendsto T.tendsto_toLocallyFinite_truncate
    (Eventually.of_forall fun _ ↦ Set.mem_range_self _)

/-- The finite trees form a dense set. -/
theorem dense_setOf_isFinite : Dense {T : LocallyFiniteTree | T.IsFinite} :=
  PlaneTree.range_toLocallyFinite ▸ PlaneTree.denseRange_toLocallyFinite

/-- The finite trees form a countable set. -/
theorem countable_setOf_isFinite : {T : LocallyFiniteTree | T.IsFinite}.Countable :=
  PlaneTree.range_toLocallyFinite ▸ Set.countable_range _

/-- The subtree `T.child j` is a locally constant function of `T` only for `j = 0`: the address
`[0]` is never a vertex, so `T.child 0` is always the one-vertex tree. For `j ≠ 0` the subtree is
continuous for the local topology on its values, but not for the discrete one. -/
@[simp] theorem isLocallyConstant_child_iff {j : ℕ} :
    IsLocallyConstant (fun T : LocallyFiniteTree ↦ T.child j) ↔ j = 0 := by
  constructor
  · intro hc
    by_contra hj
    -- the complete `j`-ary tree is its own subtree at `[j]`
    set S : LocallyFiniteTree := prune fun _ ↦ j
    have hS : S.child j = S := child_prune_const ⟨Nat.one_le_iff_ne_zero.2 hj, le_rfl⟩
    -- so it would also be the subtree at `[j]` of one of its truncations
    obtain ⟨n, hn⟩ := (S.tendsto_toLocallyFinite_truncate.eventually
      ((IsLocallyConstant.iff_eventually_eq _).1 hc S)).exists
    rw [hS] at hn
    -- but `S` has vertices at every depth, all with children, and the truncation has bounded height
    obtain ⟨u, hu, hlen⟩ : ∃ u, S.IsVertex u ∧ u.length = n := by
      have : S.generationSize n ≠ 0 := by simp [S, hj]
      simpa [generationSize_eq_zero_iff] using this
    have hval : S.val u = j := by
      rw [val_prune_apply, ite_eq_left (isVertex_prune.1 hu)]
    exact hj (by simpa [hval, hlen] using (congrArg (·.val u) hn).symm)
  · rintro rfl
    refine IsLocallyConstant.of_constant _ fun T S ↦ Subtype.ext (funext fun u ↦ ?_)
    rw [val_child_apply, val_child_apply, val_eq_zero_of_not_isVertex (by simp),
      val_eq_zero_of_not_isVertex (by simp)]

/-! ### Truncation cylinders -/

/-- Nonempty intersections of truncation cylinders are truncation cylinders at the larger cutoff.
A tree in the intersection supplies the label at that cutoff. -/
theorem isPiSystem_range_setOf_truncate_eq :
    IsPiSystem (Set.range fun p : ℕ × PlaneTree Unit ↦
      {T : LocallyFiniteTree | T.truncate p.1 = p.2}) := by
  -- A truncation cylinder is a fibre of the truncation map.
  have hcyl (k : ℕ) (t : PlaneTree Unit) :
      {T : LocallyFiniteTree | T.truncate k = t} = truncate k ⁻¹' {t} := by
    ext; simp
  convert isPiSystem_setOf_preimage_singleton (f := truncate)
    fun _ _ hk _ _ he ↦ truncate_eq_truncate_of_le hk he using 1
  ext s
  simp only [hcyl, Set.mem_range, Prod.exists, Set.mem_ofPred_eq, eq_comm (a := s)]

/-- The centered truncation cylinders `{T | T.truncate h = S.truncate h}`, indexed by the finite
cutoff `h : ℕ`, form a basis of the neighborhood filter at `S`. -/
theorem hasBasis_nhds_truncate (S : LocallyFiniteTree) :
    (𝓝 S).HasBasis (fun _ : ℕ ↦ True)
      (fun h ↦ {T : LocallyFiniteTree | T.truncate h = S.truncate h}) := by
  rw [Filter.hasBasis_iff]
  intro U
  constructor
  · intro hU
    by_contra! hno
    have hcyl (h : ℕ) : ∃ T : LocallyFiniteTree, T.truncate h = S.truncate h ∧ T ∉ U := by
      have hns : ¬{T : LocallyFiniteTree | T.truncate h = S.truncate h} ⊆ U := hno h trivial
      simpa only [Set.not_subset, Set.mem_ofPred_eq] using hns
    choose T htr hTU using hcyl
    have hlim : Tendsto T atTop (𝓝 S) := tendsto_nhds_iff_truncate.2 fun h ↦ by
      filter_upwards [eventually_ge_atTop h] with k hk
      exact truncate_eq_truncate_of_le hk (htr k)
    have hev : ∀ᶠ k in atTop, T k ∈ U := hlim hU
    obtain ⟨k, hk⟩ := hev.exists
    exact hTU k hk
  · rintro ⟨h, -, hsub⟩
    exact mem_of_superset
      ((isClopen_setOf_truncate_eq h (S.truncate h)).isOpen.mem_nhds (by rfl)) hsub

/-- A set of trees is open exactly when, for each of its members `T`, there is a height `h` such
that it contains all the trees that have the truncation of `T` at height `h`. -/
theorem isOpen_iff_truncate {s : Set LocallyFiniteTree} :
    IsOpen s ↔ ∀ T ∈ s, ∃ h : ℕ, ∀ S : LocallyFiniteTree, S.truncate h = T.truncate h → S ∈ s := by
  simp [isOpen_iff_mem_nhds, (hasBasis_nhds_truncate _).mem_iff, Set.subset_def]

/-- The range of the cylinders `{T : LocallyFiniteTree | T.truncate p.1 = p.2}`, indexed by
`p : ℕ × PlaneTree Unit`, is countable and forms a topological basis for the local topology. -/
theorem countable_and_isTopologicalBasis_range_setOf_truncate_eq :
    (Set.range fun p : ℕ × PlaneTree Unit ↦
      {T : LocallyFiniteTree | T.truncate p.1 = p.2}).Countable ∧
    TopologicalSpace.IsTopologicalBasis (Set.range fun p : ℕ × PlaneTree Unit ↦
      {T : LocallyFiniteTree | T.truncate p.1 = p.2}) := by
  refine ⟨Set.countable_range _, ?_⟩
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨⟨h, t⟩, rfl⟩
    exact (isClopen_setOf_truncate_eq h t).isOpen
  · intro S U hSU hU
    obtain ⟨h, -, hsub⟩ := (hasBasis_nhds_truncate S).mem_iff.1 (hU.mem_nhds hSU)
    exact ⟨{T : LocallyFiniteTree | T.truncate h = S.truncate h},
      ⟨⟨h, S.truncate h⟩, rfl⟩, rfl, hsub⟩

/-- Every truncation cylinder `{T | T.truncate h = t}` is measurable. -/
@[measurability]
theorem measurableSet_setOf_truncate_eq (h : ℕ) (t : PlaneTree Unit) :
    MeasurableSet {T : LocallyFiniteTree | T.truncate h = t} :=
  (isClopen_setOf_truncate_eq h t).isOpen.measurableSet

/-- The truncation cylinders `{T | T.truncate p.1 = p.2}` generate the σ-algebra of locally finite
plane trees: they form a countable basis of the local topology, whose Borel σ-algebra is the
product σ-algebra. -/
theorem measurableSpace_eq_generateFrom_range_setOf_truncate_eq :
    (inferInstance : MeasurableSpace LocallyFiniteTree) =
      MeasurableSpace.generateFrom (Set.range fun p : ℕ × PlaneTree Unit ↦
        {T : LocallyFiniteTree | T.truncate p.1 = p.2}) := by
  rw [BorelSpace.measurable_eq (X := LocallyFiniteTree)]
  exact countable_and_isTopologicalBasis_range_setOf_truncate_eq.2.borel_eq_generateFrom

end TauCeti.LocallyFiniteTree

namespace MeasureTheory.Measure

open TauCeti TauCeti.LocallyFiniteTree

/-- Two finite measures on locally finite plane trees that give the same mass to every truncation
cylinder `{T | T.truncate h = t}` are equal. The cylinder at height `0` is the whole space, so the
total masses agree as well. -/
theorem ext_of_truncate {μ μ' : Measure LocallyFiniteTree} [IsFiniteMeasure μ]
    (hμ : ∀ (h : ℕ) (t : PlaneTree Unit),
      μ {T : LocallyFiniteTree | T.truncate h = t} =
        μ' {T : LocallyFiniteTree | T.truncate h = t}) :
    μ = μ' := by
  refine ext_of_generate_finite _ measurableSpace_eq_generateFrom_range_setOf_truncate_eq
    isPiSystem_range_setOf_truncate_eq ?_ ?_
  · rintro _ ⟨⟨h, t⟩, rfl⟩
    exact hμ h t
  · simpa using hμ 0 (.leaf ())

end MeasureTheory.Measure
