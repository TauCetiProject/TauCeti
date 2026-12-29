/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Inherited
public import TauCeti.Probability.Percolation.Tree.Basic

/-!
# The recursion for the percolation probability of a tree

Let `T` be a locally finite plane tree whose root has the children `[1], …, [d]`, and let `T_j` be
the subtree at `[j]`. In Bernoulli(`p`) bond percolation the open cluster of the root is infinite
exactly when, for some `j`, the edge to `[j]` is open and the open cluster of `[j]` in `T_j` is
infinite. For different `j` these events read disjoint sets of edges, so they are independent, and
each has probability `p θ_{T_j}(p)`. This gives the recursion

`θ_T(p) = 1 - ∏_{1 ≤ j ≤ d} (1 - p θ_{T_j}(p))`

for the percolation probability. On a tree all of whose subtrees at the children of the root are
the tree itself, such as the `b`-ary tree, it is a fixed-point equation for `θ_T(p)`.

It follows that `θ_T(p) = 0` exactly when `θ_{T_j}(p) = 0` for every child `[j]` of the root. The
trees with `θ_T(p) = 0` thus form an inherited set (`Set.IsInherited`), and the zero–one law for
inherited sets `MeasureTheory.Measure.bgwLaw_eq_extinctionProb_or_eq_one` applies to it: for each
`p` and each offspring law, a Bienaymé–Galton–Watson tree `T` almost surely has `θ_T(p) = 0`, or
almost surely has `θ_T(p) > 0` if it is infinite. Lyons and Peres deduce the critical parameter of
these trees from this alternative.

## Main statements

* `TauCeti.LocallyFiniteTree.infinite_rootCluster_iff_exists_child`: the open cluster of the root
  is infinite exactly when it is infinite below some open child of the root.
* `TauCeti.LocallyFiniteTree.map_percolationLaw_child`: percolation on `T`, read below `[j]`,
  is percolation on the subtree at `[j]`.
* `TauCeti.LocallyFiniteTree.percolationProb_eq_one_sub_prod`: the recursion.
* `TauCeti.LocallyFiniteTree.percolationProb_eq_zero_iff_forall_child`: `θ_T(p)` vanishes exactly
  when `θ_{T_j}(p)` vanishes for every child `[j]` of the root.
* `TauCeti.LocallyFiniteTree.isInherited_setOf_percolationProb_eq_zero`: the set of trees with
  `θ_T(p) = 0` is inherited.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §5.1, Proposition 5.6 (p. 137), and §5.2, the proof of Proposition 5.9 (p. 141).
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree} {ω : Set (List ℕ)}

/-- The vertex `j :: x` lies in the open cluster of the root exactly when `[j]` is a child of the
root, the edge to `[j]` is open, and `x` lies in the open cluster of the subtree at `[j]`. -/
private theorem cons_mem_rootCluster {j : ℕ} {x : List ℕ} :
    j :: x ∈ T.rootCluster ω ↔ j ∈ Finset.Icc 1 T.rootDegree ∧ [j] ∈ ω ∧
      x ∈ (T.child j).rootCluster ((j :: ·) ⁻¹' ω) := by
  -- The non-root prefixes of `j :: x` are `[j]` and `j :: y` for the non-root prefixes `y` of `x`.
  have hpre : (∀ y, y <+: j :: x → y ≠ [] → y ∈ ω) ↔
      [j] ∈ ω ∧ ∀ y, y <+: x → y ≠ [] → j :: y ∈ ω := by
    refine ⟨fun h ↦ ⟨h _ (by simp) (by simp), fun y hy _ ↦ h _ (by simpa using hy) (by simp)⟩,
      fun ⟨hj, h⟩ y hy hne ↦ ?_⟩
    obtain rfl | ⟨z, rfl, hz⟩ := List.prefix_cons_iff.1 hy
    · exact (hne rfl).elim
    · rcases eq_or_ne z [] with rfl | hz0
      exacts [hj, h z hz hz0]
  simp only [mem_rootCluster, isVertex_cons, hpre, Finset.mem_Icc, Set.mem_preimage]
  tauto

/-- The open cluster of the root is infinite exactly when, for some child `[j]` of the root, the
edge to `[j]` is open and the open cluster of `[j]` in the subtree at `[j]` is infinite. The
configuration on that subtree is `ω` read below `[j]`. -/
theorem infinite_rootCluster_iff_exists_child :
    (T.rootCluster ω).Infinite ↔ ∃ j ∈ Finset.Icc 1 T.rootDegree,
      [j] ∈ ω ∧ ((T.child j).rootCluster ((j :: ·) ⁻¹' ω)).Infinite := by
  -- The cluster is the root together with the clusters below its open children.
  have hdecomp : T.rootCluster ω =
      {[]} ∪ ⋃ j ∈ {j | j ∈ Finset.Icc 1 T.rootDegree ∧ [j] ∈ ω},
        (j :: ·) '' (T.child j).rootCluster ((j :: ·) ⁻¹' ω) := by
    ext x
    cases x with
    | nil => simp
    | cons j x =>
      rw [cons_mem_rootCluster]
      simp [-mem_rootCluster, and_comm, and_left_comm, and_assoc]
  have hfin : {j | j ∈ Finset.Icc 1 T.rootDegree ∧ [j] ∈ ω}.Finite :=
    (Finset.finite_toSet _).subset fun _ hj ↦ hj.1
  rw [hdecomp]
  constructor
  · intro hinf
    by_contra! hc
    exact hinf <| (Set.finite_singleton _).union <| hfin.biUnion fun j hj ↦
      (hc j hj.1 hj.2).image _
  · rintro ⟨j, hj, hopen, hinf⟩
    refine (hinf.image (List.cons_injective (a := j)).injOn).mono fun x hx ↦ Or.inr ?_
    exact Set.mem_biUnion (⟨hj, hopen⟩ : j ∈ {j | j ∈ Finset.Icc 1 T.rootDegree ∧ [j] ∈ ω}) hx

/-- The configuration on the edges below `[j]` depends measurably on the whole configuration. This
is the measurability of the map in `map_percolationLaw_child`. -/
theorem measurable_setOf_cons_mem (j : ℕ) :
    Measurable fun ω : Set (List ℕ) ↦ {y | y ≠ [] ∧ j :: y ∈ ω} :=
  measurable_set_iff.2 fun y ↦ measurable_const.and (measurable_set_mem (j :: y))

variable (T) in
/-- For every `j`, the configuration of Bernoulli(`p`) percolation on `T`, read on the edges below
`[j]`, is Bernoulli(`p`) percolation on the subtree at `[j]`. If `[j]` is not a child of the root,
that subtree has a single vertex, and both sides are the law of the empty configuration. -/
theorem map_percolationLaw_child (p : I) (j : ℕ) :
    (T.percolationLaw p).map (fun ω ↦ {y | y ≠ [] ∧ j :: y ∈ ω}) =
      (T.child j).percolationLaw p := by
  let e : List ℕ ↪ List ℕ := ⟨(j :: ·), List.cons_injective⟩
  have he : Measurable fun ω : Set (List ℕ) ↦ e ⁻¹' ω :=
    measurable_set_iff.2 fun y ↦ measurable_set_mem (e y)
  have hV : e ⁻¹' {x | T.IsVertex x ∧ x ≠ []} ∩ {[]}ᶜ =
      {x | (T.child j).IsVertex x ∧ x ≠ []} := by
    ext x
    cases x with
    | nil => simp
    | cons k x =>
      -- A child `[j, k]` of `[j]` makes the degree of `[j]` positive, so `[j]` is a vertex.
      have hj (h1 : 1 ≤ k) (h2 : k ≤ T.val [j]) : 1 ≤ j ∧ j ≤ T.rootDegree :=
        isVertex_singleton.1 <| isVertex_of_val_ne_zero (by omega)
      simp [e]
      tauto
  have hcomp : (fun ω : Set (List ℕ) ↦ {y | y ≠ [] ∧ j :: y ∈ ω}) =
      (· ∩ {[]}ᶜ) ∘ fun ω ↦ e ⁻¹' ω := by
    funext ω
    ext y
    simp [e, and_comm]
  rw [percolationLaw_def, percolationLaw_def, hcomp,
    ← Measure.map_map (measurable_id'.inter measurable_const) he, map_preimage_setBernoulli,
    map_inter_setBernoulli, hV]

/-- The event that the open cluster of `[j]` in the subtree at `[j]` is infinite is measurable. -/
private theorem measurableSet_setOf_infinite_rootCluster_child (T : LocallyFiniteTree) (j : ℕ) :
    MeasurableSet {ω : Set (List ℕ) |
      ((T.child j).rootCluster ((j :: ·) ⁻¹' ω)).Infinite} :=
  (measurable_set_iff.2 fun y ↦ measurable_set_mem (j :: y) :
    Measurable fun ω : Set (List ℕ) ↦ (j :: ·) ⁻¹' ω)
      (T.child j).measurableSet_setOf_infinite_rootCluster

variable (T) in
/-- The edge to the child `[j]` is open and the open cluster of `[j]` in the subtree at `[j]` is
infinite with probability `p θ_{T_j}(p)`. -/
private theorem percolationLaw_real_setOf_infinite_child (p : I) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 T.rootDegree) :
    (T.percolationLaw p).real
        {ω | [j] ∈ ω ∧ ((T.child j).rootCluster ((j :: ·) ⁻¹' ω)).Infinite} =
      p * (T.child j).percolationProb p := by
  -- The edge to `[j]` and the edges below it are read on the disjoint sets `{[j]}` and `D`.
  set D : Set (List ℕ) := {x | ∃ y ≠ [], x = j :: y}
  set E : Set (Set (List ℕ)) :=
    {ω | ((T.child j).rootCluster ((j :: ·) ⁻¹' ω)).Infinite}
  have hE : MeasurableSet E := measurableSet_setOf_infinite_rootCluster_child T j
  have hopen : MeasurableSet {ω : Set (List ℕ) | [j] ∈ ω} := measurableSet_mem _
  have hreadE : E = (· ∩ D) ⁻¹' E := by
    ext ω
    have h : (T.child j).rootCluster ((j :: ·) ⁻¹' ω) =
        (T.child j).rootCluster ((j :: ·) ⁻¹' (ω ∩ D)) :=
      rootCluster_congr fun y _ hy ↦ by simp [D, hy]
    simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, h]
  have hreadj : {ω : Set (List ℕ) | [j] ∈ ω} = (· ∩ {[j]}) ⁻¹' {ω | [j] ∈ ω} := by
    ext ω
    simp
  have hdisj : Disjoint {[j]} D := by simp [D]
  have hprobj : (T.percolationLaw p).real {ω | [j] ∈ ω} = p := by
    have h : ((({[j]} : Finset (List ℕ))) : Set (List ℕ)) ⊆ {x | T.IsVertex x ∧ x ≠ []} := by
      simpa using hj
    simpa [percolationLaw_def] using setBernoulli_real_setOf_subset p h
  have hprobE : (T.percolationLaw p).real E = (T.child j).percolationProb p := by
    have hroot (ω : Set (List ℕ)) : (T.child j).rootCluster ((j :: ·) ⁻¹' ω) =
        (T.child j).rootCluster {y | y ≠ [] ∧ j :: y ∈ ω} :=
      rootCluster_congr fun y _ hy ↦ by simp [hy]
    simp only [E, hroot]
    rw [percolationProb_def, ← map_percolationLaw_child T p j, map_measureReal_apply
      (measurable_setOf_cons_mem j) (T.child j).measurableSet_setOf_infinite_rootCluster]
    rfl
  have hinter : {ω | [j] ∈ ω ∧ ((T.child j).rootCluster ((j :: ·) ⁻¹' ω)).Infinite} =
      {ω | [j] ∈ ω} ∩ E := Set.ofPred_and
  rw [← hprobj, ← hprobE, hinter, hreadj, hreadE, measureReal_def, percolationLaw_def,
    (indepFun_inter_setBernoulli hdisj p).measure_inter_preimage_eq_mul _ _ hopen hE,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

variable (T) in
/-- **The recursion for the percolation probability**:
`θ_T(p) = 1 - ∏_{1 ≤ j ≤ d} (1 - p θ_{T_j}(p))`, where `d` is the number of children of the root
and `T_j` is the subtree at the child `[j]`. -/
theorem percolationProb_eq_one_sub_prod (p : I) :
    T.percolationProb p =
      1 - ∏ j ∈ Finset.Icc 1 T.rootDegree, (1 - p * (T.child j).percolationProb p) := by
  set E : ℕ → Set (Set (List ℕ)) := fun j ↦
    {ω | [j] ∈ ω ∧ ((T.child j).rootCluster ((j :: ·) ⁻¹' ω)).Infinite}
  have hE (j : ℕ) : MeasurableSet (E j) := (measurableSet_mem _).inter <|
    measurableSet_setOf_infinite_rootCluster_child T j
  have hcompl : {ω | (T.rootCluster ω).Infinite}ᶜ =
      ⋂ j ∈ Finset.Icc 1 T.rootDegree, (E j)ᶜ := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iInter, E]
    rw [infinite_rootCluster_iff_exists_child]
    push Not
    rfl
  -- `E j` only reads the edges in the set of words that begin with `j`.
  have hread (j : ℕ) : (E j)ᶜ = (· ∩ Set.range (j :: ·)) ⁻¹' (E j)ᶜ := by
    ext ω
    simp [E, Set.preimage_inter]
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ ↦ Set.range (List.cons j)) := by
    intro i j hij
    simp [Function.onFun, Set.disjoint_left, hij.symm]
  have hprod : (T.percolationLaw p).real (⋂ j ∈ Finset.Icc 1 T.rootDegree, (E j)ᶜ) =
      ∏ j ∈ Finset.Icc 1 T.rootDegree, (T.percolationLaw p).real (E j)ᶜ := by
    have hind := (iIndepFun_inter_setBernoulli (u := {x | T.IsVertex x ∧ x ≠ []})
      hdisj p).measure_inter_preimage_eq_mul (Finset.Icc 1 T.rootDegree) (sets := fun j ↦ (E j)ᶜ)
        fun j _ ↦ (hE j).compl
    simp only [← hread] at hind
    simp only [measureReal_def, percolationLaw_def, hind, ENNReal.toReal_prod]
  rw [percolationProb_def, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq',
    ← probReal_compl_eq_one_sub T.measurableSet_setOf_infinite_rootCluster, hcompl, hprod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [probReal_compl_eq_one_sub (hE j), percolationLaw_real_setOf_infinite_child T p hj]

/-- The percolation probability of a tree is zero exactly when it is zero for the subtree at every
child of the root. -/
theorem percolationProb_eq_zero_iff_forall_child {p : I} :
    T.percolationProb p = 0 ↔
      ∀ j ∈ Finset.Icc 1 T.rootDegree, (T.child j).percolationProb p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp0 : (p : ℝ) ≠ 0 := by simpa using hp
  have hle (j : ℕ) : 1 - p * (T.child j).percolationProb p ≤ 1 := by
    linarith [mul_nonneg p.property.1 ((T.child j).percolationProb_nonneg p)]
  have hnn (j : ℕ) : 0 ≤ 1 - p * (T.child j).percolationProb p := by
    linarith [mul_le_of_le_one_left ((T.child j).percolationProb_nonneg p) p.property.2,
      (T.child j).percolationProb_le_one p]
  rw [percolationProb_eq_one_sub_prod, sub_eq_zero, eq_comm]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ Finset.prod_eq_one fun j hj ↦ by simp [h j hj]⟩
  -- A product of factors in `[0, 1]` is at most each of its factors.
  have h1 : 1 ≤ 1 - p * (T.child j).percolationProb p :=
    h.symm.trans_le <| by
      simpa only [Finset.prod_singleton] using Finset.prod_le_prod_of_subset_of_le_one₀
        (Finset.singleton_subset_iff.2 hj) (fun i _ ↦ hnn i) fun i _ _ ↦ hle i
  have h0 : p * (T.child j).percolationProb p = 0 := by linarith [hle j]
  exact (mul_eq_zero.1 h0).resolve_left hp0

/-- For every `p`, the trees whose percolation probability at `p` is zero form an inherited set. -/
theorem isInherited_setOf_percolationProb_eq_zero (p : I) :
    {T : LocallyFiniteTree | T.percolationProb p = 0}.IsInherited :=
  Set.isInherited_iff.2 ⟨fun _ hT ↦ percolationProb_eq_zero_of_isFinite hT p,
    fun _ hT ↦ percolationProb_eq_zero_iff_forall_child.1 hT⟩

end TauCeti.LocallyFiniteTree
