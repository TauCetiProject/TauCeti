/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.KeptSubtree
public import TauCeti.Probability.Distributions.SetBernoulli
public import TauCeti.Probability.GaltonWatson.Thinning
public import TauCeti.Probability.GaltonWatson.Tree
import TauCeti.MeasureTheory.Constructions.Pi.Filter
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.Probability.GaltonWatson.BranchingProperty

/-!
# The percolation cluster of a Bienaymé–Galton–Watson tree

Let `T` be the Bienaymé–Galton–Watson (BGW) tree with offspring law `ν`, and open each edge of `T`
with probability `p`, independently. The edge from a non-root vertex to its parent is identified
with the vertex, and one random set `ω` of open words, independent of `T`, serves all trees at once:
its law is Mathlib's Bernoulli random set `setBer({x | x ≠ []}, p)`. The open cluster of the root,
with the children of each vertex renumbered in order, is the kept subtree
`TauCeti.LocallyFiniteTree.keptTree T ω`.

This file proves that this cluster is again a BGW tree, whose offspring law is the binomial
thinning `TauCeti.Probability.thinLaw p ν`, the law of `Bin(L, p)` with `L` of law `ν`. Hence the
probability that the cluster is infinite, averaged over the tree, is the survival probability of
the BGW process with offspring law `thinLaw p ν`.

The proof verifies the branching property, which characterizes the BGW law. The words `i :: y`
that start with the letter `i` carry the whole configuration seen by the subtree of `T` at the
child `[i]`, together with, at `y = []`, the state of the edge to `[i]`. So, given that the root of
`T` has `k` children, the pairs of a subtree and its configuration are `k` independent copies of
the pair `(T, ω)`, when `ω` is a Bernoulli random set of all words. The root of the cluster keeps
those children for which `[]` belongs to the configuration, and this is independent of the cluster
inside the subtree.

## Main statements

* `MeasureTheory.Measure.map_keptTree_prod_setBernoulli`: the open cluster of the root of a BGW
  tree with offspring law `ν` is a BGW tree with offspring law `thinLaw p ν`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  p. 141, which states that the cluster is a BGW tree and computes the mean of its offspring law.
-/

public section

open ProbabilityTheory TauCeti TauCeti.LocallyFiniteTree TauCeti.Probability unitInterval
open scoped ENNReal

namespace MeasureTheory.Measure

variable (ν : Measure ℕ) (p : I)

/-- The word `[]` is not read by the kept tree, so it may be removed from the eligible words. -/
private theorem map_keptTree_prod_setBernoulli_inter (u : Set (List ℕ)) :
    ((bgwLaw ν).prod setBer(u ∩ {x | x ≠ []}, p)).map (fun x ↦ x.1.keptTree x.2) =
      ((bgwLaw ν).prod setBer(u, p)).map fun x ↦ x.1.keptTree x.2 := by
  have hinter : Measurable fun ω : Set (List ℕ) ↦ ω ∩ {x | x ≠ []} :=
    measurable_id'.inter measurable_const
  conv_lhs => rw [← map_inter_setBernoulli, ← Measure.map_id (μ := bgwLaw ν),
    map_prod_map _ _ measurable_id hinter,
    map_map measurable_keptTree (measurable_id.prodMap hinter)]
  exact congrArg (map · _) <| funext fun x ↦ keptTree_congr fun y _ hy ↦ by simp [hy]

/-- Under the Bernoulli random set of all words, the state of `[]` is independent of the tree and of
the cluster of its root. -/
private theorem prod_setBernoulli_setOf_nil_mem_inter {S : Set LocallyFiniteTree}
    (hS : MeasurableSet S) :
    ((bgwLaw ν).prod setBer(Set.univ, p))
        ({x | [] ∈ x.2} ∩ (fun x ↦ x.1.keptTree x.2) ⁻¹' S) =
      (toNNReal p : ℝ≥0∞) *
        ((bgwLaw ν).prod setBer(Set.univ, p)).map (fun x ↦ x.1.keptTree x.2) S := by
  have hnil : MeasurableSet {ω : Set (List ℕ) | [] ∈ ω} := measurableSet_mem []
  have hE : MeasurableSet {x : LocallyFiniteTree × Set (List ℕ) | [] ∈ x.2} := measurable_snd hnil
  have hp : setBer((Set.univ : Set (List ℕ)), p) {ω | [] ∈ ω} = (toNNReal p : ℝ≥0∞) := by
    simpa using setBernoulli_setOf_subset (F := {([] : List ℕ)}) p (Set.subset_univ _)
  rw [map_apply measurable_keptTree hS, prod_apply (measurable_keptTree hS),
    prod_apply (hE.inter (measurable_keptTree hS)),
    ← lintegral_const_mul _ (measurable_measure_prodMk_left (measurable_keptTree hS))]
  refine lintegral_congr fun T ↦ ?_
  have hT : Measurable fun ω : Set (List ℕ) ↦ T.keptTree ω :=
    measurable_keptTree.comp measurable_prodMk_left
  have h := (indepFun_inter_setBernoulli (u := Set.univ)
    (disjoint_compl_right (a := ({[]} : Set (List ℕ)))) p).measure_inter_preimage_eq_mul
    _ _ hnil (hT hS)
  have hcongr (ω : Set (List ℕ)) : T.keptTree (ω ∩ {[]}ᶜ) = T.keptTree ω :=
    keptTree_congr fun x _ hx ↦ by simp [hx]
  have h' : setBer((Set.univ : Set (List ℕ)), p) ({ω | [] ∈ ω} ∩ {ω | T.keptTree ω ∈ S}) =
      setBer((Set.univ : Set (List ℕ)), p) {ω | [] ∈ ω} *
        setBer((Set.univ : Set (List ℕ)), p) {ω | T.keptTree ω ∈ S} := by
    simpa [Set.preimage, hcongr] using h
  rw [← hp]
  simpa [Set.preimage, Set.inter_def] using h'

/-- The pairs of the subtree at a child `[i]` and the configuration `{y | i :: y ∈ ω}` depend
measurably on the tree and the configuration `ω`. -/
private theorem measurable_child_prodMk_preimage_cons (k : ℕ) :
    Measurable fun (x : LocallyFiniteTree × Set (List ℕ)) (i : Fin k) ↦
      (x.1.child ((i : ℕ) + 1), (((i : ℕ) + 1) :: ·) ⁻¹' x.2) :=
  .of_eval fun i ↦ ((measurable_child _).comp measurable_fst).prodMk <|
    measurable_set_iff.2 fun y ↦ (measurable_set_mem (((i : ℕ) + 1) :: y)).comp measurable_snd

/-- Given that the root of the BGW tree has `k` children, the pairs of the subtree at a child `[i]`
and the configuration `{y | i :: y ∈ ω}` are independent copies of the pair of the tree and the
configuration. -/
private theorem map_restrict_rootDegree_prod_setBernoulli [IsProbabilityMeasure ν] (k : ℕ) :
    (((bgwLaw ν).prod setBer(Set.univ, p)).restrict {x | x.1.rootDegree = k}).map
        (fun x (i : Fin k) ↦ (x.1.child ((i : ℕ) + 1), (((i : ℕ) + 1) :: ·) ⁻¹' x.2)) =
      ν {k} • Measure.pi fun _ : Fin k ↦ (bgwLaw ν).prod setBer(Set.univ, p) := by
  -- the configurations at the children are independent
  let e : (Σ _ : Fin k, List ℕ) ↪ List ℕ :=
    ⟨fun x ↦ ((x.1 : ℕ) + 1) :: x.2, by rintro ⟨i, u⟩ ⟨j, v⟩ h; simpa [Fin.val_inj] using h⟩
  have hω : setBer((Set.univ : Set (List ℕ)), p).map
      (fun ω (i : Fin k) ↦ (((i : ℕ) + 1) :: ·) ⁻¹' ω) =
        Measure.pi fun _ : Fin k ↦ setBer((Set.univ : Set (List ℕ)), p) := by
    have h := map_pi_preimage_setBernoulli (u := Set.univ) e p
    simp only [Set.preimage_univ, infinitePi_eq_pi] at h
    -- `e ⟨i, y⟩` is `(i + 1) :: y` by the definition of the local embedding `e`
    exact h
  have hωm : Measurable fun (ω : Set (List ℕ)) (i : Fin k) ↦ (((i : ℕ) + 1) :: ·) ⁻¹' ω :=
    .of_eval fun i ↦ measurable_set_iff.2 fun y ↦ measurable_set_mem (((i : ℕ) + 1) :: y)
  have hc : Measurable fun (T : LocallyFiniteTree) (i : Fin k) ↦ T.child ((i : ℕ) + 1) := by
    fun_prop
  -- the equivalence that pairs the subtrees with their configurations
  let pairing :=
    (MeasurableEquiv.arrowProdEquivProdArrow LocallyFiniteTree (Set (List ℕ)) (Fin k)).symm
  have hzip : ((Measure.pi fun _ : Fin k ↦ bgwLaw ν).prod
      (Measure.pi fun _ : Fin k ↦ setBer((Set.univ : Set (List ℕ)), p))).map pairing =
        Measure.pi fun _ : Fin k ↦ (bgwLaw ν).prod setBer(Set.univ, p) :=
    (measurePreserving_arrowProdEquivProdArrow LocallyFiniteTree (Set (List ℕ)) (Fin k)
      (fun _ ↦ bgwLaw ν) fun _ ↦ setBer(Set.univ, p)).symm.map_eq
  have hset : {x : LocallyFiniteTree × Set (List ℕ) | x.1.rootDegree = k} =
      Prod.fst ⁻¹' (rootDegree ⁻¹' {k}) := by
    ext
    simp
  calc
    _ = ((((bgwLaw ν).restrict (rootDegree ⁻¹' {k})).prod setBer(Set.univ, p)).map
          (Prod.map (fun T (i : Fin k) ↦ T.child ((i : ℕ) + 1))
            fun ω (i : Fin k) ↦ (((i : ℕ) + 1) :: ·) ⁻¹' ω)).map pairing := by
      rw [map_map pairing.measurable (hc.prodMap hωm), restrict_prod_eq_prod_univ, Set.prod_univ,
        hset]
      -- both maps send `(T, ω)` to the family of pairs: `pairing` computes by `rfl`
      rfl
    _ = ((ν {k} • Measure.pi fun _ : Fin k ↦ bgwLaw ν).prod
          (Measure.pi fun _ : Fin k ↦ setBer((Set.univ : Set (List ℕ)), p))).map pairing := by
      rw [← map_prod_map _ _ hc hωm, map_restrict_rootDegree_bgwLaw, hω]
    _ = ν {k} • Measure.pi fun _ : Fin k ↦ (bgwLaw ν).prod setBer(Set.univ, p) := by
      rw [prod_smul_left, Measure.map_smul _ pairing.measurable.aemeasurable, hzip]

/-- The subtrees at the children of the root of the cluster are the clusters in the subtrees of `T`
at the open children of the root, in order. -/
private theorem ofFn_child_keptTree_eq_map_filter {T : LocallyFiniteTree} {ω : Set (List ℕ)}
    [DecidablePred fun x : LocallyFiniteTree × Set (List ℕ) ↦ x ∈ {x | [] ∈ x.2}] {k : ℕ}
    (hk : T.rootDegree = k) :
    List.ofFn (fun l : Fin (T.keptTree ω).rootDegree ↦ (T.keptTree ω).child ((l : ℕ) + 1)) =
      ((List.ofFn fun i : Fin k ↦
        (T.child ((i : ℕ) + 1), (((i : ℕ) + 1) :: ·) ⁻¹' ω)).filter
          (· ∈ {x : LocallyFiniteTree × Set (List ℕ) | [] ∈ x.2})).map
            fun x ↦ x.1.keptTree x.2 := by
  classical
  have hrange : List.range' 1 (T.val []) = List.ofFn fun i : Fin k ↦ (i : ℕ) + 1 := by
    rw [← rootDegree_eq, hk]
    exact List.ext_getElem (by simp) fun i _ _ ↦ by simp [add_comm]
  have hofFn : (List.ofFn fun i : Fin k ↦ (T.child ((i : ℕ) + 1), (((i : ℕ) + 1) :: ·) ⁻¹' ω)) =
      (List.ofFn fun i : Fin k ↦ (i : ℕ) + 1).map fun j ↦ (T.child j, (j :: ·) ⁻¹' ω) := by
    simp [List.map_ofFn, Function.comp_def]
  rw [ofFn_child_keptTree, keptChildren_def, hrange, hofFn, List.filter_map, List.map_map]
  simp [Function.comp_def]

/-- On the event that the root of `T` has `k` children, the root of the cluster has `r` children
whose subtrees lie in the sets `S 0, …, S (r - 1)` exactly when the open children among the `k`
children of the root of `T`, in order, are `r` in number and have their clusters in these sets. -/
private theorem preimage_keptTree_inter_rootDegree_eq {E : Set (LocallyFiniteTree × Set (List ℕ))}
    [DecidablePred (· ∈ E)] (hE : E = {x | [] ∈ x.2}) {r : ℕ} (S : Fin r → Set LocallyFiniteTree)
    (k : ℕ) :
    (fun x : LocallyFiniteTree × Set (List ℕ) ↦ x.1.keptTree x.2) ⁻¹' (rootDegree ⁻¹' {r} ∩
          (fun (T : LocallyFiniteTree) (l : Fin r) ↦ T.child ((l : ℕ) + 1)) ⁻¹' Set.univ.pi S) ∩
        (fun x ↦ x.1.rootDegree) ⁻¹' {k} =
      (fun x (i : Fin k) ↦ (x.1.child ((i : ℕ) + 1), (((i : ℕ) + 1) :: ·) ⁻¹' x.2)) ⁻¹'
          {y | List.Forall₂ (· ∈ ·) ((List.ofFn y).filter (· ∈ E))
            ((List.ofFn S).map fun B ↦ (fun x ↦ x.1.keptTree x.2) ⁻¹' B)} ∩
        {x | x.1.rootDegree = k} := by
  subst hE
  ext ⟨T, ω⟩
  refine and_congr_left fun hk ↦ ?_
  have h := rootDegree_eq_and_forall_child_mem_iff (T := T.keptTree ω) (S := S)
  rw [ofFn_child_keptTree_eq_map_filter hk, List.forall₂_map_left_iff] at h
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.forall₂_map_right_iff]
  simpa using h

/-- The cluster for the Bernoulli random set of all words has the branching property. -/
private theorem isBGW_map_keptTree_prod_setBernoulli_univ [IsProbabilityMeasure ν] :
    (((bgwLaw ν).prod setBer(Set.univ, p)).map fun x ↦ x.1.keptTree x.2).IsBGW (thinLaw p ν) := by
  classical
  set P := (bgwLaw ν).prod setBer((Set.univ : Set (List ℕ)), p) with hP
  have : IsProbabilityMeasure (P.map fun x ↦ x.1.keptTree x.2) :=
    (isProbabilityMeasure_map_iff measurable_keptTree.aemeasurable).2 inferInstance
  refine isBGW_iff_measure_inter_preimage_pi.2 fun r S hS ↦ ?_
  set E : Set (LocallyFiniteTree × Set (List ℕ)) := {x | [] ∈ x.2} with hE
  have hEm : MeasurableSet E := measurable_snd (measurableSet_mem [])
  have hEc : P Eᶜ = (toNNReal (σ p) : ℝ≥0∞) := by
    have : Eᶜ = Set.univ ×ˢ {ω : Set (List ℕ) | Disjoint (({[]} : Finset (List ℕ)) : Set _) ω} := by
      ext; simp [hE]
    rw [this, hP, prod_prod, setBernoulli_setOf_disjoint p (Set.subset_univ _)]
    simp
  -- the sets of pairs whose clusters lie in the sets `S l`
  set Ss : List (Set (LocallyFiniteTree × Set (List ℕ))) :=
    (List.ofFn S).map fun B ↦ (fun x ↦ x.1.keptTree x.2) ⁻¹' B with hSs
  have hSsm : ∀ B ∈ Ss, MeasurableSet B := by
    simpa [hSs, List.forall_mem_ofFn_iff] using fun l ↦ measurable_keptTree (hS l)
  have hprod : (Ss.map fun B ↦ P (E ∩ B)).prod =
      (toNNReal p : ℝ≥0∞) ^ r * ∏ l, P.map (fun x ↦ x.1.keptTree x.2) (S l) := by
    rw [hSs, List.map_map, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply, hP, hE, prod_setBernoulli_setOf_nil_mem_inter ν p (hS _),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hdeg : Measurable fun x : LocallyFiniteTree × Set (List ℕ) ↦ x.1.rootDegree := by fun_prop
  -- sum over the number `k` of children of the root of `T`
  rw [map_apply measurable_keptTree ((measurable_rootDegree (measurableSet_singleton r)).inter
      ((by fun_prop : Measurable _) (.univ_pi hS))),
    ← tsum_measure_inter_preimage_singleton hdeg, thinLaw_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  have hG := measurableSet_setOf_forall₂_filter_ofFn hEm k hSsm
  have hΦ := measurable_child_prodMk_preimage_cons k
  calc
    _ = P ((fun x (i : Fin k) ↦ (x.1.child ((i : ℕ) + 1), (((i : ℕ) + 1) :: ·) ⁻¹' x.2)) ⁻¹'
          {y | List.Forall₂ (· ∈ ·) ((List.ofFn y).filter (· ∈ E)) Ss} ∩
            {x | x.1.rootDegree = k}) := by
      rw [preimage_keptTree_inter_rootDegree_eq hE]
    _ = ν {k} * Measure.pi (fun _ : Fin k ↦ P)
          {y | List.Forall₂ (· ∈ ·) ((List.ofFn y).filter (· ∈ E)) Ss} :=
      measure_preimage_inter_eq_of_map_restrict_eq_smul hΦ hG
        (map_restrict_rootDegree_prod_setBernoulli ν p k)
    _ = ν {k} * (k.choose r * (toNNReal (σ p) : ℝ≥0∞) ^ (k - r) *
          ((toNNReal p : ℝ≥0∞) ^ r * ∏ l, P.map (fun x ↦ x.1.keptTree x.2) (S l))) := by
      rw [pi_setOf_forall₂_filter_ofFn _ hEm, hprod, hEc]
      simp [hSs]
    _ = _ := by
      rw [binomial_singleton_eq_toNNReal]
      ring

/-- **The percolation cluster of a BGW tree is a BGW tree.** Let `T` be a BGW tree with offspring
law `ν` and let `ω` be an independent random set of words that contains each non-root word with
probability `p`, independently. Then the open cluster of the root of `T`, renumbered as a plane
tree, is a BGW tree whose offspring law is the binomial thinning `thinLaw p ν`. The usual choice of
the set `u` of eligible words is `{x | x ≠ []}`; whether `[]` is eligible does not matter, because
`[]` stands for no edge. When `ν` is not a probability measure, both sides are zero. -/
theorem map_keptTree_prod_setBernoulli {u : Set (List ℕ)} (hu : {x | x ≠ []} ⊆ u) :
    ((bgwLaw ν).prod setBer(u, p)).map (fun x ↦ x.1.keptTree x.2) = bgwLaw (thinLaw p ν) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · have hν' : ¬IsProbabilityMeasure (thinLaw p ν) := fun h ↦
      hν ⟨(thinLaw_univ p ν).symm.trans h.measure_univ⟩
    simp [bgwLaw_of_not_isProbabilityMeasure hν, bgwLaw_of_not_isProbabilityMeasure hν']
  rw [← map_keptTree_prod_setBernoulli_inter, Set.inter_eq_right.2 hu, ← Set.univ_inter {x | _},
    map_keptTree_prod_setBernoulli_inter]
  exact (isBGW_iff_eq_bgwLaw _ _).1 (isBGW_map_keptTree_prod_setBernoulli_univ ν p)

end MeasureTheory.Measure
