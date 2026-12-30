/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.MeasurableSpace
public import TauCeti.Combinatorics.ButcherTree.RootSplit
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Data.Fintype.Fin
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Grafting independent random trees

Let `μ i`, `i ∈ ι`, be laws of random rooted trees, indexed by a finite type. Drawing
independent trees `tᵢ` with these laws and attaching their roots as the children of a new root
gives a random rooted tree `[tᵢ : i ∈ ι]`. Its law `TauCeti.ButcherTree.graftPi μ` is the image of
the product measure `Measure.pi μ` under unordered grafting.

The children of the new root form a multiset, so each *occurrence* `i ∈ ι` carries its own product
coordinate, even when two occurrences have the same law. In particular the mass of a tree
`[c]` with child multiset `c` sums the products `∏ᵢ μ i {f i}` over all the families
`f : ι → ButcherTree` whose multiset of values is `c`
(`TauCeti.ButcherTree.graftPi_singleton_node`): two children with the same law and two distinct
shapes `a ≠ b` give `[a, b]` through both assignments.

A Markov branching family assigns a law `T n` of a random rooted tree to each size `n`. Given the
sizes `ℓ = (i₁, …, i_d)` of the children of the root, its subtrees are independent with laws
`T i₁, …, T i_d`; their graft is `TauCeti.ButcherTree.graftLaw T ℓ`. This depends only on the
multiset of the sizes (`TauCeti.ButcherTree.graftLaw_perm`), and when each `T i` is carried by trees
of size `i`, the graft has root split `ℓ` almost surely and is carried by trees of size `n` when `ℓ`
is an allowed split of a positive size `n`.

## Main definitions

* `TauCeti.ButcherTree.graftPi μ`: the law of the graft of independent trees with laws `μ i`.
* `TauCeti.ButcherTree.graftLaw T ℓ`: the law of the graft of independent trees with laws
  `T i₁, …, T i_d` for a list `ℓ = (i₁, …, i_d)` of sizes.

## Main results

* `TauCeti.ButcherTree.graftPi_comp_equiv`, `TauCeti.ButcherTree.graftLaw_perm`: invariance under
  reindexing the occurrences.
* `TauCeti.ButcherTree.graftLaw_congr`, `TauCeti.ButcherTree.graftLaw_singleton_node_congr`: the
  graft along `ℓ` only depends on the laws of the sizes in `ℓ`, and its mass at a tree only on their
  masses at the children of that tree.
* `TauCeti.ButcherTree.graftPi_of_isEmpty`, `TauCeti.ButcherTree.graftLaw_nil`: the empty graft is
  the single vertex.
* `TauCeti.ButcherTree.graftPi_singleton_node`, `TauCeti.ButcherTree.graftLaw_singleton_node`: the
  mass of a single tree, as a sum over the families of children with the given multiset.
* `TauCeti.ButcherTree.graftPi_range_unary`, `TauCeti.ButcherTree.graftLaw_range_unary`: a graft of
  a number of trees other than one has no unary root.
* `TauCeti.ButcherTree.ae_rootSplit_graftPi`, `TauCeti.ButcherTree.ae_size_graftPi` and their
  forms for `graftLaw`: grafting trees of prescribed sizes gives the corresponding root split, and
  a tree of size `n` when the sizes form an allowed split of `n`.

## References

* [P] C. Pagnard, [*Local limits of Markov Branching trees and their volume
  growth*](https://arxiv.org/pdf/1608.06968v1), arXiv:1608.06968v1, §2.2.
* [HM] B. Haas and G. Miermont, [*Scaling limits of Markov branching trees with applications to
  Galton-Watson and random unordered trees*](https://arxiv.org/pdf/1003.3632v3),
  arXiv:1003.3632v3, §1.2.
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti.ButcherTree

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-! ### Grafting a finite family of independent trees -/

/-- The law of the rooted tree `[tᵢ : i ∈ ι]` whose root children `tᵢ` are independent with
laws `μ i`: the image of the product measure under unordered grafting. -/
def graftPi (μ : ι → Measure ButcherTree) : Measure ButcherTree :=
  (Measure.pi μ).map fun f ↦ node (univ.val.map f)

/-- The graft of a family of laws is the image of their product under grafting. -/
theorem graftPi_def (μ : ι → Measure ButcherTree) :
    graftPi μ = (Measure.pi μ).map fun f ↦ node (univ.val.map f) := (rfl)

/-- The graft gives a set `s` of trees the product mass of the families of children whose graft
lies in `s`. -/
theorem graftPi_apply (μ : ι → Measure ButcherTree) (s : Set ButcherTree) :
    graftPi μ s = Measure.pi μ {f | node (univ.val.map f) ∈ s} :=
  Measure.map_apply (measurable_of_countable _) (.of_discrete)

/-- Grafting independent trees with probability laws gives a probability law. -/
instance (μ : ι → Measure ButcherTree) [∀ i, IsProbabilityMeasure (μ i)] :
    IsProbabilityMeasure (graftPi μ) := by
  rw [graftPi_def]
  infer_instance

/-- The graft of an empty family is the single vertex. -/
theorem graftPi_of_isEmpty [IsEmpty ι] (μ : ι → Measure ButcherTree) :
    graftPi μ = Measure.dirac (node 0) := by
  rw [graftPi_def, Measure.pi_of_empty μ, Measure.map_dirac' (measurable_of_countable _)]
  simp [univ_eq_empty]

/-- Grafting a single tree under a new root. -/
theorem graftPi_of_unique [Unique ι] (μ : ι → Measure ButcherTree) :
    graftPi μ = (μ default).map unary := by
  rw [graftPi_def, ← (measurePreserving_piUnique μ).map_eq,
    Measure.map_map (measurable_of_countable _) (MeasurableEquiv.measurable _)]
  congr 1
  funext f
  simp [univ_unique, unary_def]

/-- A graft of a number of trees other than one has no unary root: the new root has one child for
each occurrence. -/
theorem graftPi_range_unary (μ : ι → Measure ButcherTree) (h : Fintype.card ι ≠ 1) :
    graftPi μ (Set.range unary) = 0 := by
  rw [graftPi_apply, ← measure_empty (μ := Measure.pi μ)]
  congr 1
  ext f
  simpa using h

/-- Reindexing the occurrences does not change the graft. -/
theorem graftPi_comp_equiv (μ : ι → Measure ButcherTree) (e : κ ≃ ι) :
    graftPi (fun k ↦ μ (e k)) = graftPi μ := by
  rw [graftPi_def, graftPi_def, ← (measurePreserving_pi_comp_equiv μ e).map_eq,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1
  funext f
  rw [Function.comp_apply, ← Multiset.map_univ_val_equiv e, Multiset.map_map]
  simp

/-- **The mass of a grafted tree.** The graft gives the tree `[c]` the sum, over the families
of children `f` with multiset of values `c`, of the product of the masses `μ i {f i}`. Two
occurrences with the same law and different trees contribute through both assignments. -/
theorem graftPi_singleton_node (μ : ι → Measure ButcherTree) (c : Multiset ButcherTree) :
    graftPi μ {node c} =
      ∑' f : {f : ι → ButcherTree // univ.val.map f = c}, ∏ i, μ i {f.val i} := by
  rw [graftPi_apply]
  simp only [Set.mem_singleton_iff, node_inj]
  rw [← Measure.tsum_indicator_apply_singleton _ _ (.of_discrete), ← _root_.tsum_subtype]
  simp only [pi_singleton]
  exact (Equiv.subtypeEquivRight (p := (· ∈ {f : ι → ButcherTree | univ.val.map f = c}))
    (q := fun f ↦ univ.val.map f = c) fun _ ↦ Set.mem_ofPred_eq.to_iff).tsum_eq
      fun f ↦ ∏ i, μ i {f.val i}

/-- Two children with distinct trees `a ≠ b` give the tree `[a, b]` through both assignments. -/
theorem graftPi_singleton_node_pair (μ : Fin 2 → Measure ButcherTree) {a b : ButcherTree}
    (hab : a ≠ b) :
    graftPi μ {node {a, b}} = μ 0 {a} * μ 1 {b} + μ 0 {b} * μ 1 {a} := by
  have hS : {f : Fin 2 → ButcherTree | node (univ.val.map f) ∈ ({node {a, b}} : Set _)} =
      ↑({![a, b], ![b, a]} : Finset (Fin 2 → ButcherTree)) := by
    ext f
    simp only [Set.mem_singleton_iff, node_inj, Set.mem_ofPred_eq, Fin.univ_val_map_eq_pair_iff]
    simp
  rw [graftPi_apply, hS, ← sum_measure_singleton, sum_pair (by simp [funext_iff, hab])]
  simp [pi_singleton]

/-- Two children with the same tree `a` give the tree `[a, a]` through a single assignment. -/
theorem graftPi_singleton_node_pair_self (μ : Fin 2 → Measure ButcherTree) (a : ButcherTree) :
    graftPi μ {node {a, a}} = μ 0 {a} * μ 1 {a} := by
  have hS : {f : Fin 2 → ButcherTree | node (univ.val.map f) ∈ ({node {a, a}} : Set _)} =
      {![a, a]} := by
    ext f
    simp only [Set.mem_singleton_iff, node_inj, Set.mem_ofPred_eq, Fin.univ_val_map_eq_pair_iff,
      or_self]
  rw [graftPi_apply, hS, pi_singleton]
  simp

/-- If the `i`-th child is almost surely of size `k i`, then the root split of the graft is almost
surely the multiset of the `k i`. -/
theorem ae_rootSplit_graftPi {μ : ι → Measure ButcherTree} {b : Size}
    {k : ι → ℕ} (h : ∀ i, ∀ᵐ t ∂μ i, size b t = k i) :
    ∀ᵐ t ∂graftPi μ, rootSplit b t = univ.val.map k := by
  rw [graftPi_def, ae_map_iff (measurable_of_countable _).aemeasurable (.of_discrete)]
  filter_upwards [Measure.ae_pi_of_ae h] with f hf
  rw [rootSplit_node, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ hf i

/-- If the `i`-th child is almost surely of size `k i` and these sizes form an allowed split of a
positive size `n`, then the graft is almost surely of size `n`. -/
theorem ae_size_graftPi {μ : ι → Measure ButcherTree} {b : Size}
    {A : Set ℕ} {n : ℕ} {k : ι → ℕ} (hk : Allowed b A n (univ.val.map k)) (hn : 0 < n)
    (h : ∀ i, ∀ᵐ t ∂μ i, size b t = k i) :
    ∀ᵐ t ∂graftPi μ, size b t = n := by
  filter_upwards [ae_rootSplit_graftPi h] with t ht
  rw [← node_children t]
  exact size_node_of_allowed (by rwa [← rootSplit_def, ht]) hn

/-! ### Grafting along a list of sizes -/

variable {T : ℕ → Measure ButcherTree} {ℓ ℓ' : List ℕ}

/-- The law of the tree whose root children are independent with laws `T i₁, …, T i_d`, for the
list of sizes `ℓ = (i₁, …, i_d)`. Each entry of `ℓ` carries its own independent child, also when
sizes repeat. -/
def graftLaw (T : ℕ → Measure ButcherTree) (ℓ : List ℕ) : Measure ButcherTree :=
  graftPi fun j : Fin ℓ.length ↦ T ℓ[j]

/-- The graft along a list of sizes is the graft of the family indexed by its positions. -/
theorem graftLaw_def (T : ℕ → Measure ButcherTree) (ℓ : List ℕ) :
    graftLaw T ℓ = graftPi fun j : Fin ℓ.length ↦ T ℓ[j] := (rfl)

/-- The graft along the empty list is the single vertex. -/
@[simp] theorem graftLaw_nil (T : ℕ → Measure ButcherTree) :
    graftLaw T [] = Measure.dirac (node 0) := by
  have : IsEmpty (Fin ([] : List ℕ).length) := (finCongr List.length_nil).isEmpty
  rw [graftLaw_def, graftPi_of_isEmpty]

/-- The graft along a single size `i` adds a root above a tree with law `T i`. -/
@[simp] theorem graftLaw_singleton (T : ℕ → Measure ButcherTree) (i : ℕ) :
    graftLaw T [i] = (T i).map unary := by
  have : Unique (Fin [i].length) := (finCongr List.length_singleton).unique
  rw [graftLaw_def, graftPi_of_unique]
  simp

/-- A graft along a list of sizes of length other than one has no unary root. -/
theorem graftLaw_range_unary (h : ℓ.length ≠ 1) : graftLaw T ℓ (Set.range unary) = 0 :=
  graftPi_range_unary _ (by simpa using h)

/-- Grafting along a list of sizes with probability laws gives a probability law. -/
theorem isProbabilityMeasure_graftLaw (hT : ∀ i ∈ ℓ, IsProbabilityMeasure (T i)) :
    IsProbabilityMeasure (graftLaw T ℓ) := by
  have : ∀ j : Fin ℓ.length, IsProbabilityMeasure (T ℓ[j]) := fun j ↦ hT _ (List.getElem_mem j.isLt)
  rw [graftLaw_def]
  infer_instance

/-- The graft along a list of sizes only depends on the multiset of the sizes. -/
theorem graftLaw_perm (h : ℓ.Perm ℓ') : graftLaw T ℓ = graftLaw T ℓ' := by
  obtain ⟨e, he⟩ := Function.exists_equiv_of_map_univ_eq
    (u := fun j : Fin ℓ'.length ↦ ℓ'[j]) (v := fun j : Fin ℓ.length ↦ ℓ[j])
    (by simpa [List.ofFn_getElem] using (Multiset.coe_eq_coe.2 h).symm)
  rw [graftLaw_def, graftLaw_def, ← graftPi_comp_equiv _ e]
  congr 1
  funext j
  exact congrArg T (congrFun he j)

/-- The graft along a list of sizes `ℓ` only depends on the laws `T i` with `i ∈ ℓ`. -/
theorem graftLaw_congr {U : ℕ → Measure ButcherTree} (h : ∀ i ∈ ℓ, T i = U i) :
    graftLaw T ℓ = graftLaw U ℓ := by
  rw [graftLaw_def, graftLaw_def]
  congr 1
  funext j
  exact h _ (List.getElem_mem j.isLt)

/-- The graft along the list of a multiset of sizes is the graft along any list with that
multiset. -/
theorem graftLaw_toList_coe : graftLaw T (ℓ : Multiset ℕ).toList = graftLaw T ℓ :=
  graftLaw_perm <| Multiset.coe_eq_coe.1 (Multiset.coe_toList _)

/-- **The mass of a grafted tree.** The graft along `ℓ = (i₁, …, i_d)` gives the tree `[c]`
the sum, over the lists of children `(t₁, …, t_d)` with multiset `c`, of `T i₁ {t₁} ⋯ T i_d {t_d}`.
-/
theorem graftLaw_singleton_node (c : Multiset ButcherTree) :
    graftLaw T ℓ {node c} =
      ∑' f : {f : Fin ℓ.length → ButcherTree // (List.ofFn f : Multiset _) = c},
        ∏ j, T ℓ[j] {f.val j} := by
  rw [graftLaw_def, graftPi_singleton_node]
  exact (Equiv.subtypeEquivRight (p := fun f : Fin ℓ.length → ButcherTree ↦ univ.val.map f = c)
    (q := fun f ↦ (List.ofFn f : Multiset _) = c) fun f ↦ by rw [Fin.univ_val_map]).tsum_eq
      fun f ↦ ∏ j, T ℓ[j] {f.val j}

/-- The mass of the tree `[c]` under the graft along `ℓ` only depends on the masses `T i {u}` of
the children `u ∈ c` for the sizes `i ∈ ℓ`. -/
theorem graftLaw_singleton_node_congr {U : ℕ → Measure ButcherTree} {c : Multiset ButcherTree}
    (h : ∀ i ∈ ℓ, ∀ u ∈ c, T i {u} = U i {u}) :
    graftLaw T ℓ {node c} = graftLaw U ℓ {node c} := by
  rw [graftLaw_singleton_node, graftLaw_singleton_node]
  refine tsum_congr fun f ↦ prod_congr rfl fun j _ ↦ h _ (List.getElem_mem j.isLt) _ ?_
  have hj : f.val j ∈ (List.ofFn f.val : Multiset ButcherTree) :=
    Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨j, rfl⟩)
  rwa [f.property] at hj

/-- If each `T i` with `i ∈ ℓ` is carried by trees of size `i`, then the graft along `ℓ` has root
split `ℓ` almost surely. -/
theorem ae_rootSplit_graftLaw {b : Size} (h : ∀ i ∈ ℓ, ∀ᵐ t ∂T i, size b t = i) :
    ∀ᵐ t ∂graftLaw T ℓ, rootSplit b t = ℓ := by
  rw [graftLaw_def]
  filter_upwards [ae_rootSplit_graftPi (k := fun j : Fin ℓ.length ↦ ℓ[j])
    fun j ↦ h _ (List.getElem_mem j.isLt)] with t ht
  simpa [List.ofFn_getElem] using ht

/-- If each `T i` with `i ∈ ℓ` is carried by trees of size `i` and `ℓ` is an allowed split of a
positive size `n`, then the graft along `ℓ` is carried by trees of size `n`. -/
theorem ae_size_graftLaw {b : Size} {A : Set ℕ} {n : ℕ} (hℓ : Allowed b A n ℓ) (hn : 0 < n)
    (h : ∀ i ∈ ℓ, ∀ᵐ t ∂T i, size b t = i) :
    ∀ᵐ t ∂graftLaw T ℓ, size b t = n :=
  ae_size_graftPi (k := fun j : Fin ℓ.length ↦ ℓ[j])
    (by simpa [Fin.univ_val_map, List.ofFn_getElem] using hℓ) hn
    fun j ↦ h _ (List.getElem_mem j.isLt)

/-! ### Example

Two children of the same size `n`, each equal to `a` or to `b ≠ a` with probability `1 / 2`:
the unordered outcome `[a, b]` has probability `1 / 2` and `[a, a]` has probability `1 / 4`. -/

example {T : ℕ → Measure ButcherTree} {n : ℕ} {a b : ButcherTree} (hab : a ≠ b)
    (ha : T n {a} = 2⁻¹) (hb : T n {b} = 2⁻¹) :
    graftLaw T [n, n] {node {a, b}} = 2⁻¹ ∧ graftLaw T [n, n] {node {a, a}} = 4⁻¹ := by
  rw [graftLaw_def]
  refine ⟨(graftPi_singleton_node_pair _ hab).trans ?_,
    (graftPi_singleton_node_pair_self _ a).trans ?_⟩
  · simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ]
    rw [ha, hb, ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
  · simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_one, List.getElem_cons_zero,
      List.getElem_cons_succ]
    rw [ha, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num

end TauCeti.ButcherTree
