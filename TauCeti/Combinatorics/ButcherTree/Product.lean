/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import TauCeti.Combinatorics.ButcherTree.Basic
import Mathlib.Data.Multiset.Sections
import TauCeti.Data.List.Sections

/-!
# Ordered subtrees and the composition product of B-series coefficients

For an ordered tree `τ`, `TauCeti.OrderedTree.cuts τ` lists the pairs `(θ, τ \ θ)` with `θ` a
subtree of `τ` that contains the root and `τ \ θ` the list of the subtrees removed from `τ` to
obtain `θ`: for each child of the root, either the whole child is removed, or a subtree of it
containing its root is kept. These are the ordered subtrees of Hairer, Lubich and Wanner, without
the empty one.

For coefficient maps `a b : Option ButcherTree → R` into a semiring, where `none`
stands for the empty tree `∅`, the composition product is

`(a b)(∅) = b(∅)`, `(a b)(t) = b(∅) a(t) + ∑_θ b(θ) ∏_{δ ∈ t \ θ} a(δ)`,

computed on the representative `ButcherTree.out t`. Reordering children permutes the cuts and
the removed subtrees, so for a commutative semiring the product may be computed on any
representative.

## Main definitions

* `TauCeti.OrderedTree.cuts`: the ordered subtrees containing the root, with the removed forests;
  `TauCeti.OrderedTree.cuts_node` is its defining equation.
* `TauCeti.butcherProduct`: the composition product of two coefficient maps, with its values
  `TauCeti.butcherProduct_none` and `TauCeti.butcherProduct_some`.

## Main results

* `TauCeti.OrderedTree.coe_map_cuts_eq_of_mk_eq`: equivalent ordered trees have the same multiset
  of cuts, up to equivalence of the kept subtree and of each removed subtree.
* `TauCeti.butcherProduct_some_mk`: the composition product may be computed on any
  representative.

## References

* E. Hairer, C. Lubich and G. Wanner, *Geometric Numerical Integration*, 2nd ed., Springer,
  2006, Section III.1.4, (1.33) and (1.38), pp. 60–62.
* J. C. Butcher, *B-Series: Algebraic Analysis of Numerical Methods*, Springer, 2021,
  Theorem 3.9C, p. 139.
-/

public section

namespace TauCeti

namespace OrderedTree

/-- The ordered subtrees `θ` of an ordered tree that contain the root, each with the list
`τ \ θ` of the removed subtrees: for each child of the root, either the whole child is removed
(`none`), or a subtree of it containing its root is kept. -/
def cuts : OrderedTree → List (OrderedTree × List OrderedTree)
  | node m ch =>
    (List.ofFn fun i : Fin m ↦
        ((none, [ch i]) :: (cuts (ch i)).map fun q ↦ (some q.1, q.2) :
          List (Option OrderedTree × List OrderedTree))).sections.map fun l ↦
      (node (l.filterMap Prod.fst).length fun i ↦ (l.filterMap Prod.fst).get i,
        (l.map Prod.snd).flatten)

/-- The defining equation of `OrderedTree.cuts`. -/
theorem cuts_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).cuts =
      (List.ofFn fun i : Fin m ↦
          ((none, [ch i]) :: (cuts (ch i)).map fun q ↦ (some q.1, q.2) :
            List (Option OrderedTree × List OrderedTree))).sections.map fun l ↦
        (node (l.filterMap Prod.fst).length fun i ↦ (l.filterMap Prod.fst).get i,
          (l.map Prod.snd).flatten) := by
  rw [cuts]

/-- The rooted tree of the kept subtree and the multiset of the rooted trees of the removed
subtrees of a cut. -/
private noncomputable def cutTrees (q : OrderedTree × List OrderedTree) :
    ButcherTree × Multiset ButcherTree :=
  (ButcherTree.mk q.1, (q.2.map ButcherTree.mk : Multiset ButcherTree))

/-- The rooted trees of a choice for one child: the kept subtree, if any, and the removed
subtrees. -/
private noncomputable def choiceTrees (o : Option OrderedTree × List OrderedTree) :
    Option ButcherTree × Multiset ButcherTree :=
  (o.1.map ButcherTree.mk, (o.2.map ButcherTree.mk : Multiset ButcherTree))

/-- The rooted trees of a cut assembled from one choice per child. -/
private noncomputable def assemble (s : Multiset (Option ButcherTree × Multiset ButcherTree)) :
    ButcherTree × Multiset ButcherTree :=
  (ButcherTree.node (s.filterMap Prod.fst), (s.map Prod.snd).sum)

/-- The rooted trees of the choices for a child `c`: remove it, or keep one of its cuts. -/
private noncomputable def childChoices (c : OrderedTree) :
    Multiset (Option ButcherTree × Multiset ButcherTree) :=
  (none, {ButcherTree.mk c}) ::ₘ
    (((c.cuts.map cutTrees : List _) : Multiset (ButcherTree × Multiset ButcherTree))).map
      fun p ↦ (some p.1, p.2)

/-- The rooted trees of the cut assembled from the choices `l`, one per child. -/
private theorem cutTrees_assemble (l : List (Option OrderedTree × List OrderedTree)) :
    cutTrees (node (l.filterMap Prod.fst).length fun i ↦ (l.filterMap Prod.fst).get i,
      (l.map Prod.snd).flatten) = assemble (l.map choiceTrees : Multiset _) := by
  refine Prod.ext ?_ ?_
  · simp only [cutTrees, assemble, ButcherTree.mk_node, Multiset.filterMap_coe]
    congr 1
    simp [List.ofFn_getElem_eq_map, List.filterMap_map, List.map_filterMap, choiceTrees,
      Function.comp_def]
  · simp only [cutTrees, assemble, Multiset.map_coe, Multiset.sum_coe, List.map_map]
    induction l with
    | nil => simp
    | cons o l ih => simp_all [choiceTrees, ← Multiset.coe_add, List.map_flatten]

/-- The multiset of the rooted trees of the cuts of `node m ch`, from the choices per child. -/
private theorem coe_map_cuts_node (m : ℕ) (ch : Fin m → OrderedTree) :
    Multiset.ofList ((node m ch).cuts.map cutTrees) =
      (Multiset.Sections (List.ofFn fun i ↦ childChoices (ch i) : Multiset _)).map assemble := by
  have hchoices (c : OrderedTree) :
      ((((none, [c]) :: (cuts c).map fun q ↦ (some q.1, q.2) :
        List (Option OrderedTree × List OrderedTree)).map choiceTrees : List _) : Multiset _) =
        childChoices c := by
    simp [childChoices, choiceTrees, cutTrees, Function.comp_def]
  set L := List.ofFn fun i : Fin m ↦ ((none, [ch i]) :: (cuts (ch i)).map fun q ↦ (some q.1, q.2) :
    List (Option OrderedTree × List OrderedTree))
  have h1 : (L.sections.map fun l ↦ assemble (l.map choiceTrees : Multiset _)) =
      (L.map (List.map choiceTrees)).sections.map fun l ↦ assemble (Multiset.ofList l) := by
    rw [List.sections_map, List.map_map, Function.comp_def]
  have h2 : (L.map (List.map choiceTrees)).map Multiset.ofList =
      List.ofFn fun i ↦ childChoices (ch i) := by
    simp only [L, List.map_ofFn, Function.comp_def, hchoices]
  have h3 (S : List (List (Option ButcherTree × Multiset ButcherTree))) :
      Multiset.ofList (S.map fun l ↦ assemble (Multiset.ofList l)) =
        (Multiset.ofList (S.map Multiset.ofList)).map assemble := by
    rw [Multiset.map_coe, List.map_map, Function.comp_def]
  rw [cuts_node, List.map_map, Function.comp_def]
  simp only [cutTrees_assemble]
  rw [h1, h3, ← Multiset.coe_sections, h2]

/-- One reordering step does not change the multiset of the rooted trees of the cuts. -/
private theorem coe_map_cutTrees_eq_of_swap {τ τ' : OrderedTree} (h : Swap τ τ') :
    Multiset.ofList (τ.cuts.map cutTrees) = Multiset.ofList (τ'.cuts.map cutTrees) := by
  induction h with
  | perm ch e =>
    have hperm := Multiset.coe_eq_coe.2 (Equiv.Perm.ofFn_comp_perm e fun i ↦ childChoices (ch i))
    simp only [Function.comp_def] at hperm
    rw [coe_map_cuts_node, coe_map_cuts_node, Function.comp_def, hperm]
  | @child m ch i τ₀ h ih =>
    have hfun : (fun j ↦ childChoices (Function.update ch i τ₀ j)) = fun j ↦ childChoices (ch j) :=
      funext fun j ↦ by
        rcases eq_or_ne j i with rfl | hj
        · simp only [Function.update_self, childChoices, ih, h.mk_eq]
        · rw [Function.update_of_ne hj]
    rw [coe_map_cuts_node, coe_map_cuts_node, hfun]

/-- **The cuts of equivalent ordered trees.** If two ordered trees have the same rooted tree,
then their cuts have the same multiset of pairs (rooted tree of the kept subtree, multiset of the
rooted trees of the removed subtrees). -/
theorem coe_map_cuts_eq_of_mk_eq {τ τ' : OrderedTree} (h : ButcherTree.mk τ = ButcherTree.mk τ') :
    Multiset.ofList (τ.cuts.map fun q ↦
        (ButcherTree.mk q.1, Multiset.ofList (q.2.map ButcherTree.mk))) =
      Multiset.ofList (τ'.cuts.map fun q ↦
        (ButcherTree.mk q.1, Multiset.ofList (q.2.map ButcherTree.mk))) := by
  have key : Multiset.ofList (τ.cuts.map cutTrees) = Multiset.ofList (τ'.cuts.map cutTrees) := by
    obtain hr := ButcherTree.mk_eq_mk_iff.1 h
    clear h
    induction hr with
    | rel _ _ h => exact coe_map_cutTrees_eq_of_swap h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  unfold cutTrees at key
  exact key

end OrderedTree

section Semiring

variable {R : Type*} [Semiring R]

/-- The **composition product** of two coefficient maps on trees, where `none` stands for the
empty tree `∅`: `(a b)(∅) = b(∅)` and `(a b)(t) = b(∅) a(t) + ∑_θ b(θ) ∏_{δ ∈ t \ θ} a(δ)`, the sum
over the cuts `(θ, t \ θ)` of the representative `ButcherTree.out t`, each product taken in the
order of the list `t \ θ`. -/
noncomputable def butcherProduct (a b : Option ButcherTree → R) : Option ButcherTree → R
  | none => b none
  | some t => b none * a (some t) +
      ((t.out.cuts).map fun q ↦
        b (some (ButcherTree.mk q.1)) * (q.2.map fun δ ↦ a (some (ButcherTree.mk δ))).prod).sum

/-- The composition product at the empty tree is `b(∅)`. -/
@[simp]
theorem butcherProduct_none (a b : Option ButcherTree → R) : butcherProduct a b none = b none := by
  rw [butcherProduct]

/-- The composition product at a tree, computed on its representative `ButcherTree.out t`. -/
theorem butcherProduct_some (a b : Option ButcherTree → R) (t : ButcherTree) :
    butcherProduct a b (some t) = b none * a (some t) +
      ((t.out.cuts).map fun q ↦ b (some (ButcherTree.mk q.1)) *
        (q.2.map fun δ ↦ a (some (ButcherTree.mk δ))).prod).sum := by
  rw [butcherProduct]

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The sum over the cuts in the composition product depends only on the multiset of the rooted
trees of the cuts. -/
private theorem sum_map_cuts_eq (a b : Option ButcherTree → R) (τ : OrderedTree) :
    ((τ.cuts).map fun q ↦
        b (some (ButcherTree.mk q.1)) * (q.2.map fun δ ↦ a (some (ButcherTree.mk δ))).prod).sum =
      ((Multiset.ofList (τ.cuts.map fun q ↦
        (ButcherTree.mk q.1, Multiset.ofList (q.2.map ButcherTree.mk)))).map
          fun p ↦ b (some p.1) * (p.2.map fun δ ↦ a (some δ)).prod).sum := by
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def,
    Multiset.prod_coe]

/-- **The composition product may be computed on any representative**: for every ordered tree
`τ`, `(a b)(τ) = b(∅) a(τ) + ∑_θ b(θ) ∏_{δ ∈ τ \ θ} a(δ)`, the sum over the cuts of `τ`. -/
theorem butcherProduct_some_mk (a b : Option ButcherTree → R) (τ : OrderedTree) :
    butcherProduct a b (some (ButcherTree.mk τ)) = b none * a (some (ButcherTree.mk τ)) +
      ((τ.cuts).map fun q ↦ b (some (ButcherTree.mk q.1)) *
        (q.2.map fun δ ↦ a (some (ButcherTree.mk δ))).prod).sum := by
  rw [butcherProduct_some, sum_map_cuts_eq, sum_map_cuts_eq,
    OrderedTree.coe_map_cuts_eq_of_mk_eq (ButcherTree.mk_out (ButcherTree.mk τ))]

end CommSemiring

end TauCeti
