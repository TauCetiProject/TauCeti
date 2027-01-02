/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Basic
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Data.List.Sections

/-!
# Ordered subtrees and the composition product of B-series coefficients

For an ordered tree `τ`, `TauCeti.OrderedTree.cuts τ` lists the pairs `(θ, τ \ θ)` with `θ` a
subtree of `τ` that contains the root and `τ \ θ` the list of the subtrees removed from `τ` to
obtain `θ`: for each child of the root, either the whole child is removed, or a subtree of it
containing its root is kept. These are the ordered subtrees of Hairer, Lubich and Wanner, without
the empty one.

For coefficient maps `a b : Option ButcherTree → R` with additive and multiplicative monoids on `R`,
where `none` stands for the empty tree `∅`, the composition product is

`(a b)(∅) = b(∅)`, `(a b)(t) = b(∅) a(t) + ∑_θ b(θ) ∏_{δ ∈ t \ θ} a(δ)`,

computed on the representative `ButcherTree.out t`. Reordering children permutes the cuts and
the removed subtrees, so when both monoids are commutative the product may be computed
on any representative.

Sums over the cuts of a tree with root children `t₁, …, t_m` factor over the children, when the
summand is multiplicative over the removed subtrees and over the children of the root of the kept
subtree.

## Main definitions

* `TauCeti.OrderedTree.cuts`: the ordered subtrees containing the root, with the removed forests;
  `TauCeti.OrderedTree.cuts_node` is its defining equation.
* `TauCeti.butcherProduct`: the composition product of two coefficient maps, with its values
  `TauCeti.butcherProduct_none` and `TauCeti.butcherProduct_some`.

## Main results

* `TauCeti.OrderedTree.coe_map_cuts_eq_of_mk_eq`: equivalent ordered trees have the same multiset
  of cuts, up to equivalence of the kept subtree and of each removed subtree.
* `TauCeti.OrderedTree.sum_map_cuts_node`: a multiplicative sum over the cuts of `node m ch` is the
  product over the children `ch i` of the sums over the two kinds of choices, removing `ch i` or
  keeping one of its cuts.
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

/-- The only cut of a single vertex keeps it and removes nothing. -/
@[simp]
theorem cuts_node_zero (ch : Fin 0 → OrderedTree) : (node 0 ch).cuts = [(node 0 ch, [])] := by
  rw [cuts_node, List.ofFn_zero]
  simp only [List.sections, List.map_cons, List.map_nil, List.filterMap_nil, List.length_nil,
    List.flatten_nil]
  exact congrArg (fun f ↦ [(node 0 f, [])]) (Subsingleton.elim _ _)

/-- A cut chooses for each child either its removal or a cut retaining its root.
The retained trees become the new children and the removed forests are concatenated. -/
theorem mem_cuts_node_iff {m : ℕ} {ch : Fin m → OrderedTree} {q : OrderedTree × List OrderedTree} :
    q ∈ (node m ch).cuts ↔
      ∃ l : List (Option OrderedTree × List OrderedTree),
        List.Forall₂ (fun o c ↦ o = (none, [c]) ∨
          ∃ p ∈ cuts c, (some p.1, p.2) = o) l (List.ofFn ch) ∧
        (node (l.filterMap Prod.fst).length (l.filterMap Prod.fst).get,
          (l.map Prod.snd).flatten) = q := by
  let choices (c : OrderedTree) := (none, [c]) :: (cuts c).map fun p ↦ (some p.1, p.2)
  rw [cuts_node, List.mem_map, ← Function.comp_def (f := choices) (g := ch),
    ← List.map_ofFn]
  simp only [List.mem_sections, List.forall₂_map_right_iff, choices, List.mem_cons, List.mem_map]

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
  · simpa only [cutTrees, assemble, choiceTrees, Multiset.join, List.map_flatten,
      Multiset.map_coe, List.map_map, Function.comp_def] using
      (Multiset.coe_join ((l.map Prod.snd).map (List.map ButcherTree.mk))).symm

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
    have hc : childChoices τ₀ = childChoices (ch i) := by
      simp only [childChoices, ih, h.mk_eq]
    have hfun : (fun j ↦ childChoices (Function.update ch i τ₀ j)) =
        fun j ↦ childChoices (ch j) := by
      simp only [Function.apply_update (fun _ ↦ childChoices), hc, Function.update_eq_self]
    rw [coe_map_cuts_node, coe_map_cuts_node, hfun]

/-- **The cuts of equivalent ordered trees.** If two ordered trees have the same rooted tree,
then their cuts have the same multiset of pairs (rooted tree of the kept subtree, multiset of the
rooted trees of the removed subtrees). -/
theorem coe_map_cuts_eq_of_mk_eq {τ τ' : OrderedTree} (h : ButcherTree.mk τ = ButcherTree.mk τ') :
    Multiset.ofList (τ.cuts.map fun q ↦
        (ButcherTree.mk q.1, Multiset.ofList (q.2.map ButcherTree.mk))) =
      Multiset.ofList (τ'.cuts.map fun q ↦
        (ButcherTree.mk q.1, Multiset.ofList (q.2.map ButcherTree.mk))) := by
  let g (t : OrderedTree) := Multiset.ofList (t.cuts.map cutTrees)
  have H := ButcherTree.apply_out_mk_of_swap g (fun _ _ ↦ coe_map_cutTrees_eq_of_swap)
  have hg : g τ = g τ' := by rw [← H τ, ← H τ', h]
  unfold g cutTrees at hg
  exact hg

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Sums over cuts factor over the children of the root.** Let `F` be multiplicative over the
children of the root, `F [t₁, …, t_n] = ∏ₖ g(tₖ)`. Then the sum of `F(θ) ∏_{δ ∈ τ \ θ} a(δ)` over
the cuts `(θ, τ \ θ)` of `τ = [t₁, …, t_m]` is the product over the children `tᵢ` of
`a(tᵢ) + ∑_θ g(θ) ∏_{δ ∈ tᵢ \ θ} a(δ)`, the sum over the cuts of `tᵢ`. -/
theorem sum_map_cuts_node {F g : OrderedTree → R} (a : OrderedTree → R)
    (hF : ∀ n (c : Fin n → OrderedTree), F (node n c) = ∏ k, g (c k))
    (m : ℕ) (ch : Fin m → OrderedTree) :
    ((node m ch).cuts.map fun q ↦ F q.1 * (q.2.map a).prod).sum =
      ∏ i, (a (ch i) + ((ch i).cuts.map fun q ↦ g q.1 * (q.2.map a).prod).sum) := by
  -- the factor contributed by the choice `o` for one child
  let w (o : Option OrderedTree × List OrderedTree) : R := o.1.elim 1 g * (o.2.map a).prod
  have hw (l : List (Option OrderedTree × List OrderedTree)) :
      F (node (l.filterMap Prod.fst).length fun i ↦ (l.filterMap Prod.fst).get i) *
        ((l.map Prod.snd).flatten.map a).prod = (l.map w).prod := by
    simp only [hF, List.get_eq_getElem, Fin.prod_univ_fun_getElem]
    induction l with
    | nil => simp
    | cons o l ih =>
      obtain ⟨_ | θ, δ⟩ := o
      · simp only [List.filterMap_cons, List.map_cons, List.flatten_cons, List.map_append,
          List.prod_append, List.prod_cons, ← ih, w, Option.elim_none, one_mul]
        exact mul_left_comm _ _ _
      · simp only [List.filterMap_cons, List.map_cons, List.flatten_cons, List.map_append,
          List.prod_append, List.prod_cons, ← ih, w, Option.elim_some]
        exact mul_mul_mul_comm _ _ _ _
  -- the sum over the sections is the product of the sums over the choices
  have hsections (L : List (List (Option OrderedTree × List OrderedTree))) :
      (L.sections.map fun l ↦ (l.map w).prod).sum = (L.map fun l ↦ (l.map w).sum).prod := by
    have h := Multiset.prod_map_sum
      (s := Multiset.ofList ((L.map (List.map w)).map Multiset.ofList))
    rw [Multiset.coe_sections, List.sections_map] at h
    simpa [Function.comp_def] using h.symm
  simp only [cuts_node, List.map_map, Function.comp_def, hw, hsections, List.map_ofFn,
    List.prod_ofFn, List.map_cons, List.sum_cons]
  simp [w]

end CommSemiring

end OrderedTree

section Monoid

variable {R : Type*} [AddMonoid R] [Monoid R]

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

end Monoid

section CommMonoid

variable {R : Type*} [AddCommMonoid R] [CommMonoid R]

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

end CommMonoid

end TauCeti
