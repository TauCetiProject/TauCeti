/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Option
public import TauCeti.Combinatorics.DepthFirstForest.Basic
public import TauCeti.Combinatorics.Digraph.Arborescence
import Mathlib.Data.Fintype.BigOperators

/-!
# Rooted forests as parent functions

A rooted forest on a vertex type `V` is recorded by its parent function `p : V → Option V`: the
vertices with `p v = none` are the roots, `p v = some u` says that `u` is the parent of `v`, and
following parents from any vertex reaches a root. Adjoining `none` as one further vertex above the
roots turns such a function into an arborescence of `Option V` converging to `none`, and this is
how the notion is defined, in terms of `TauCeti.IsArborescence`. The roots are part of the data,
so an unrooted tree on `n` vertices underlies `n` different rooted forests with one root.

The number of children of `v` counts the vertices with parent `v`; it is not the degree of `v` in
the underlying graph. The enumeration of rooted forests by their roots and numbers of children is
in `TauCeti.Combinatorics.Enumerative.RootedForest.Polynomial`. Rooted spanning forests of a graph,
as sets of edges, are `SimpleGraph.rootedForests`; the two descriptions are matched in
`TauCeti.Combinatorics.Enumerative.RootedForest.EdgeSet`.

## Main definitions

* `TauCeti.IsRootedForest p`: the parent function `p` is a rooted forest.
* `TauCeti.rootSet p`: the set of vertices without a parent.
* `TauCeti.numChildren p v`: the number of vertices whose parent is `v`.

## Main results

* `TauCeti.isRootedForest_iff_wellFounded`: a parent function is a rooted forest exactly when the
  relation "`u` is the parent of `v`" is well-founded.
* `TauCeti.sum_numChildren_add_card_rootSet`: the numbers of children of the vertices, together
  with the number of roots, sum to the number of vertices, for every function `V → Option V`.
* `TauCeti.prod_elim_eq_pow_card_rootSet_mul_prod_pow_numChildren`: the product over the vertices
  of the weight of the parent, with weight `y` for the missing parent of a root, is
  `y ^ #roots * ∏ v, x v ^ #children v`.
* `TauCeti.IsRootedForest.existsUnique_root`: in a rooted forest every vertex descends from exactly
  one root.
* `TauCeti.isRootedForest_arrowCongr_iff`, `TauCeti.rootSet_arrowCongr`,
  `TauCeti.numChildren_arrowCongr`: relabelling the vertices along an equivalence carries rooted
  forests to rooted forests, with their roots and numbers of children.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999, §5.3,
  p. 23 and p. 29, where a rooted forest is called a planted forest.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0),
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, files `EnumerativeCombinatorics/Definitions.lean`,
  `EnumerativeCombinatorics/Tree/PlantedForest.lean` and
  `EnumerativeCombinatorics/Tree/PlantedForestDegree.lean`: the sources of the roots, the numbers
  of children, their sum, the existence of a root, the product over the vertices and the relabelling
  along an equivalence (`PlantedForest.congr`), there for a structure `PlantedForest` bundling the
  parent function.
-/

public section

open Finset

namespace TauCeti

variable {V W : Type*} {p : V → Option V}

/-! ### Rooted forests -/

/-- The parent function `p : V → Option V`, with value `none` at the roots, is a rooted forest:
following parents from any vertex reaches a root. Equivalently, the extension `o ↦ o.bind p` of `p`
to `Option V` is an arborescence converging to `none`, a vertex adjoined above all the roots. -/
def IsRootedForest (p : V → Option V) : Prop :=
  IsArborescence none fun o ↦ o.bind p

/-- The definition of a rooted forest, by the arborescence on `Option V`. -/
theorem isRootedForest_def : IsRootedForest p ↔ IsArborescence none fun o ↦ o.bind p :=
  Iff.rfl

/-- A parent function is a rooted forest exactly when iterating it from any vertex reaches
`none`. -/
theorem isRootedForest_iff_exists_iterate :
    IsRootedForest p ↔ ∀ v, ∃ k : ℕ, (fun o : Option V ↦ o.bind p)^[k] (some v) = none := by
  rw [isRootedForest_def, isArborescence_def, Option.forall]
  simp only [Option.bind_none, true_and, and_iff_right_iff_imp]
  exact fun _ ↦ ⟨0, by simp⟩

/-- A parent function is a rooted forest exactly when the relation "`u` is the parent of `v`" is
well-founded. This is the form in which rooted forests support induction from the roots. -/
theorem isRootedForest_iff_wellFounded :
    IsRootedForest p ↔ WellFounded fun u v ↦ p v = some u := by
  rw [isRootedForest_iff_exists_iterate]
  refine ⟨fun h ↦ ⟨fun v ↦ ?_⟩, fun h v ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h v
    induction k generalizing v with
    | zero => simp at hk
    | succ k ih =>
      refine ⟨v, fun u hu ↦ ih u ?_⟩
      simpa [Function.iterate_succ_apply, hu] using hk
  · induction v using h.induction with
    | _ v ih =>
      cases hv : p v with
      | none => exact ⟨1, by simp [hv]⟩
      | some u =>
        obtain ⟨k, hk⟩ := ih u hv
        exact ⟨k + 1, by simpa [Function.iterate_succ_apply, hv] using hk⟩

/-- The parent function without parents, in which every vertex is a root, is a rooted forest. -/
@[simp]
theorem isRootedForest_const_none : IsRootedForest fun _ : V ↦ (none : Option V) :=
  isRootedForest_iff_exists_iterate.2 fun _ ↦ ⟨1, by simp⟩

/-- No vertex of a rooted forest is its own parent. -/
theorem IsRootedForest.some_ne_apply (hp : IsRootedForest p) (v : V) : some v ≠ p v :=
  (isRootedForest_def.1 hp).ne_apply (Option.some_ne_none v)

/-- A parent function `q` is a rooted forest if some map `f` to the vertices of a rooted forest `p`
sends the parent of `w` under `q`, whenever there is one, to the parent of `f w` under `p`. In
particular rooted forests restrict to subsets and are carried along bijections. -/
theorem IsRootedForest.of_forall_apply_eq_some (hp : IsRootedForest p) {q : W → Option W}
    (f : W → V) (h : ∀ w w', q w = some w' → p (f w) = some (f w')) : IsRootedForest q :=
  isRootedForest_iff_wellFounded.2 <|
    Subrelation.wf (fun {w' w} hw ↦ h w w' hw) (InvImage.wf f (isRootedForest_iff_wellFounded.1 hp))

/-- Relabelling the vertices along an equivalence `e : V ≃ W` turns rooted forests on `V` into
rooted forests on `W`. The relabelled parent function sends `e v` to the image of the parent of
`v`. -/
@[simp]
theorem isRootedForest_arrowCongr_iff (p : V → Option V) (e : V ≃ W) :
    IsRootedForest (e.arrowCongr e.optionCongr p) ↔ IsRootedForest p :=
  ⟨fun h ↦ h.of_forall_apply_eq_some e fun v v' hv ↦ by simp [hv],
    fun h ↦ h.of_forall_apply_eq_some e.symm fun w w' hw ↦ by
      simpa [Option.map_eq_some_iff, ← e.eq_symm_apply] using hw⟩

/-- Being a rooted forest on a finite vertex type is decidable. -/
instance [Fintype V] [DecidableEq V] : DecidablePred (IsRootedForest (V := V)) := fun _ ↦
  decidable_of_iff _ isRootedForest_def.symm

/-! ### Roots and numbers of children -/

section Fintype

variable [Fintype V]

/-- The roots of a parent function: the vertices without a parent. -/
def rootSet (p : V → Option V) : Finset V :=
  {v | p v = none}

/-- A vertex is a root exactly when it has no parent. -/
@[simp]
theorem mem_rootSet {v : V} : v ∈ rootSet p ↔ p v = none := by
  simp [rootSet]

/-- Every vertex is a root exactly when the parent function is constant with value `none`. -/
@[simp]
theorem rootSet_eq_univ_iff : rootSet p = univ ↔ p = fun _ ↦ none := by
  simp [eq_univ_iff_forall, funext_iff]

/-- Relabelling the vertices along an equivalence relabels the roots. -/
@[simp]
theorem rootSet_arrowCongr [Fintype W] (p : V → Option V) (e : V ≃ W) :
    rootSet (e.arrowCongr e.optionCongr p) = (rootSet p).map e.toEmbedding := by
  ext w
  simp [mem_map_equiv]

variable [DecidableEq V]

/-- The number of children of `v`: the number of vertices whose parent is `v`. -/
def numChildren (p : V → Option V) (v : V) : ℕ :=
  #{u | p u = some v}

/-- The definition of the number of children. -/
theorem numChildren_def (p : V → Option V) (v : V) : numChildren p v = #{u | p u = some v} :=
  (rfl)

/-- Without parents there are no children. -/
@[simp]
theorem numChildren_const_none (v : V) : numChildren (fun _ : V ↦ none) v = 0 := by
  simp [numChildren_def]

/-- Relabelling the vertices along an equivalence keeps the numbers of children. -/
@[simp]
theorem numChildren_arrowCongr [Fintype W] [DecidableEq W] (p : V → Option V) (e : V ≃ W)
    (w : W) : numChildren (e.arrowCongr e.optionCongr p) w = numChildren p (e.symm w) := by
  simp only [numChildren_def]
  exact card_equiv e.symm fun u ↦ by simp [Option.map_eq_some_iff, ← e.eq_symm_apply]

/-- **Roots and children.** Every vertex is a root or a child of exactly one vertex, so the numbers
of children and the number of roots sum to the number of vertices. This holds for every function
`p : V → Option V`, rooted forest or not. -/
theorem sum_numChildren_add_card_rootSet (p : V → Option V) :
    ∑ v, numChildren p v + #(rootSet p) = Fintype.card V := by
  have h := card_eq_sum_card_fiberwise (f := p) (s := univ) (t := univ) (by simp [Set.MapsTo])
  rw [card_univ, Fintype.sum_option] at h
  rw [h, add_comm]
  simp only [numChildren_def, rootSet]

/-- The product over the vertices `v` of the weight `x u` of the parent `u` of `v`, or of `y` if `v`
is a root, is `y ^ #roots * ∏ v, x v ^ #children v`. For `y = 1` it is the monomial
`∏ v, x v ^ #children v`. -/
theorem prod_elim_eq_pow_card_rootSet_mul_prod_pow_numChildren {M : Type*} [CommMonoid M]
    (p : V → Option V) (y : M) (x : V → M) :
    ∏ v, (p v).elim y x = y ^ #(rootSet p) * ∏ v, x v ^ numChildren p v := by
  rw [← prod_fiberwise' univ p fun o ↦ o.elim y x, Fintype.prod_option]
  simp only [prod_const, Option.elim_none, Option.elim_some, numChildren_def, rootSet]

omit [DecidableEq V] in
/-- **Unique roots.** In a rooted forest every vertex descends from exactly one root: exactly one of
its ancestors, in the sense of `TauCeti.IsAncestor`, is a root. -/
theorem IsRootedForest.existsUnique_root (hp : IsRootedForest p) (v : V) :
    ∃! r, r ∈ rootSet p ∧ IsAncestor p r v := by
  simp only [mem_rootSet]
  refine existsUnique_of_exists_of_unique ?_ fun r s ⟨hr, hvr⟩ ⟨hs, hvs⟩ ↦ ?_
  · induction v using (isRootedForest_iff_wellFounded.1 hp).induction with
    | _ v ih =>
      cases hv : p v with
      | none => exact ⟨v, hv, .rfl⟩
      | some u =>
        obtain ⟨r, hr, hur⟩ := ih u hv
        exact ⟨r, hr, hur.tail hv⟩
  · -- Follow parents from `v`: one root is reached from the other, and a root has no parent.
    rw [isAncestor_def, ← Relation.reflTransGen_swap] at hvr hvs
    obtain h | h := Relation.ReflTransGen.total_of_right_unique
      (fun a b c hb hc ↦ Option.some.inj (hb.symm.trans hc)) hvr hvs
    exacts [((Relation.reflTransGen_iff_eq (by simp [Function.swap, hr])).1 h).symm,
      (Relation.reflTransGen_iff_eq (by simp [Function.swap, hs])).1 h]

omit [DecidableEq V] in
/-- A rooted forest on a nonempty vertex type has a root. -/
theorem IsRootedForest.rootSet_nonempty [Nonempty V] (hp : IsRootedForest p) :
    (rootSet p).Nonempty :=
  let ⟨r, hr, _⟩ := (hp.existsUnique_root (Classical.arbitrary V)).exists
  ⟨r, hr⟩

end Fintype

end TauCeti
