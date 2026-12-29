/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Definability.Basic
public import TauCeti.ModelTheory.SetTheory.Pair
public import TauCeti.SetTheory.ZFC.Basic

/-!
# Closure of a transitive model of ZF under definable operations

Let `M` be a transitive set satisfying ZF, with the inherited membership. A set of tuples of
elements of `M` is *definable over `M`* when it is `Set.Definable` in the language of set theory
with parameters from `M`: membership in it is expressed by a first-order formula interpreted in
`M`, with some elements of `M` as parameters. This file shows that `M` is closed under the
constructions whose description is definable over `M`:

* the separation `z.sep p` of an element `z ∈ M` by a predicate `p` definable over `M`, by the
  Separation schema;
* the range of a function `F` on an element `x ∈ M` when `F` maps the elements of `x` into `M` and
  its graph is definable over `M`, by the Replacement schema;
* unions, unordered pairs, singletons, binary unions and intersections, insertion and Kuratowski
  ordered pairs, and hence finite sets of elements of `M`;
* the operation `C ↦ {⟨c, o⟩ | c ∈ C}` for a fixed `o ∈ M`, whose graph is definable over `M`;
* the subsets in `M` of an element of `M`, by the Power Set Axiom, and products;
* the operation `C ↦ {x ∈ M | ∃ c ∈ C, x ⊆ c}`, whose graph is definable over `M`.

Closure under separation, unions, unordered pairs and Kuratowski ordered pairs needs only the
Separation schema, with Union or Pairing; it is proved under these hypotheses first.

The atomic definable sets are those given by membership, by inclusion, by the equations
`z = {x, y}`, `z = x ∪ y`, `z = insert x y`, `z = ⟨x, y⟩` and `w = ⟨x, ⟨y, z⟩⟩` and by the
conditions `⟨x, y⟩ ∈ r` and `⟨x, ⟨y, z⟩⟩ ∈ r`; all but membership are definable over a transitive
set because their formulas are absolute for it. Further definable sets are built from these with
Mathlib's closure lemmas for `Set.Definable` and the quantifier lemmas of
`TauCeti.ModelTheory.Definability.Basic`.

These closure properties are how a construction carried out in the universe of sets is shown to
stay inside a ground model: its description is definable over the model, so the model contains
its result.

## Main declarations

* `ZFSet.definable_mem`, `ZFSet.IsTransitive.definable_subset`,
  `ZFSet.IsTransitive.definable_eq_insert_singleton`, `ZFSet.IsTransitive.definable_eq_union`,
  `ZFSet.IsTransitive.definable_eq_insert`, `ZFSet.IsTransitive.definable_eq_pair`,
  `ZFSet.IsTransitive.definable_pair_mem`,
  `ZFSet.IsTransitive.definable_eq_pair_pair`, `ZFSet.IsTransitive.definable_pair_pair_mem`: the
  atomic definable sets.
* `ZFSet.definable_mem_const`: membership in a fixed element of `M` is definable.
* `ZFSet.IsTransitive.definable_eq_pair_const`: the graph of `x ↦ ⟨x, o⟩` is definable.
* `ZFSet.IsTransitive.definable_pair_mem_const`: the condition `⟨x, y⟩ ∈ S` for a fixed `S ∈ M`
  is definable.
* `ZFSet.IsTransitive.definable_exists_mem`: quantifiers bounded by an element of `M` preserve
  definability over `M`.
* `ZFSet.IsTransitive.definable_exists_pair_mem_and_pair_mem`: the condition that `⟨s, b⟩ ∈ R` for
  some `⟨s, q⟩ ∈ r` with `q ∈ x` is definable over `M`.
* `ZFSet.IsTransitive.sep_mem_of_definable`: closure under definable separation.
* `ZFSet.IsTransitive.sep_mem_of_definable_of_separation`,
  `ZFSet.IsTransitive.sUnion_mem_of_union`, `ZFSet.IsTransitive.insert_singleton_mem_of_pairing`,
  `ZFSet.IsTransitive.pair_mem_of_pairing`: the same closure properties of a transitive set
  satisfying only Separation, with Union or Pairing.
* `ZFSet.IsTransitive.range_mem_of_definable`: closure under the range of a definable function.
* `ZFSet.IsTransitive.sUnion_mem`, `ZFSet.IsTransitive.pair_mem`: closure under unions and
  Kuratowski ordered pairs, with `ZFSet.IsTransitive.empty_mem`, `ZFSet.IsTransitive.insert_mem`,
  `ZFSet.IsTransitive.singleton_mem`, `ZFSet.IsTransitive.union_mem` and
  `ZFSet.IsTransitive.inter_mem`.
* `ZFSet.IsTransitive.mem_of_subset_of_finite`: a finite set of elements of `M` belongs to `M`.
* `ZFSet.IsTransitive.range_pair_const_mem`, `ZFSet.IsTransitive.definable_eq_range_pair_const`:
  closure under `C ↦ {⟨c, o⟩ | c ∈ C}`, whose graph is definable.
* `ZFSet.IsTransitive.inter_powerset_mem`, `ZFSet.IsTransitive.prod_mem`: closure under the
  subsets in `M` of a set, and under products.
* `ZFSet.IsTransitive.sep_exists_subset_mem`, `ZFSet.IsTransitive.definable_eq_sep_exists_subset`:
  closure under `C ↦ {x ∈ M | ∃ c ∈ C, x ⊆ c}`, whose graph is definable.

## References

* Kenneth Kunen, *Set Theory*, Studies in Logic 34, College Publications (2011), Chapter II.2
  (relativization and closure of transitive models under definable operations).
-/

public section

universe u

open FirstOrder Language Structure

namespace ZFSet

variable {M : ZFSet.{u}} {α : Type*}

/-! ### Atomic definable sets -/

/-- Membership between two entries of a tuple of elements of a set `M` is definable over `M`. -/
theorem definable_mem (A : Set M) (i j : α) :
    A.Definable Language.set {v : α → M | (v i : ZFSet.{u}) ∈ (v j : ZFSet.{u})} := by
  refine (Set.empty_definable_iff.2 ⟨mem.formula₂ (var i) (var j), ?_⟩).mono (Set.empty_subset A)
  ext v
  simp

/-- Membership of an entry of a tuple of elements of a set `M` in a fixed element `S` of `M` is
definable over `M`, with `S` as a parameter. -/
theorem definable_mem_const {S : ZFSet.{u}} (hS : S ∈ M) (i : α) :
    (Set.univ : Set M).Definable Language.set {v : α → M | (v i : ZFSet.{u}) ∈ S} :=
  Set.Definable.ofPred_const (L := Language.set) (p := fun (v : α → M) (R : M) ↦
    (v i : ZFSet.{u}) ∈ (R : ZFSet.{u})) (definable_mem _ _ _) (Set.mem_univ ⟨S, hS⟩)

/-- In a transitive set `M`, the equation `z = ⟨x, y⟩` between entries of a tuple of elements of
`M` is definable over `M`. -/
theorem IsTransitive.definable_eq_pair (hM : M.IsTransitive) (A : Set M) (i j k : α) :
    A.Definable Language.set
      {v : α → M | (v k : ZFSet.{u}) = pair (v i : ZFSet.{u}) (v j : ZFSet.{u})} := by
  refine (Set.empty_definable_iff.2 ⟨set.pairFormula.relabel ![i, j, k], ?_⟩).mono
    (Set.empty_subset A)
  ext v
  simp [Formula.realize_relabel, hM.realize_pairFormula]

/-- In a transitive set `M`, the equation `z = {x, y}` between entries of a tuple of elements of
`M` is definable over `M`. -/
theorem IsTransitive.definable_eq_insert_singleton (hM : M.IsTransitive) (A : Set M) (i j k : α) :
    A.Definable Language.set
      {v : α → M | (v k : ZFSet.{u}) = {(v i : ZFSet.{u}), (v j : ZFSet.{u})}} := by
  refine (Set.empty_definable_iff.2 ⟨set.upairFormula.relabel ![i, j, k], ?_⟩).mono
    (Set.empty_subset A)
  ext v
  simp [Formula.realize_relabel, hM.realize_upairFormula]

/-- In a transitive set `M`, the equation `z = x ∪ y` between entries of a tuple of elements of
`M` is definable over `M`: the elements of `z` all belong to `M`. -/
theorem IsTransitive.definable_eq_union (hM : M.IsTransitive) (A : Set M) (i j k : α) :
    A.Definable Language.set
      {v : α → M | (v k : ZFSet.{u}) = (v i : ZFSet.{u}) ∪ (v j : ZFSet.{u})} := by
  convert Set.Definable.ofPred_forall (L := Language.set) (p := fun (v : α → M) (t : M) ↦
    (t : ZFSet.{u}) ∈ (v k : ZFSet.{u}) ↔
      (t : ZFSet.{u}) ∈ (v i : ZFSet.{u}) ∨ (t : ZFSet.{u}) ∈ (v j : ZFSet.{u}))
    ((definable_mem A _ _).ofPred_iff ((definable_mem A _ _).union (definable_mem A _ _)))
    using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [hM.coe_eq_iff_forall_mem (v k) fun t ht ↦
    (mem_union.1 ht).elim (fun h ↦ hM.mem_trans h (v i).prop) fun h ↦ hM.mem_trans h (v j).prop]
  simp only [mem_union]

/-- In a transitive set `M`, the equation `z = insert x y` between entries of a tuple of elements
of `M` is definable over `M`: the elements of `z` all belong to `M`. -/
theorem IsTransitive.definable_eq_insert (hM : M.IsTransitive) (A : Set M) (i j k : α) :
    A.Definable Language.set
      {v : α → M | (v k : ZFSet.{u}) = insert (v i : ZFSet.{u}) (v j : ZFSet.{u})} := by
  convert Set.Definable.ofPred_forall (L := Language.set) (p := fun (v : α → M) (t : M) ↦
    (t : ZFSet.{u}) ∈ (v k : ZFSet.{u}) ↔ t = v i ∨ (t : ZFSet.{u}) ∈ (v j : ZFSet.{u}))
    ((definable_mem A _ _).ofPred_iff
      (((Set.DefinableFun.proj Language.set (i := Sum.inr ())).ofPred_eq
        (Set.DefinableFun.proj Language.set (i := Sum.inl i))).union (definable_mem A _ _)))
    using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [hM.coe_eq_iff_forall_mem (v k) fun t ht ↦
    (mem_insert_iff.1 ht).elim (fun h ↦ h ▸ (v i).prop) fun h ↦ hM.mem_trans h (v j).prop]
  simp only [mem_insert_iff, Subtype.coe_inj]

/-- In a transitive set `M`, the condition `⟨x, y⟩ ∈ r` between entries of a tuple of elements of
`M` is definable over `M`. -/
theorem IsTransitive.definable_pair_mem (hM : M.IsTransitive) (A : Set M) (i j k : α) :
    A.Definable Language.set
      {v : α → M | pair (v i : ZFSet.{u}) (v j : ZFSet.{u}) ∈ (v k : ZFSet.{u})} := by
  refine (Set.empty_definable_iff.2 ⟨set.pairMemFormula.relabel ![i, j, k], ?_⟩).mono
    (Set.empty_subset A)
  ext v
  simp [Formula.realize_relabel, hM.realize_pairMemFormula]

/-- In a transitive set `M`, the condition `⟨x, y⟩ ∈ S` between entries of a tuple of elements of
`M`, for a fixed element `S` of `M`, is definable over `M`, with `S` as a parameter. -/
theorem IsTransitive.definable_pair_mem_const (hM : M.IsTransitive) {S : ZFSet.{u}} (hS : S ∈ M)
    (i j : α) : (Set.univ : Set M).Definable Language.set
      {v : α → M | pair (v i : ZFSet.{u}) (v j : ZFSet.{u}) ∈ S} :=
  Set.Definable.ofPred_const (L := Language.set) (p := fun (v : α → M) (R : M) ↦
    pair (v i : ZFSet.{u}) (v j : ZFSet.{u}) ∈ (R : ZFSet.{u}))
    (hM.definable_pair_mem _ _ _ _) (Set.mem_univ ⟨S, hS⟩)

/-- In a transitive set `M`, inclusion `x ⊆ y` between entries of a tuple of elements of `M` is
definable over `M`: the elements of `x` all belong to `M`. -/
theorem IsTransitive.definable_subset (hM : M.IsTransitive) (A : Set M) (i j : α) :
    A.Definable Language.set {v : α → M | (v i : ZFSet.{u}) ⊆ (v j : ZFSet.{u})} := by
  convert Set.Definable.ofPred_forall (L := Language.set) (p := fun (v : α → M) (t : M) ↦
    (t : ZFSet.{u}) ∈ (v i : ZFSet.{u}) → (t : ZFSet.{u}) ∈ (v j : ZFSet.{u}))
    ((definable_mem A _ _).ofPred_imp (definable_mem A _ _)) using 1
  ext v
  simp only [Set.mem_ofPred_eq, Subtype.forall,
    hM.forall_mem_imp_iff_forall_mem (v i).prop, ← subset_def]

/-- In a transitive set `M`, the condition `⟨x, ⟨y, z⟩⟩ ∈ r` between entries of a tuple of
elements of `M` is definable over `M`. -/
theorem IsTransitive.definable_pair_pair_mem (hM : M.IsTransitive) (A : Set M) (i j k l : α) :
    A.Definable Language.set {v : α → M |
      pair (v i : ZFSet.{u}) (pair (v j : ZFSet.{u}) (v k : ZFSet.{u})) ∈ (v l : ZFSet.{u})} := by
  -- The inner pair is an element of `M`, by transitivity, and is named by a quantifier.
  convert Set.Definable.ofPred_exists (L := Language.set) (p := fun (v : α → M) (s : M) ↦
    (s : ZFSet.{u}) = pair (v j : ZFSet.{u}) (v k) ∧ pair (v i : ZFSet.{u}) s ∈ (v l : ZFSet.{u}))
    ((hM.definable_eq_pair A _ _ _).inter (hM.definable_pair_mem A _ _ _)) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨⟨_, hM.mem_of_pair_mem_right (hM.mem_trans h (v l).prop)⟩, rfl, h⟩, ?_⟩
  rintro ⟨s, hs, h⟩
  rwa [hs] at h

/-- In a transitive set `M`, the equation `w = ⟨x, ⟨y, z⟩⟩` between entries of a tuple of elements
of `M` is definable over `M`. -/
theorem IsTransitive.definable_eq_pair_pair (hM : M.IsTransitive) (A : Set M) (i j k l : α) :
    A.Definable Language.set {v : α → M |
      (v l : ZFSet.{u}) = pair (v i : ZFSet.{u}) (pair (v j : ZFSet.{u}) (v k : ZFSet.{u}))} := by
  -- The inner pair is an element of `M`, by transitivity, and is named by a quantifier.
  convert Set.Definable.ofPred_exists (L := Language.set) (p := fun (v : α → M) (s : M) ↦
    (s : ZFSet.{u}) = pair (v j : ZFSet.{u}) (v k) ∧ (v l : ZFSet.{u}) = pair (v i : ZFSet.{u}) s)
    ((hM.definable_eq_pair A _ _ _).inter (hM.definable_eq_pair A _ _ _)) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨⟨_, hM.mem_of_pair_mem_right (h ▸ (v l).prop)⟩, rfl, h⟩, ?_⟩
  rintro ⟨s, hs, h⟩
  rwa [hs] at h

/-- In a transitive set `M`, the graph of pairing with a fixed element `o` of `M` on the right,
`x ↦ ⟨x, o⟩`, is definable over `M`. -/
theorem IsTransitive.definable_eq_pair_const (hM : M.IsTransitive) {o : ZFSet.{u}} (ho : o ∈ M) :
    (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | (v 1 : ZFSet.{u}) = pair (v 0) o} :=
  Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 2 → M) (O : M) ↦
    (v 1 : ZFSet.{u}) = pair (v 0) O) (hM.definable_eq_pair Set.univ _ _ _) (Set.mem_univ ⟨o, ho⟩)

/-! ### Bounded quantifiers -/

/-- In a transitive set `M`, an existential quantifier bounded by an element `X` of `M` preserves
definability over `M`: if `p v z` is definable as a set of tuples indexed by `α ⊕ Unit`, with `z`
the last entry, then so is `∃ z ∈ X, p v z`. Its witnesses lie in `M` by transitivity. -/
theorem IsTransitive.definable_exists_mem (hM : M.IsTransitive) {X : ZFSet.{u}} (hX : X ∈ M)
    {p : (α → M) → ZFSet.{u} → Prop} (h : (Set.univ : Set M).Definable Language.set
      {w : α ⊕ Unit → M | p (w ∘ Sum.inl) (w (Sum.inr ()))}) :
    (Set.univ : Set M).Definable Language.set {v : α → M | ∃ z ∈ X, p v z} := by
  convert ((definable_mem_const hX (Sum.inr ())).inter h).ofPred_exists
    (p := fun v (z : M) ↦ (z : ZFSet.{u}) ∈ X ∧ p v z) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨⟨z, hM.mem_trans hz hX⟩, hz, h⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h⟩⟩

/-- In a transitive set `M`, the graph of the operation `C ↦ {x ∈ M | ∃ c ∈ C, x ⊆ c}`, which
sends a family `C` to the elements of `M` included in one of its members, is definable over `M`. -/
theorem IsTransitive.definable_eq_sep_exists_subset (hM : M.IsTransitive) :
    (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      (v 1 : ZFSet.{u}) = M.sep fun x ↦ ∃ c ∈ (v 0 : ZFSet.{u}), x ⊆ c} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M | ∀ t : M,
      (t : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ↔
        ∃ c : M, (c : ZFSet.{u}) ∈ (v 0 : ZFSet.{u}) ∧ (t : ZFSet.{u}) ⊆ (c : ZFSet.{u})} :=
    Set.Definable.ofPred_forall (L := Language.set) ((definable_mem Set.univ _ _).ofPred_iff
      (Set.Definable.ofPred_exists ((definable_mem Set.univ _ _).inter
        (hM.definable_subset Set.univ _ _))))
  convert hdef using 1
  ext v
  simp only [Set.mem_ofPred_eq, hM.coe_eq_iff_forall_mem (v 1) sep_subset, mem_sep,
    SetLike.coe_mem, true_and, Subtype.exists, exists_prop,
    hM.exists_mem_and_iff_exists_mem (v 0).prop]

/-- In a transitive set `M`, the condition that `⟨s, b⟩ ∈ R` for some pair `⟨s, q⟩ ∈ r` with
`q ∈ x`, between entries `r`, `b`, `R`, `x` of a tuple of elements of `M`, is definable over `M`:
`b` lies in the image of `x` under the composite of the converse of `r` with `R`. The quantified
sets range over all sets: the witnesses lie in `M` by transitivity. -/
theorem IsTransitive.definable_exists_pair_mem_and_pair_mem (hM : M.IsTransitive) (A : Set M)
    (i j k l : α) :
    A.Definable Language.set {v : α → M | ∃ s, ∃ q ∈ (v l : ZFSet.{u}),
      pair s q ∈ (v i : ZFSet.{u}) ∧ pair s (v j : ZFSet.{u}) ∈ (v k : ZFSet.{u})} := by
  have h := Set.Definable.ofPred_exists (L := Language.set) (p := fun (v : α → M) (s : M) ↦
    ∃ q : M, (q : ZFSet.{u}) ∈ (v l : ZFSet.{u}) ∧ pair (s : ZFSet.{u}) q ∈ (v i : ZFSet.{u}) ∧
      pair (s : ZFSet.{u}) (v j) ∈ (v k : ZFSet.{u}))
    (Set.Definable.ofPred_exists ((definable_mem A _ _).inter
      ((hM.definable_pair_mem A _ _ _).inter (hM.definable_pair_mem A _ _ _))))
  convert h using 1
  ext v
  exact ⟨fun ⟨s, q, hq, hs, hb⟩ ↦ ⟨⟨s, hM.mem_of_pair_mem_left (hM.mem_trans hb (v k).prop)⟩,
    ⟨q, hM.mem_trans hq (v l).prop⟩, hq, hs, hb⟩, fun ⟨s, q, hq, hs, hb⟩ ↦ ⟨s, q, hq, hs, hb⟩⟩

/-! ### Closure under definable operations -/

section Separation

/-! The closure properties below need only Separation, with Pairing or Union. -/

variable (hM : M.IsTransitive)
  (hsep : ∀ n (φ : Language.set.Formula (Fin n ⊕ Fin 1)), M ⊨ set.separation φ)
include hM hsep

/-- **Separation in a transitive set satisfying Separation.** The separation of an element of `M`
by a predicate definable over `M` is an element of `M`. -/
theorem IsTransitive.sep_mem_of_definable_of_separation {p : ZFSet.{u} → Prop}
    (hp : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | p (v 0)}) {z : ZFSet.{u}}
    (hz : z ∈ M) : z.sep p ∈ M := by
  obtain ⟨A, -, hA⟩ := Set.definable_iff_finitely_definable.1 hp
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hA
  convert hM.sep_mem_of_realize_separation (set.realize_separation_of_forall_fin hsep φ)
    Subtype.val hz using 1
  ext x
  simp only [mem_sep]
  refine and_congr_right fun hx ↦ ?_
  have hxM := hM.mem_trans hx hz
  simpa [hxM] using Set.ext_iff.1 hφ ![⟨x, hxM⟩]

/-- **Union in a transitive set satisfying Separation and Union.** The union of an element of `M`
is an element of `M`. -/
theorem IsTransitive.sUnion_mem_of_union (hU : M ⊨ set.union) {x : ZFSet.{u}} (hx : x ∈ M) :
    ⋃₀ x ∈ M := by
  -- The Union Axiom gives an element `A` of `M` containing the union; separate it out.
  obtain ⟨A, hA⟩ := set.realize_union.1 hU ⟨x, hx⟩
  have heq : ⋃₀ x = (A : ZFSet.{u}).sep fun t ↦ ∃ Y ∈ x, t ∈ Y := by
    ext t
    simp only [mem_sUnion, mem_sep]
    refine ⟨fun ⟨Y, hY, ht⟩ ↦ ⟨?_, Y, hY, ht⟩, fun ⟨_, h⟩ ↦ h⟩
    have hYM := hM.mem_trans hY hx
    exact hA ⟨Y, hYM⟩ ⟨t, hM.mem_trans ht hYM⟩ ht hY
  rw [heq]
  exact hM.sep_mem_of_definable_of_separation hsep
    (hM.definable_exists_mem hx (definable_mem _ _ _)) A.prop

/-- **Pairing in a transitive set satisfying Separation and Pairing.** The unordered pair of two
elements of `M` is an element of `M`. -/
theorem IsTransitive.insert_singleton_mem_of_pairing (hP : M ⊨ set.pairing) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet.{u}) ∈ M := by
  -- The Pairing Axiom gives an element `z` of `M` containing `x` and `y`; separate them out.
  obtain ⟨z, hxz, hyz⟩ := set.realize_pairing.1 hP ⟨x, hx⟩ ⟨y, hy⟩
  have heq : ({x, y} : ZFSet.{u}) = (z : ZFSet.{u}).sep fun t ↦ t = x ∨ t = y := by
    ext t
    simp only [mem_pair, mem_sep, iff_and_self]
    rintro (rfl | rfl)
    exacts [hxz, hyz]
  rw [heq]
  refine hM.sep_mem_of_definable_of_separation hsep ?_ z.prop
  have hdef (X : M) : (Set.univ : Set M).Definable Language.set
      {v : Fin 1 → M | v 0 = X} :=
    (Set.DefinableFun.proj Language.set).ofPred_eq_const (Set.mem_univ X)
  convert (hdef ⟨x, hx⟩).union (hdef ⟨y, hy⟩) using 1
  ext v
  simp [Subtype.ext_iff]

/-- In a transitive set satisfying Separation and Pairing, the Kuratowski ordered pair of two
elements of `M` is an element of `M`. -/
theorem IsTransitive.pair_mem_of_pairing (hP : M ⊨ set.pairing) {x y : ZFSet.{u}} (hx : x ∈ M)
    (hy : y ∈ M) : pair x y ∈ M :=
  hM.insert_singleton_mem_of_pairing hsep hP
    (pair_eq_singleton x ▸ hM.insert_singleton_mem_of_pairing hsep hP hx hx)
    (hM.insert_singleton_mem_of_pairing hsep hP hx hy)

end Separation

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-- **Separation in a transitive model of ZF.** The separation of an element of `M` by a predicate
definable over `M` is an element of `M`. -/
theorem IsTransitive.sep_mem_of_definable {p : ZFSet.{u} → Prop}
    (hp : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | p (v 0)}) {z : ZFSet.{u}}
    (hz : z ∈ M) : z.sep p ∈ M :=
  hM.sep_mem_of_definable_of_separation (fun _ φ ↦ set.realize_separation_of_model_zf φ) hp hz

/-- **Replacement in a transitive model of ZF.** If a function `F` maps the elements of an element
`x` of `M` into `M`, and its graph is definable over `M`, then the range of `F` on `x` is an
element of `M`. -/
theorem IsTransitive.range_mem_of_definable {F : ZFSet.{u} → ZFSet.{u}}
    (hF : (Set.univ : Set M).Definable Language.set
      {v : Fin 2 → M | (v 1 : ZFSet.{u}) = F (v 0)}) {x : ZFSet.{u}} (hx : x ∈ M)
    (hFx : ∀ z ∈ x, F z ∈ M) : (range fun z : x ↦ F z) ∈ M := by
  -- Replacement collects the values of `F` on `x` into an element `B` of `M`.
  obtain ⟨A, -, hA⟩ := Set.definable_iff_finitely_definable.1 hF
  obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hA
  have hφ' (z w : M) : φ.Realize (Sum.elim Subtype.val ![z, w]) ↔ (w : ZFSet.{u}) = F z := by
    simpa using (Set.ext_iff.1 hφ ![z, w]).symm
  obtain ⟨B, hB⟩ := (set.realize_replacement φ).1 (set.realize_replacement_of_model_zf φ)
    Subtype.val ⟨x, hx⟩ fun z hz ↦ ⟨⟨F z, hFx z hz⟩, (hφ' _ _).2 rfl,
      fun w hw ↦ Subtype.ext ((hφ' _ _).1 hw)⟩
  -- The range is the separation of `B` by the definable predicate `∃ z ∈ x, w = F z`.
  have hrange : (range fun z : x ↦ F z) = (B : ZFSet.{u}).sep fun w ↦ ∃ z ∈ x, w = F z := by
    ext w
    simp only [mem_range, Subtype.exists, exists_prop, mem_sep]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨w, hwB, hw⟩ := hB ⟨z, hM.mem_trans hz hx⟩ hz
      exact ⟨(hφ' _ _).1 hw ▸ hwB, z, hz, rfl⟩
    · rintro ⟨-, z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  rw [hrange]
  have hF' : (Set.univ : Set M).Definable Language.set
      {w : Fin 1 ⊕ Unit → M | (w (Sum.inl 0) : ZFSet.{u}) = F (w (Sum.inr ()))} := by
    simpa using hF.preimage_comp ![Sum.inr (), Sum.inl 0]
  exact hM.sep_mem_of_definable (hM.definable_exists_mem hx hF') B.prop

/-- **Union in a transitive model of ZF.** The union of an element of `M` is an element of `M`. -/
theorem IsTransitive.sUnion_mem {x : ZFSet.{u}} (hx : x ∈ M) : ⋃₀ x ∈ M :=
  hM.sUnion_mem_of_union (fun _ φ ↦ set.realize_separation_of_model_zf φ)
    (Theory.realize_sentence_of_mem Theory.zf (by simp)) hx

/-- **Pairing in a transitive model of ZF.** The unordered pair of two elements of `M` is an
element of `M`. -/
theorem IsTransitive.insert_singleton_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    ({x, y} : ZFSet.{u}) ∈ M :=
  hM.insert_singleton_mem_of_pairing (fun _ φ ↦ set.realize_separation_of_model_zf φ)
    (Theory.realize_sentence_of_mem Theory.zf (by simp)) hx hy

/-- **Empty Set in a transitive model of ZF.** The empty set is an element of `M`. -/
theorem IsTransitive.empty_mem : (∅ : ZFSet.{u}) ∈ M :=
  hM.realize_emptySet_iff.1 (Theory.realize_sentence_of_mem Theory.zf (by simp))

/-- In a transitive model of ZF, the singleton of an element of `M` is an element of `M`. -/
theorem IsTransitive.singleton_mem {x : ZFSet.{u}} (hx : x ∈ M) : ({x} : ZFSet.{u}) ∈ M :=
  pair_eq_singleton x ▸ hM.insert_singleton_mem hx hx

/-- In a transitive model of ZF, the union of two elements of `M` is an element of `M`. -/
theorem IsTransitive.union_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M :=
  sUnion_pair x y ▸ hM.sUnion_mem (hM.insert_singleton_mem hx hy)

/-- In a transitive model of ZF, the intersection of two elements of `M` is an element of `M`. -/
theorem IsTransitive.inter_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : x ∩ y ∈ M :=
  sep_mem x y ▸ hM.sep_mem_of_definable (definable_mem_const hy 0) hx

/-- In a transitive model of ZF, inserting an element of `M` into an element of `M` gives an
element of `M`. -/
theorem IsTransitive.insert_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : insert x y ∈ M :=
  insert_eq x y ▸ hM.union_mem (hM.singleton_mem hx) hy

/-- **Finite subsets of a transitive model of ZF.** A finite set of elements of a transitive model
`M` of ZF is an element of `M`. -/
theorem IsTransitive.mem_of_subset_of_finite {s : ZFSet.{u}} (hsM : s ⊆ M)
    (hs : (s : Set ZFSet.{u}).Finite) : s ∈ M := by
  -- Induction on the finite set of elements of `s`, adding one element at a time.
  suffices h : ∀ S : Set ZFSet.{u}, S.Finite → ∀ s : ZFSet.{u}, (s : Set ZFSet.{u}) = S →
      s ⊆ M → s ∈ M from h _ hs s rfl hsM
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty =>
    intro s hs _
    rw [← coe_empty, SetLike.coe_set_eq] at hs
    exact hs ▸ hM.empty_mem
  | @insert a T ha _ ih =>
    intro s hs hsM
    have has : a ∈ s := by simp [← SetLike.mem_coe, hs]
    have hmem (z : ZFSet.{u}) : z ∈ s ↔ z = a ∨ z ∈ T := by
      rw [← SetLike.mem_coe, hs, Set.mem_insert_iff]
    -- Removing `a` from `s` leaves a set with elements `T`, which belongs to `M`.
    have htM : s.sep (· ≠ a) ∈ M := by
      refine ih _ (Set.ext fun z ↦ ?_) fun z hz ↦ hsM (mem_sep.1 hz).1
      simp only [SetLike.mem_coe, mem_sep, hmem]
      exact ⟨fun ⟨h, hne⟩ ↦ h.resolve_left hne, fun h ↦ ⟨.inr h, ne_of_mem_of_not_mem h ha⟩⟩
    convert hM.insert_mem (hsM has) htM using 1
    ext z
    simp only [mem_insert_iff, mem_sep]
    by_cases hz : z = a
    · simp [hz, has]
    · simp [hz]

/-- In a transitive model of ZF, the Kuratowski ordered pair of two elements of `M` is an element
of `M`. -/
theorem IsTransitive.pair_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : pair x y ∈ M :=
  hM.insert_singleton_mem (hM.singleton_mem hx) (hM.insert_singleton_mem hx hy)

/-- In a transitive model of ZF, the set of pairs `⟨c, o⟩` for `c` in an element `C` of `M`, with
`o` a fixed element of `M`, is an element of `M`. -/
theorem IsTransitive.range_pair_const_mem {o C : ZFSet.{u}} (ho : o ∈ M) (hC : C ∈ M) :
    (range fun c : C ↦ pair c.val o) ∈ M :=
  hM.range_mem_of_definable (hM.definable_eq_pair_const ho) hC fun _ hc ↦
    hM.pair_mem (hM.mem_trans hc hC) ho

/-- In a transitive model of ZF, the graph of the operation `C ↦ {⟨c, o⟩ | c ∈ C}`, for a fixed
element `o` of `M`, is definable over `M`. -/
theorem IsTransitive.definable_eq_range_pair_const {o : ZFSet.{u}} (ho : o ∈ M) :
    (Set.univ : Set M).Definable Language.set
      {v : Fin 3 → M | (v 2 : ZFSet.{u}) = range fun c : (v 1 : ZFSet.{u}) ↦ pair c.val o} := by
  have hdef : (Set.univ : Set M).Definable Language.set {v : Fin 3 → M | ∀ w : M,
      (w : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) ↔
        ∃ c : M, (c : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∧ (w : ZFSet.{u}) = pair c o} := by
    refine Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 3 → M) (O : M) ↦
      ∀ w : M, (w : ZFSet.{u}) ∈ (v 2 : ZFSet.{u}) ↔
        ∃ c : M, (c : ZFSet.{u}) ∈ (v 1 : ZFSet.{u}) ∧ (w : ZFSet.{u}) = pair c O) ?_
      (Set.mem_univ ⟨o, ho⟩)
    refine Set.Definable.ofPred_forall (L := Language.set) ?_
    exact (definable_mem Set.univ _ _).ofPred_iff (Set.Definable.ofPred_exists
      ((definable_mem Set.univ _ _).inter (hM.definable_eq_pair Set.univ _ _ _)))
  convert hdef using 1
  ext v
  have hsub : (range fun c : (v 1 : ZFSet.{u}) ↦ pair c.val o) ⊆ M := fun w hw ↦ by
    obtain ⟨c, rfl⟩ := mem_range.1 hw
    exact hM.pair_mem (hM.mem_trans c.prop (v 1).prop) ho
  simp only [Set.mem_ofPred_eq, hM.coe_eq_iff_forall_mem (v 2) hsub, mem_range, Subtype.exists,
    exists_prop, hM.exists_mem_and_iff_exists_mem (v 1).prop, eq_comm]

/-- **Power Set in a transitive model of ZF.** The subsets of an element `x` of `M` that belong to
`M` form an element of `M`. -/
theorem IsTransitive.inter_powerset_mem {x : ZFSet.{u}} (hx : x ∈ M) : M ∩ powerset x ∈ M := by
  -- The Power Set Axiom gives an element `Y` of `M` containing these subsets; separate them out.
  obtain ⟨Y, hY⟩ := set.realize_powerSet.1 set.realize_powerSet_of_model_zf (⟨x, hx⟩ : M)
  have hsep : M ∩ powerset x = (Y : ZFSet.{u}).sep (· ⊆ x) := by
    ext t
    simp only [mem_inter, mem_powerset, mem_sep]
    refine ⟨fun ⟨htM, ht⟩ ↦ ⟨?_, ht⟩, fun ⟨htY, ht⟩ ↦ ⟨hM.mem_trans htY Y.prop, ht⟩⟩
    simpa using hY ⟨t, htM⟩ fun u hu ↦ by simpa using ht (by simpa using hu)
  rw [hsep]
  refine hM.sep_mem_of_definable ?_ Y.prop
  exact Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 1 → M) (X : M) ↦
    (v 0 : ZFSet.{u}) ⊆ (X : ZFSet.{u})) (hM.definable_subset _ _ _) (Set.mem_univ ⟨x, hx⟩)

/-- **Downward closure in a transitive model of ZF.** The elements of `M` included in a member of
an element `C` of `M` form an element of `M`: they are separated from the subsets of `⋃₀ C` in
`M`. -/
theorem IsTransitive.sep_exists_subset_mem {C : ZFSet.{u}} (hC : C ∈ M) :
    (M.sep fun x ↦ ∃ c ∈ C, x ⊆ c) ∈ M := by
  have hsep : (M.sep fun x ↦ ∃ c ∈ C, x ⊆ c) =
      (M ∩ powerset (⋃₀ C)).sep fun x ↦ ∃ c ∈ C, x ⊆ c := by
    ext x
    simp only [mem_sep, mem_inter, mem_powerset]
    exact ⟨fun ⟨hxM, c, hc, hxc⟩ ↦ ⟨⟨hxM, fun t ht ↦ mem_sUnion_of_mem (hxc ht) hc⟩, c, hc, hxc⟩,
      fun ⟨⟨hxM, _⟩, h⟩ ↦ ⟨hxM, h⟩⟩
  rw [hsep]
  refine hM.sep_mem_of_definable (hM.definable_exists_mem hC ?_)
    (hM.inter_powerset_mem (hM.sUnion_mem hC))
  exact hM.definable_subset Set.univ _ _

/-- **Products in a transitive model of ZF.** The set of ordered pairs of elements of two elements
of `M` is an element of `M`. -/
theorem IsTransitive.prod_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : prod x y ∈ M := by
  -- Each pair `⟨a, b⟩ = {{a}, {a, b}}` is a subset, in `M`, of the subsets of `x ∪ y` in `M`.
  set B := M ∩ powerset (M ∩ powerset (x ∪ y))
  have hsep : prod x y = B.sep fun t ↦ ∃ a ∈ x, ∃ b ∈ y, t = pair a b := by
    ext t
    simp only [mem_prod, mem_sep, iff_and_self, B, mem_inter, mem_powerset]
    rintro ⟨a, ha, b, hb, rfl⟩
    have haM := hM.mem_trans ha hx
    have hbM := hM.mem_trans hb hy
    refine ⟨hM.pair_mem haM hbM, fun s hs ↦ ?_⟩
    rcases mem_pair.1 hs with rfl | rfl
    · exact mem_inter.2 ⟨hM.singleton_mem haM, mem_powerset.2 fun c hc ↦
        mem_union.2 (.inl (mem_singleton.1 hc ▸ ha))⟩
    · refine mem_inter.2 ⟨hM.insert_singleton_mem haM hbM, mem_powerset.2 fun c hc ↦ ?_⟩
      rcases mem_pair.1 hc with rfl | rfl
      exacts [mem_union.2 (.inl ha), mem_union.2 (.inr hb)]
  rw [hsep]
  refine hM.sep_mem_of_definable (hM.definable_exists_mem hx ?_)
    (hM.inter_powerset_mem (hM.inter_powerset_mem (hM.union_mem hx hy)))
  exact hM.definable_exists_mem hy (hM.definable_eq_pair _ _ _ _)

end ZFSet
