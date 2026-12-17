/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Definability.Basic
public import TauCeti.ModelTheory.SetTheory.Pair
import TauCeti.SetTheory.ZFC.Basic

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
  ordered pairs;
* the operation `C ↦ {⟨c, o⟩ | c ∈ C}` for a fixed `o ∈ M`, whose graph is definable over `M`.

Closure under separation, unions, unordered pairs and Kuratowski ordered pairs needs only the
Separation schema, with Union or Pairing; it is proved under these hypotheses first.

The atomic definable sets are those given by membership, by the equation `z = ⟨x, y⟩` and by the
condition `⟨x, y⟩ ∈ r`; the last two are definable over a transitive set because their formulas
are absolute for it. Further definable sets are built from these with Mathlib's closure lemmas for
`Set.Definable` and the quantifier lemmas of `TauCeti.ModelTheory.Definability.Basic`.

These closure properties are how a construction carried out in the universe of sets is shown to
stay inside a ground model: its description is definable over the model, so the model contains
its result.

## Main declarations

* `ZFSet.definable_mem`, `ZFSet.IsTransitive.definable_eq_pair`,
  `ZFSet.IsTransitive.definable_pair_mem`: the atomic definable sets.
* `ZFSet.IsTransitive.definable_eq_pair_const`: the graph of `x ↦ ⟨x, o⟩` is definable.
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
  Kuratowski ordered pairs, with `ZFSet.IsTransitive.insert_mem`,
  `ZFSet.IsTransitive.singleton_mem`, `ZFSet.IsTransitive.union_mem` and
  `ZFSet.IsTransitive.inter_mem`.
* `ZFSet.IsTransitive.range_pair_const_mem`, `ZFSet.IsTransitive.definable_eq_range_pair_const`:
  closure under `C ↦ {⟨c, o⟩ | c ∈ C}`, whose graph is definable.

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

/-- In a transitive set `M`, the equation `z = ⟨x, y⟩` between entries of a tuple of elements of
`M` is definable over `M`. -/
theorem IsTransitive.definable_eq_pair (hM : M.IsTransitive) (A : Set M) (i j k : α) :
    A.Definable Language.set
      {v : α → M | (v k : ZFSet.{u}) = pair (v i : ZFSet.{u}) (v j : ZFSet.{u})} := by
  refine (Set.empty_definable_iff.2 ⟨set.pairFormula.relabel ![i, j, k], ?_⟩).mono
    (Set.empty_subset A)
  ext v
  simp [Formula.realize_relabel, hM.realize_pairFormula]

/-- In a transitive set `M`, the condition `⟨x, y⟩ ∈ r` between entries of a tuple of elements of
`M` is definable over `M`. -/
theorem IsTransitive.definable_pair_mem (hM : M.IsTransitive) (A : Set M) (i j k : α) :
    A.Definable Language.set
      {v : α → M | pair (v i : ZFSet.{u}) (v j : ZFSet.{u}) ∈ (v k : ZFSet.{u})} := by
  refine (Set.empty_definable_iff.2 ⟨set.pairMemFormula.relabel ![i, j, k], ?_⟩).mono
    (Set.empty_subset A)
  ext v
  simp [Formula.realize_relabel, hM.realize_pairMemFormula]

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
  have hmem : (Set.univ : Set M).Definable Language.set
      {w : α ⊕ Unit → M | (w (Sum.inr ()) : ZFSet.{u}) ∈ X} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (w : α ⊕ Unit → M) (Y : M) ↦
      (w (Sum.inr ()) : ZFSet.{u}) ∈ (Y : ZFSet.{u})) (definable_mem _ _ _) (Set.mem_univ ⟨X, hX⟩)
  convert (hmem.inter h).ofPred_exists (p := fun v (z : M) ↦ (z : ZFSet.{u}) ∈ X ∧ p v z) using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨z, hz, h⟩ ↦ ⟨⟨z, hM.mem_trans hz hX⟩, hz, h⟩, fun ⟨z, hz, h⟩ ↦ ⟨z, hz, h⟩⟩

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

/-- In a transitive model of ZF, the singleton of an element of `M` is an element of `M`. -/
theorem IsTransitive.singleton_mem {x : ZFSet.{u}} (hx : x ∈ M) : ({x} : ZFSet.{u}) ∈ M :=
  pair_eq_singleton x ▸ hM.insert_singleton_mem hx hx

/-- In a transitive model of ZF, the union of two elements of `M` is an element of `M`. -/
theorem IsTransitive.union_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M :=
  sUnion_pair x y ▸ hM.sUnion_mem (hM.insert_singleton_mem hx hy)

/-- In a transitive model of ZF, the intersection of two elements of `M` is an element of `M`. -/
theorem IsTransitive.inter_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : x ∩ y ∈ M :=
  sep_mem x y ▸ hM.sep_mem_of_definable (Set.Definable.ofPred_const (L := Language.set)
    (p := fun (v : Fin 1 → M) (Y : M) ↦ (v 0 : ZFSet.{u}) ∈ (Y : ZFSet.{u}))
    (definable_mem _ _ _) (Set.mem_univ ⟨y, hy⟩)) hx

/-- In a transitive model of ZF, inserting an element of `M` into an element of `M` gives an
element of `M`. -/
theorem IsTransitive.insert_mem {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : insert x y ∈ M :=
  insert_eq x y ▸ hM.union_mem (hM.singleton_mem hx) hy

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

end ZFSet
