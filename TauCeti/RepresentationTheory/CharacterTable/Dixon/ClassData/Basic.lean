/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.ClassEquation
public import TauCeti.GroupTheory.Subgroup.Centralizer
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.MultiplicationMatrix
import Mathlib.Data.List.GetD
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Executable conjugacy-class data

The class-algebra theory of a finite group is indexed by `ConjClasses G`, a quotient type. For
`[Fintype G] [DecidableEq G]`, Mathlib makes it a `Fintype` with decidable equality, but nothing
numbers the classes or picks a representative of each. The Burnside--Dixon--Schneider
character-table algorithm needs both, because its input is the array of structure constants `aᵢⱼₖ`
and its output is a table whose rows and columns are numbered.

This file supplies the missing numbering. A `TauCeti.ClassData G` is a list of elements of `G`, one
from each conjugacy class; the two fields say that no two entries are conjugate and that every
element of `G` is conjugate to an entry. From those two facts alone the whole indexing API follows:
a representative `d.rep i` for each `i : Fin d.numClasses`, an inverse `d.index g` computed by a
list search, and the equivalence `d.equivConjClasses : Fin d.numClasses ≃ ConjClasses G` that
transports statements about `ConjClasses G` to the numbering. All of these are genuine `def`s: the
numbering data itself asks only for `[Group G]`, the searches computed from it for a decidable
conjugacy relation, the classes as `Finset`s for `[Fintype G]`, and `TauCeti.ClassData.ofList`
builds class data from any list that meets every conjugacy class.

For a group too large to enumerate, `TauCeti.ClassData.ofSumIndexCentralizer` builds class data
from a pairwise nonconjugate list by the class equation instead: the list meets every class as soon
as the centralizer indices of its entries sum to the order of the group. `TauCeti.ClassData.map`
transports class data along a multiplicative equivalence, keeping the numbering, so that class data
computed in a concrete model of a group applies to any group identified with it. Its
representatives, numbering and classes are the images under the equivalence, and its
`equivConjClasses` is that of the original followed by `MulEquiv.conjClassesEquiv`.

On top of the numbering the file gives the two computational objects the algorithm consumes: the
structure constants `d.structureConstant i j k`, counted by a single scan of the `i`-th class rather
than by the double scan of the definition, and the class-multiplication matrices
`d.classMultMatrix i` over `Fin d.numClasses`. Both are proved equal to their `ConjClasses`-indexed
counterparts `TauCeti.structureConstant` and `TauCeti.classMultMatrix`, so the theory built on the
latter — in particular the eigenrow characterization of the central characters — applies verbatim
to the computed data.

`TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Dihedral` works the dihedral group of
order `8` as a closed instance of everything here.

## Main definitions

* `TauCeti.ClassData`: a numbered list of conjugacy-class representatives of a group.
* `TauCeti.ClassData.ofList`: such a list, extracted from any list meeting every conjugacy class.
* `TauCeti.ClassData.ofSumIndexCentralizer`: a pairwise nonconjugate list whose centralizer indices
  sum to the order of the group, as class data.
* `TauCeti.ClassData.map`: class data transported along a multiplicative equivalence.
* `TauCeti.ClassData.index`, `TauCeti.ClassData.rep`: the numbering and its representatives.
* `TauCeti.ClassData.equivConjClasses`: the numbering as an equivalence with `ConjClasses G`.
* `TauCeti.ClassData.centralizerRepMapEquiv`: multiplicative equivalence between centralizers of
  corresponding representatives under `TauCeti.ClassData.map`.
* `TauCeti.ClassData.rowsOfMap`: the rows of a numbered matrix, mapped entrywise into another type.
* `TauCeti.ClassData.reindexTableOfMap`: map the entries of a numbered table and reindex it by the
  conjugacy classes.
* `TauCeti.ClassData.classFinset`, `TauCeti.ClassData.classes`: the `i`-th conjugacy class and the
  executable list of all conjugacy classes.
* `TauCeti.ClassData.structureConstant`, `TauCeti.ClassData.structureConstantTable`,
  `TauCeti.ClassData.classMultMatrix`: the single-scan structure constants, tabulated, and the
  matrices they assemble.
* `TauCeti.ClassData.structureConstantTableOfClasses`: the class-table counting formula for
  supplied lists of elements and finite sets, computed by membership tests; on the
  representatives and classes of class data it is the table of structure constants.

## Main results

* `TauCeti.ClassData.classOf_bijective`: `d.classOf` is a bijection onto `ConjClasses G` without
  assuming decidable conjugacy.
* `TauCeti.ClassData.classOf_eq_mk_iff`: decidability-free conjugacy characterization of
  `d.classOf i = ConjClasses.mk g`.
* `TauCeti.ClassData.numClasses_eq_card_conjClasses`: the numbering has the expected length.
* `TauCeti.ClassData.sum_index_centralizer_reps`: the class equation, read on the representatives.
* `TauCeti.ClassData.index_map`, `TauCeti.ClassData.equivConjClasses_map`,
  `TauCeti.ClassData.classFinset_map`, `TauCeti.ClassData.orderOf_rep_map`,
  `TauCeti.ClassData.index_centralizer_rep_map`, `TauCeti.ClassData.card_centralizer_rep_map`:
  transported class data numbers the image of an element, and of a class, as the original numbers
  the element and the class, and preserves representative orders and centralizer indices and
  orders.
* `TauCeti.ClassData.exists_mem_classes`, `TauCeti.ClassData.pairwise_disjoint_classes`: the
  executable list covers the group and its entries are pairwise disjoint.
* `TauCeti.ClassData.sum_card_classFinset`: the numbered classes partition the group.
* `TauCeti.ClassData.classes_eq_map_image`,
  `TauCeti.ClassData.structureConstantTable_eq_ofClasses`: the classes are the conjugation orbits
  of the representatives, and the table can be computed from them. For a concrete group this is
  much cheaper for the kernel to evaluate than the search-based definitions.
* `TauCeti.ClassData.structureConstant_eq` and
  `TauCeti.ClassData.classMultMatrix_eq_submatrix`: the computed constants and matrices are the
  ones the theory uses, renumbered.

## References

* J. D. Dixon, *High speed computation of group characters*, Numer. Math. 10 (1967), 446–450.
-/

-- The definitions carrying the computation are individually `@[expose]`d below: a downstream
-- module that evaluates class data for a concrete group needs exactly those bodies to reduce in
-- the kernel. The theorems and the `ConjClasses`-indexed API stay opaque.
public section

namespace TauCeti

open scoped BigOperators

attribute [local instance] IsConj.setoid

variable {G : Type*} [Group G]

/-- **Executable conjugacy-class data** for a group: a list `reps` containing exactly one element of
each conjugacy class. The two fields are the two halves of "exactly one": distinct entries name
distinct classes, and no class is missed. Carrying the data asks nothing of `G` beyond its group
structure; a decidable conjugacy relation is what the searches computed from it need, and
finiteness what turns the classes into `Finset`s.

The order of `reps` is the arbitrary but fixed numbering of the conjugacy classes that a
computation indexes by; `TauCeti.ClassData.equivConjClasses` identifies it with
`ConjClasses G`. -/
@[ext]
structure ClassData (G : Type*) [Group G] where
  /-- The chosen representatives, in the order that numbers the classes. -/
  reps : List G
  /-- Distinct representatives are not conjugate, so they name distinct classes. -/
  pairwise_not_isConj : reps.Pairwise fun x y => ¬ IsConj x y
  /-- Every element of the group is conjugate to a representative, so no class is missed. -/
  exists_isConj : ∀ g : G, ∃ x ∈ reps, IsConj x g

namespace ClassData

/-- Class data extracted from a list `l` that meets every conjugacy class: keep an entry exactly
when it is not conjugate to any entry kept from the part of `l` after it. Since `List.pwFilter`
recurses from the right, this keeps the *last* representative of each class, in the order those
representatives occur in `l`.

The hypothesis, rather than `Finset.univ.toList`, is what keeps this computable: `Finset.toList`
is noncomputable, whereas a concrete finite group can supply concrete representatives. -/
@[expose] def ofList [DecidableRel (IsConj : G → G → Prop)] (l : List G)
    (hl : ∀ g : G, ∃ x ∈ l, IsConj x g) :
    ClassData G where
  reps := l.pwFilter fun x y => ¬ IsConj x y
  pairwise_not_isConj := List.pairwise_pwFilter _
  exists_isConj g := by
    have hneg : ∀ {x y z : G}, ¬ IsConj x z → ¬ IsConj x y ∨ ¬ IsConj y z := by
      intro x y z hxz
      by_cases hxy : IsConj x y
      · exact Or.inr fun hyz => hxz (hxy.trans hyz)
      · exact Or.inl hxy
    by_contra hg
    have hall : ∀ b ∈ l.pwFilter fun x y => ¬ IsConj x y, ¬ IsConj g b := by
      intro b hb hgb
      exact hg ⟨b, hb, hgb.symm⟩
    obtain ⟨x, hxl, hxg⟩ := hl g
    exact (List.forall_mem_pwFilter (R := fun x y : G => ¬ IsConj x y) hneg g l).mp hall x hxl
      hxg.symm

/-- **The representatives extracted from `l`** are the entries of `l` that are not conjugate to any
later retained entry: the characteristic property of `TauCeti.ClassData.ofList`, so that a client
never has to unfold the filtering itself. -/
@[simp]
theorem reps_ofList [DecidableRel (IsConj : G → G → Prop)] (l : List G)
    (hl : ∀ g : G, ∃ x ∈ l, IsConj x g) :
    (ofList l hl).reps = l.pwFilter fun x y => ¬ IsConj x y := (rfl)

/-- Every finite group has class data. The witness is noncomputable: it enumerates `G` through
`Fintype.ofFinite` and `Finset.toList`, and decides conjugacy classically. -/
noncomputable instance [Finite G] : Inhabited (ClassData G) := by
  letI := Fintype.ofFinite G
  letI := Classical.decRel (IsConj : G → G → Prop)
  exact ⟨ofList (Finset.univ : Finset G).toList fun g =>
    ⟨g, Finset.mem_toList.mpr (Finset.mem_univ g), IsConj.refl g⟩⟩

/-- **Class data certified by the class equation.** A list of pairwise nonconjugate elements of a
finite group whose centralizer indices sum to the order of the group meets every conjugacy class,
by `List.sum_index_centralizer_eq_card_iff`, so it lists class representatives as it stands.

Unlike `TauCeti.ClassData.ofList`, this keeps the list unchanged and decides no conjugacy: both
hypotheses can be certified without enumerating `G`, for instance from separately computed orders
of the group and of the centralizers (`Subgroup.index_mul_card` converts these into indices). -/
@[expose] def ofSumIndexCentralizer [Finite G] (l : List G)
    (hl : l.Pairwise fun x y => ¬ IsConj x y)
    (hsum : (l.map fun x => (Subgroup.centralizer {x}).index).sum = Nat.card G) :
    ClassData G where
  reps := l
  pairwise_not_isConj := hl
  exists_isConj := (l.sum_index_centralizer_eq_card_iff hl).mp hsum

@[simp]
theorem reps_ofSumIndexCentralizer [Finite G] (l : List G)
    (hl : l.Pairwise fun x y => ¬ IsConj x y)
    (hsum : (l.map fun x => (Subgroup.centralizer {x}).index).sum = Nat.card G) :
    (ofSumIndexCentralizer l hl hsum).reps = l := (rfl)

variable (d : ClassData G)

/-- **The class equation, read on the representatives**: the centralizer indices of the
representatives of a finite group sum to its order. This is the converse of
`TauCeti.ClassData.ofSumIndexCentralizer`, so that construction applies to every list of class
representatives. -/
theorem sum_index_centralizer_reps [Finite G] :
    (d.reps.map fun x => (Subgroup.centralizer {x}).index).sum = Nat.card G :=
  (d.reps.sum_index_centralizer_eq_card_iff d.pairwise_not_isConj).mpr d.exists_isConj

/-- The number of conjugacy classes of `G`, as numbered by `d`. -/
@[expose] def numClasses : ℕ := d.reps.length

/-- The chosen representative of the `i`-th conjugacy class. -/
@[expose] def rep (i : Fin d.numClasses) : G := d.reps[(i : ℕ)]

/-- Listing the representatives by number recovers `d.reps`. -/
theorem map_rep_finRange : (List.finRange d.numClasses).map d.rep = d.reps := by
  rw [← List.ofFn_eq_map]
  exact List.ofFn_getElem

/-- The `i`-th conjugacy class, as an element of `ConjClasses G`. -/
def classOf (i : Fin d.numClasses) : ConjClasses G := ConjClasses.mk (d.rep i)

/-- The `i`-th class is the class of the `i`-th representative. This is not a `simp` lemma: it
would rewrite past `TauCeti.ClassData.classOf_index`, which is the normal form wanted. -/
theorem classOf_eq_mk (i : Fin d.numClasses) : d.classOf i = ConjClasses.mk (d.rep i) := (rfl)

/-- **Decidability-free conjugacy characterization of `TauCeti.ClassData.classOf`**: the `i`-th
numbered class equals `ConjClasses.mk g` if and only if `d.rep i` is conjugate to `g`. -/
theorem classOf_eq_mk_iff {i : Fin d.numClasses} {g : G} :
    d.classOf i = ConjClasses.mk g ↔ IsConj (d.rep i) g := by
  rw [classOf_eq_mk, ConjClasses.mk_eq_mk_iff_isConj]

/-- **Distinct numbers name distinct classes**: the `Fin`-indexed reading of the
`pairwise_not_isConj` field. -/
theorem not_isConj_rep {i j : Fin d.numClasses} (hij : i ≠ j) : ¬ IsConj (d.rep i) (d.rep j) := by
  have key : ∀ {a b : Fin d.numClasses}, (a : ℕ) < (b : ℕ) → ¬ IsConj (d.rep a) (d.rep b) :=
    fun {a b} hab => List.pairwise_iff_getElem.mp d.pairwise_not_isConj a b a.isLt b.isLt hab
  rcases lt_or_gt_of_ne hij with h | h
  · exact key h
  · exact fun hc => key h hc.symm

/-- **Distinct indices name distinct conjugacy classes**, without assuming decidable conjugacy. -/
@[simp]
theorem classOf_inj {i j : Fin d.numClasses} : d.classOf i = d.classOf j ↔ i = j := by
  refine ⟨fun h => by_contra fun hne => d.not_isConj_rep hne ?_, congrArg _⟩
  rw [d.classOf_eq_mk j, classOf_eq_mk_iff] at h
  exact h

/-- `TauCeti.ClassData.classOf` is injective without assuming decidable conjugacy. -/
theorem classOf_injective : Function.Injective d.classOf :=
  fun _ _ => d.classOf_inj.mp

/-- `TauCeti.ClassData.classOf` is surjective without assuming decidable conjugacy. -/
theorem classOf_surjective : Function.Surjective d.classOf := by
  refine ConjClasses.forall_isConj.mpr fun g => ?_
  obtain ⟨x, hx, hxg⟩ := d.exists_isConj g
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨⟨i, hi⟩, d.classOf_eq_mk_iff.mpr hxg⟩

/-- **The class numbering is a bijection** onto `ConjClasses G`, without assuming decidable
conjugacy or finiteness. -/
theorem classOf_bijective : Function.Bijective d.classOf :=
  ⟨d.classOf_injective, d.classOf_surjective⟩

/-- The `Set.ncard` of the `i`-th conjugacy class is the centralizer index of its
representative. -/
@[simp]
theorem ncard_carrier_classOf (i : Fin d.numClasses) :
    (d.classOf i).carrier.ncard = (Subgroup.centralizer {d.rep i}).index := by
  rw [d.classOf_eq_mk, ConjClasses.ncard_carrier_mk]

/-- The `Nat.card` of the `i`-th conjugacy class is the centralizer index of its representative. -/
theorem card_carrier_classOf (i : Fin d.numClasses) :
    Nat.card (d.classOf i).carrier = (Subgroup.centralizer {d.rep i}).index := by
  rw [d.classOf_eq_mk, ConjClasses.card_carrier_mk]

/-- The representatives are distinct, conjugacy being reflexive. -/
theorem nodup_reps : d.reps.Nodup := by
  refine d.pairwise_not_isConj.imp fun {a b} h => ?_
  rintro rfl
  exact h (IsConj.refl a)

/-! ### Rows of a numbered matrix -/

/-- The rows of a numbered matrix, mapped entrywise by `f` and collected without an ordering. -/
@[expose] def rowsOfMap {R S : Type*} [DecidableEq S] (f : R → S)
    (M : Matrix (Fin d.numClasses) (Fin d.numClasses) R) :
    Finset (Fin d.numClasses → S) :=
  Finset.univ.image fun i j => f (M i j)

/-- A row is displayed exactly when it is the mapped image of a matrix row. -/
@[simp]
theorem mem_rowsOfMap_iff {R S : Type*} [DecidableEq S] (f : R → S)
    (M : Matrix (Fin d.numClasses) (Fin d.numClasses) R)
    {a : Fin d.numClasses → S} :
    a ∈ d.rowsOfMap f M ↔ ∃ i, (fun j => f (M i j)) = a := by
  simp [rowsOfMap]

section Executable

-- A decidable conjugacy relation is what makes the search below, and everything computed from it,
-- executable; the numbering data itself needs none. A finite `G` with decidable equality supplies
-- the instance, so a concrete group asks for nothing extra.
variable [DecidableRel (IsConj : G → G → Prop)]

/-- The number of the conjugacy class of `g`, found by searching `d.reps` for a representative
conjugate to `g`. The search succeeds because some representative is conjugate to `g`. -/
@[expose] def index (g : G) : Fin d.numClasses :=
  ⟨d.reps.findIdx fun x => IsConj x g, by
    refine List.findIdx_lt_length_of_exists ?_
    obtain ⟨x, hx, hxg⟩ := d.exists_isConj g
    exact ⟨x, hx, decide_eq_true hxg⟩⟩

/-- The representative found by `TauCeti.ClassData.index` is conjugate to `g`. -/
theorem isConj_rep_index (g : G) : IsConj (d.rep (d.index g)) g :=
  of_decide_eq_true
    (List.findIdx_getElem (p := fun x => decide (IsConj x g)) (w := (d.index g).isLt))

/-- **The numbering is characterized by conjugacy**: `g` has number `i` exactly when it is
conjugate to the `i`-th representative. -/
theorem index_eq_iff {g : G} {i : Fin d.numClasses} : d.index g = i ↔ IsConj (d.rep i) g := by
  refine ⟨fun h => h ▸ d.isConj_rep_index g, fun h => ?_⟩
  by_contra hne
  exact d.not_isConj_rep hne ((d.isConj_rep_index g).trans h.symm)

/-- Certify `d.index g = i` directly from an explicit conjugating element `c : G`. -/
theorem index_eq_of_conj {g : G} {i : Fin d.numClasses} (c : G)
    (hc : c * d.rep i * c⁻¹ = g) : d.index g = i :=
  d.index_eq_iff.mpr (isConj_iff.mpr ⟨c, hc⟩)

@[simp]
theorem index_rep (i : Fin d.numClasses) : d.index (d.rep i) = i :=
  d.index_eq_iff.mpr (IsConj.refl _)

/-- **Two elements get the same number exactly when they are conjugate.** -/
theorem index_eq_index_iff {g h : G} : d.index g = d.index h ↔ IsConj g h := by
  refine ⟨fun hgh => ?_, fun hgh => d.index_eq_iff.mpr ((d.isConj_rep_index h).trans hgh.symm)⟩
  have h1 := d.isConj_rep_index g
  rw [hgh] at h1
  exact h1.symm.trans (d.isConj_rep_index h)

@[simp]
theorem classOf_index (g : G) : d.classOf (d.index g) = ConjClasses.mk g :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (d.isConj_rep_index g)

/-- Every element has the same order as the chosen representative of its conjugacy class. -/
@[simp]
theorem orderOf_rep_index (g : G) :
    orderOf (d.rep (d.index g)) = orderOf g :=
  (d.isConj_rep_index g).orderOf_eq

/-- Every element has the same centralizer index as the chosen representative of its conjugacy
class. -/
@[simp]
theorem index_centralizer_rep_index (g : G) :
    (Subgroup.centralizer {d.rep (d.index g)}).index = (Subgroup.centralizer {g}).index := by
  rw [← ConjClasses.card_carrier_mk, ← ConjClasses.card_carrier_mk, ← d.classOf_eq_mk,
    d.classOf_index]

/-- The number of a conjugacy class: `TauCeti.ClassData.index` is constant on classes, so it
descends to `ConjClasses G`. -/
def indexClass (C : ConjClasses G) : Fin d.numClasses :=
  Quotient.liftOn C d.index fun _ _ hab => d.index_eq_index_iff.mpr hab

@[simp]
theorem indexClass_mk (g : G) : d.indexClass (ConjClasses.mk g) = d.index g := (rfl)

/-- **The numbering of the conjugacy classes is a bijection.** The forward map sends a number to
the class it names; the inverse is the computable search `TauCeti.ClassData.index`. -/
def equivConjClasses : Fin d.numClasses ≃ ConjClasses G where
  toFun := d.classOf
  invFun := d.indexClass
  left_inv i := by rw [classOf_eq_mk, indexClass_mk, index_rep]
  right_inv := by
    refine Quotient.ind fun a => ?_
    rw [ConjClasses.quotient_mk_eq_mk, indexClass_mk, classOf_index]

@[simp]
theorem equivConjClasses_apply (i : Fin d.numClasses) : d.equivConjClasses i = d.classOf i := (rfl)

@[simp]
theorem equivConjClasses_symm_apply (C : ConjClasses G) :
    d.equivConjClasses.symm C = d.indexClass C := (rfl)

/-- `TauCeti.ClassData.indexClass` is a left inverse of `TauCeti.ClassData.classOf`. -/
@[simp]
theorem indexClass_classOf (i : Fin d.numClasses) : d.indexClass (d.classOf i) = i :=
  d.equivConjClasses.left_inv i

/-- `TauCeti.ClassData.indexClass` is a right inverse of `TauCeti.ClassData.classOf`. -/
@[simp]
theorem classOf_indexClass (C : ConjClasses G) : d.classOf (d.indexClass C) = C :=
  d.equivConjClasses.right_inv C

omit [DecidableRel (IsConj : G → G → Prop)] in
/-- **The numbering has the expected length**: `d.reps` lists as many elements as `G` has
conjugacy classes. The statement assumes neither a finite `G` nor a decidable conjugacy. -/
theorem numClasses_eq_card_conjClasses : d.numClasses = Nat.card (ConjClasses G) := by
  classical
  simpa only [Nat.card_fin] using Nat.card_congr d.equivConjClasses

/-- **An automorphism moves the `i`-th class to the class numbered by the image of its
representative.** -/
theorem smul_classOf (σ : MulAut G) (i : Fin d.numClasses) :
    σ • d.classOf i = d.classOf (d.index (σ (d.rep i))) := by
  rw [classOf_index, classOf_eq_mk, MulAut.smul_conjClasses_mk]

/-! ### Reindexing numbered tables -/

/-- Map the entries of a numbered table with `f`, reindexing its rows by the cardinality of the
conjugacy classes and its columns by the conjugacy classes themselves. -/
noncomputable def reindexTableOfMap {R S : Type*} (f : R → S)
    (table : Matrix (Fin d.numClasses) (Fin d.numClasses) R) :
    Matrix (Fin (Nat.card (ConjClasses G))) (ConjClasses G) S :=
  (table.map f).submatrix
    (finCongr d.numClasses_eq_card_conjClasses).symm d.equivConjClasses.symm

/-- The mapped and reindexed table, evaluated at arbitrary row and column indices. -/
@[simp]
theorem reindexTableOfMap_apply {R S : Type*}
    (f : R → S) (table : Matrix (Fin d.numClasses) (Fin d.numClasses) R)
    (i : Fin (Nat.card (ConjClasses G))) (C : ConjClasses G) :
    d.reindexTableOfMap f table i C =
      f (table ((finCongr d.numClasses_eq_card_conjClasses).symm i)
        (d.equivConjClasses.symm C)) :=
  (rfl)

/-- The mapped and reindexed table evaluated at a numbered row and numbered class. -/
theorem reindexTableOfMap_apply_classOf {R S : Type*}
    (f : R → S) (table : Matrix (Fin d.numClasses) (Fin d.numClasses) R)
    (i j : Fin d.numClasses) :
    d.reindexTableOfMap f table (finCongr d.numClasses_eq_card_conjClasses i) (d.classOf j) =
      f (table i j) := by
  simp only [d.reindexTableOfMap_apply, ← d.equivConjClasses_apply, Equiv.symm_apply_apply]

/-- The mapped and reindexed table evaluated at an arbitrary row and a numbered class: the row is
read back in the numbering of `d`. -/
theorem reindexTableOfMap_classOf {R S : Type*}
    (f : R → S) (table : Matrix (Fin d.numClasses) (Fin d.numClasses) R)
    (i : Fin (Nat.card (ConjClasses G))) (j : Fin d.numClasses) :
    d.reindexTableOfMap f table i (d.classOf j) =
      f (table ((finCongr d.numClasses_eq_card_conjClasses).symm i) j) := by
  rw [← d.reindexTableOfMap_apply_classOf f table, Equiv.apply_symm_apply]

-- Finiteness enters only from here: it is what presents a conjugacy class as a `Finset`, and so
-- what lets the structure constants be counted.
variable [Fintype G]

section Classes

/-- The `i`-th conjugacy class, as a `Finset` of `G`. -/
@[expose] def classFinset (i : Fin d.numClasses) : Finset G := {g | d.index g = i}

@[simp]
theorem mem_classFinset {i : Fin d.numClasses} {g : G} :
    g ∈ d.classFinset i ↔ d.index g = i := by
  simp [classFinset]

/-- The `i`-th class consists of the elements conjugate to the `i`-th representative. -/
theorem mem_classFinset_iff_isConj {i : Fin d.numClasses} {g : G} :
    g ∈ d.classFinset i ↔ IsConj (d.rep i) g := by
  rw [mem_classFinset, index_eq_iff]

/-- The `i`-th representative lies in the `i`-th class. -/
theorem rep_mem_classFinset (i : Fin d.numClasses) : d.rep i ∈ d.classFinset i :=
  d.mem_classFinset_iff_isConj.mpr (IsConj.refl _)

/-- **The numbered class is the carrier of the class it names.** This is the compatibility that
lets the `Finset` be used in a computation and `ConjClasses.carrier` in a proof. -/
theorem coe_classFinset (i : Fin d.numClasses) :
    (d.classFinset i : Set G) = (d.classOf i).carrier := by
  ext g
  rw [Finset.mem_coe, mem_classFinset_iff_isConj, ConjClasses.mem_carrier_iff_mk_eq, classOf_eq_mk,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]

/-- The size of the `i`-th class is the size of the class it names. -/
theorem card_classFinset (i : Fin d.numClasses) :
    (d.classFinset i).card = Nat.card (d.classOf i).carrier := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun x => by rw [← Finset.mem_coe, d.coe_classFinset i])

/-- In a finite group, the size of the `i`-th class `Finset` is the centralizer index of its
representative. -/
theorem card_classFinset_eq_index_centralizer (i : Fin d.numClasses) :
    (d.classFinset i).card = (Subgroup.centralizer {d.rep i}).index := by
  rw [d.card_classFinset, d.card_carrier_classOf]

/-- **Distinct numbered classes are disjoint.** -/
theorem disjoint_classFinset {i j : Fin d.numClasses} (hij : i ≠ j) :
    Disjoint (d.classFinset i) (d.classFinset j) := by
  simp only [Finset.disjoint_left, mem_classFinset]
  rintro a rfl h
  exact hij h

/-- The conjugacy classes, in the order determined by `d`. -/
@[expose] def classes : List (Finset G) :=
  (List.finRange d.numClasses).map d.classFinset

/-- There is one entry of `classes` for each class number. -/
@[simp]
theorem length_classes : d.classes.length = d.numClasses := by
  simp [classes]

/-- Looking up the `i`-th entry of `classes` gives the `i`-th numbered class. -/
@[simp]
theorem getElem_classes (i : ℕ) (hi : i < d.classes.length) :
    d.classes[i] = d.classFinset ⟨i, d.length_classes ▸ hi⟩ := by
  simp [classes]

/-- The list `classes` covers every element of the group. -/
theorem exists_mem_classes (g : G) : ∃ C ∈ d.classes, g ∈ C := by
  refine ⟨d.classFinset (d.index g), ?_, d.mem_classFinset.mpr rfl⟩
  simp [classes]

/-- Distinct entries of `classes` are disjoint. -/
theorem pairwise_disjoint_classes : d.classes.Pairwise Disjoint := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  rw [d.getElem_classes i hi, d.getElem_classes j hj]
  exact d.disjoint_classFinset (Fin.ne_of_val_ne (Nat.ne_of_lt hij))

/-- **The numbered classes partition the group**: their sizes sum to `|G|`. This is the
`Fin`-indexed reading of the class equation `sum_conjClasses_card_eq_card`. -/
theorem sum_card_classFinset : ∑ i, (d.classFinset i).card = Fintype.card G := by
  simp only [classFinset]
  rw [← Finset.card_univ]
  exact (Finset.card_eq_sum_card_fiberwise fun g _ => Finset.mem_univ (d.index g)).symm

section Orbits

-- Decidable equality is what lets the classes be listed as conjugation orbits, by `Finset.image`,
-- rather than found by a search.
variable [DecidableEq G]

/-- The `i`-th class is the orbit of the `i`-th representative under conjugation. -/
theorem classFinset_eq_image (i : Fin d.numClasses) :
    d.classFinset i = Finset.univ.image fun c => c * d.rep i * c⁻¹ := by
  ext g
  rw [mem_classFinset_iff_isConj, isConj_iff]
  simp

/-- **The classes are the conjugation orbits of the representatives.** Evaluating the right-hand
side conjugates each representative by every element once, whereas `TauCeti.ClassData.classes`
searches for a conjugator of every element to every representative. -/
theorem classes_eq_map_image :
    d.classes = d.reps.map fun g => Finset.univ.image fun c => c * g * c⁻¹ := by
  rw [← d.map_rep_finRange, classes, List.map_map]
  exact List.map_congr_left fun i _ => d.classFinset_eq_image i

end Orbits

end Classes

section StructureConstants

/-- The structure constant `aᵢⱼₖ` of the class algebra, computed by a single scan: it counts the
elements `x` of the `i`-th class whose complementary factor `x⁻¹ * gₖ` lies in the `j`-th class,
where `gₖ` is the `k`-th representative.

`TauCeti.ClassData.structureConstant_eq` identifies this with `TauCeti.structureConstant`, which
counts the factorizations `x * y = gₖ` themselves. -/
@[expose] def structureConstant (i j k : Fin d.numClasses) : ℕ :=
  ((d.classFinset i).filter fun x => d.index (x⁻¹ * d.rep k) = j).card

/-- The class-multiplication matrix `Mᵢ` of the `i`-th class, numbered by `d`. As in
`TauCeti.classMultMatrix`, the entry `(Mᵢ)ⱼₖ` is `aᵢₖⱼ`; that transposed index order is what makes
`Mᵢ` the matrix of multiplication by the `i`-th class sum on the centre of the group algebra, and
so what makes the central-character rows *left* eigenvectors of the family. -/
def classMultMatrix (i : Fin d.numClasses) :
    Matrix (Fin d.numClasses) (Fin d.numClasses) ℤ :=
  Matrix.of fun j k => (d.structureConstant i k j : ℤ)

@[simp]
theorem classMultMatrix_apply (i j k : Fin d.numClasses) :
    d.classMultMatrix i j k = (d.structureConstant i k j : ℤ) :=
  (rfl)

/-- The structure constants of `d`, tabulated: the `k`-th entry of the `j`-th entry of the `i`-th
entry is `aᵢⱼₖ`. This nested list is the whole input to the Dixon--Schneider algorithm for `G`,
and, unlike the matrices it assembles, it can be compared with a literal by the kernel. -/
@[expose] def structureConstantTable : List (List (List ℕ)) :=
  (List.finRange d.numClasses).map fun i =>
    (List.finRange d.numClasses).map fun j =>
      (List.finRange d.numClasses).map fun k => d.structureConstant i j k

@[simp]
theorem length_structureConstantTable : d.structureConstantTable.length = d.numClasses := by
  simp [structureConstantTable]

/-- **The `i`-th row of the table** is the table of the structure constants with first index `i`.
Together with `List.getElem_map` and `List.getElem_finRange` this reduces a lookup at any depth:
in particular `simp` sends the depth-three entry `d.structureConstantTable[i][j][k]` to `aᵢⱼₖ`,
so no separate entry lemma is needed. -/
@[simp]
theorem getElem_structureConstantTable (i : ℕ) (hi : i < d.structureConstantTable.length) :
    d.structureConstantTable[i] =
      (List.finRange d.numClasses).map fun j =>
        (List.finRange d.numClasses).map fun k =>
          d.structureConstant ⟨i, d.length_structureConstantTable ▸ hi⟩ j k := by
  simp [structureConstantTable]

/-- Reading the tabulated structure constants at three valid indices recovers the corresponding
computed structure constant. This `getD` form is convenient when a whole literal table is rewritten
at once. -/
theorem getD_structureConstantTable (i j k : Fin d.numClasses) :
    (((d.structureConstantTable.getD i.val []).getD j.val []).getD k.val 0) =
      d.structureConstant i j k := by
  simp [List.getD_eq_getElem?_getD]

section OfClasses

-- Decidable equality is what lets the table below test membership in a class directly.
variable [DecidableEq G]

/-- The class-table counting formula for supplied lists `reps` of elements and `cls` of finite
sets: the entry indexed by `Cᵢ`, `Cⱼ` and `gₖ` counts the `x ∈ Cᵢ` with `x⁻¹ * gₖ ∈ Cⱼ`.
Membership is tested directly in the given sets, so evaluating the table never decides conjugacy.

When `reps` lists representatives of the conjugacy classes of a finite group and `cls` lists those
classes in the same order, this is the table of structure constants of the class algebra; for
class data `d` that is `TauCeti.ClassData.structureConstantTable_eq_ofClasses`. -/
@[expose] def structureConstantTableOfClasses {α : Type*} [Mul α] [Inv α] [DecidableEq α]
    (reps : List α) (cls : List (Finset α)) : List (List (List ℕ)) :=
  cls.map fun Ci => cls.map fun Cj => reps.map fun g => (Ci.filter fun x => x⁻¹ * g ∈ Cj).card

/-- **The structure constants, computed from the listed classes.** Together with
`TauCeti.ClassData.classes_eq_map_image` this turns the evaluation of
`TauCeti.ClassData.structureConstantTable` for a concrete group into conjugating the
representatives once and testing membership, which the kernel does far faster than searching for a
conjugator for every element. -/
theorem structureConstantTable_eq_ofClasses :
    d.structureConstantTable = structureConstantTableOfClasses d.reps d.classes := by
  rw [← d.map_rep_finRange]
  simp only [structureConstantTable, structureConstantTableOfClasses, classes, List.map_map]
  simp [Function.comp_def, structureConstant]

end OfClasses

end StructureConstants

end Executable

section ClassIndexed

-- The `ConjClasses`-indexed theory the results below compare with is stated under decidable
-- equality on `G`, from which Mathlib derives the decidable conjugacy. Assuming that same
-- hypothesis here is what makes the two sides of a comparison decide conjugacy the same way, so
-- that they are the one computation renumbered rather than two.
variable [Fintype G] [DecidableEq G]

/-- **The computed structure constants are the structure constants**: recording a factorization by
its first factor matches the single scan with the double scan of the definition. -/
theorem structureConstant_eq (i j k : Fin d.numClasses) :
    d.structureConstant i j k =
      TauCeti.structureConstant (d.classOf i) (d.classOf j) (d.classOf k) := by
  rw [d.classOf_eq_mk k, TauCeti.structureConstant_mk]
  refine Finset.card_bij'
    (fun x hx => (⟨⟨x, ?_⟩, ⟨x⁻¹ * d.rep k, ?_⟩⟩ :
      (d.classOf i).carrier × (d.classOf j).carrier))
    (fun p _ => (p.1 : G)) ?_ ?_ ?_ ?_
  · rw [← d.coe_classFinset i, Finset.mem_coe]
    exact (Finset.mem_filter.mp hx).1
  · rw [← d.coe_classFinset j, Finset.mem_coe]
    exact d.mem_classFinset.mpr (Finset.mem_filter.mp hx).2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    exact mul_inv_cancel_left _ _
  · intro p hp
    have h1 : (p.1 : G) ∈ d.classFinset i := by
      rw [← Finset.mem_coe, d.coe_classFinset i]; exact p.1.property
    have h2 : (p.2 : G) ∈ d.classFinset j := by
      rw [← Finset.mem_coe, d.coe_classFinset j]; exact p.2.property
    have hp' : (p.1 : G) * (p.2 : G) = d.rep k := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨h1, ?_⟩
    rw [← hp', inv_mul_cancel_left]
    exact d.mem_classFinset.mp h2
  · intro x _
    rfl
  · intro p hp
    have hp' : (p.1 : G) * (p.2 : G) = d.rep k := (Finset.mem_filter.mp hp).2
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (eq_inv_mul_iff_mul_eq.mpr hp').symm)

/-- **The numbered class-multiplication matrix is a renumbering of the class-indexed one.** Every
statement about `TauCeti.classMultMatrix` therefore transports to the numbered family. -/
theorem classMultMatrix_eq_submatrix (i : Fin d.numClasses) :
    d.classMultMatrix i =
      (TauCeti.classMultMatrix (d.classOf i)).submatrix d.equivConjClasses d.equivConjClasses := by
  ext j k
  rw [classMultMatrix_apply, Matrix.submatrix_apply, equivConjClasses_apply, equivConjClasses_apply,
    TauCeti.classMultMatrix_apply, structureConstant_eq]

/-- The numbered class-multiplication matrices commute pairwise, the centre of the group algebra
being commutative. -/
theorem classMultMatrix_commute (i j : Fin d.numClasses) :
    Commute (d.classMultMatrix i) (d.classMultMatrix j) := by
  simp only [Commute, SemiconjBy, classMultMatrix_eq_submatrix]
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    (TauCeti.classMultMatrix_commute (d.classOf i) (d.classOf j)).eq]

end ClassIndexed

/-! ### Transport along a multiplicative equivalence -/

section Map

variable {H K : Type*} [Group H] [Group K]

/-- **Class data transported along a multiplicative equivalence**: the images of the
representatives represent the classes of `H`, numbered in the same order. -/
@[expose] def map (e : G ≃* H) (d : ClassData G) : ClassData H where
  reps := d.reps.map e
  pairwise_not_isConj :=
    d.pairwise_not_isConj.map e fun _ _ hxy h => hxy (e.isConj_apply_iff.mp h)
  exists_isConj h := by
    obtain ⟨x, hx, hxh⟩ := d.exists_isConj (e.symm h)
    exact ⟨e x, List.mem_map_of_mem hx, by simpa using e.toMonoidHom.map_isConj hxh⟩

variable (e : G ≃* H) (d : ClassData G)

@[simp]
theorem reps_map : (d.map e).reps = d.reps.map e := (rfl)

/-- Transported class data numbers as many classes as the original. -/
@[simp]
theorem numClasses_map : (d.map e).numClasses = d.numClasses :=
  List.length_map _

/-- **The transported representatives are the images of the original ones**, in the same
order. -/
@[simp]
theorem rep_map (i : Fin (d.map e).numClasses) :
    (d.map e).rep i = e (d.rep (Fin.cast (d.numClasses_map e) i)) :=
  List.getElem_map _

/-- The class numbered `i` by the transported data is the image of the class numbered `i` by `d`
under the equivalence `MulEquiv.conjClassesEquiv` that `e` induces on conjugacy classes. -/
theorem classOf_map (i : Fin (d.map e).numClasses) :
    (d.map e).classOf i = e.conjClassesEquiv (d.classOf (Fin.cast (d.numClasses_map e) i)) := by
  rw [classOf_eq_mk, classOf_eq_mk, rep_map, MulEquiv.conjClassesEquiv_mk]

@[simp]
theorem map_refl : d.map (MulEquiv.refl G) = d :=
  ClassData.ext (List.map_id _)

/-- Transporting class data twice is transporting it along the composite equivalence. -/
@[simp]
theorem map_map (f : H ≃* K) : (d.map e).map f = d.map (e.trans f) :=
  ClassData.ext (List.map_map ..)

/-- Transporting class data along a multiplicative equivalence preserves the order of each
representative. -/
theorem orderOf_rep_map (i : Fin (d.map e).numClasses) :
    orderOf ((d.map e).rep i) = orderOf (d.rep (Fin.cast (d.numClasses_map e) i)) := by
  rw [rep_map, e.orderOf_eq]

/-- Transporting class data along a multiplicative equivalence preserves the centralizer index of
each representative. -/
theorem index_centralizer_rep_map (i : Fin (d.map e).numClasses) :
    (Subgroup.centralizer {(d.map e).rep i}).index =
      (Subgroup.centralizer {d.rep (Fin.cast (d.numClasses_map e) i)}).index := by
  rw [rep_map, ← Set.image_singleton, ← MulEquiv.map_centralizer e,
    Subgroup.index_map_equiv]

/-- Transporting class data along a multiplicative equivalence restricts `e` to a multiplicative
equivalence between the centralizers of corresponding representatives. -/
def centralizerRepMapEquiv (i : Fin (d.map e).numClasses) :
    Subgroup.centralizer {d.rep (Fin.cast (d.numClasses_map e) i)} ≃*
      Subgroup.centralizer {(d.map e).rep i} :=
  e.centralizerMap (by rw [rep_map, Set.image_singleton])

/-- The centralizer isomorphism `TauCeti.ClassData.centralizerRepMapEquiv` acts as `e` on
underlying elements. -/
@[simp]
theorem coe_centralizerRepMapEquiv_apply (i : Fin (d.map e).numClasses)
    (x : Subgroup.centralizer {d.rep (Fin.cast (d.numClasses_map e) i)}) :
    ((d.centralizerRepMapEquiv e i x : Subgroup.centralizer {(d.map e).rep i}) : H) = e x :=
  MulEquiv.centralizerMap_apply_coe ..

/-- The inverse of `TauCeti.ClassData.centralizerRepMapEquiv` acts as `e.symm` on underlying
elements. -/
@[simp]
theorem coe_centralizerRepMapEquiv_symm_apply (i : Fin (d.map e).numClasses)
    (y : Subgroup.centralizer {(d.map e).rep i}) :
    (((d.centralizerRepMapEquiv e i).symm y :
      Subgroup.centralizer {d.rep (Fin.cast (d.numClasses_map e) i)}) : G) = e.symm y :=
  MulEquiv.centralizerMap_symm_apply_coe ..

/-- Transporting class data along a multiplicative equivalence preserves the centralizer order of
each representative. -/
theorem card_centralizer_rep_map (i : Fin (d.map e).numClasses) :
    Nat.card (Subgroup.centralizer {(d.map e).rep i}) =
      Nat.card (Subgroup.centralizer {d.rep (Fin.cast (d.numClasses_map e) i)}) :=
  Nat.card_congr (d.centralizerRepMapEquiv e i).symm.toEquiv

section Executable

variable [DecidableRel (IsConj : G → G → Prop)] [DecidableRel (IsConj : H → H → Prop)]

/-- **Transported class data numbers the image of an element as `d` numbers the element.** -/
@[simp]
theorem index_map (g : G) :
    (d.map e).index (e g) = Fin.cast (d.numClasses_map e).symm (d.index g) := by
  rw [index_eq_iff, rep_map, Fin.cast_cast, Fin.cast_eq_self, e.isConj_apply_iff]
  exact d.isConj_rep_index g

/-- The power map of transported class data is that of `d`: the image of `g ^ n` is numbered as
`g ^ n` is. Stated for `e g ^ n`, the `simp` normal form of `e (g ^ n)`. -/
@[simp]
theorem index_map_pow (g : G) (n : ℕ) :
    (d.map e).index (e g ^ n) = Fin.cast (d.numClasses_map e).symm (d.index (g ^ n)) := by
  rw [← map_pow, index_map]

/-- The inverse map of transported class data is that of `d`: the image of `g⁻¹` is numbered as
`g⁻¹` is. Stated for `(e g)⁻¹`, the `simp` normal form of `e g⁻¹`. -/
@[simp]
theorem index_map_inv (g : G) :
    (d.map e).index (e g)⁻¹ = Fin.cast (d.numClasses_map e).symm (d.index g⁻¹) := by
  rw [← map_inv, index_map]

/-- The integer-power map of transported class data is that of `d`: the image of `g ^ z` is
numbered as `g ^ z` is. Stated for `e g ^ z`, the `simp` normal form of `e (g ^ z)`. -/
@[simp]
theorem index_map_zpow (g : G) (z : ℤ) :
    (d.map e).index (e g ^ z) = Fin.cast (d.numClasses_map e).symm (d.index (g ^ z)) := by
  rw [← map_zpow, index_map]

/-- **The numbering of the classes of `H` by transported class data** is the numbering by `d`
followed by the equivalence `MulEquiv.conjClassesEquiv` that `e` induces on conjugacy classes. -/
theorem equivConjClasses_map :
    (d.map e).equivConjClasses =
      (finCongr (d.numClasses_map e)).trans (d.equivConjClasses.trans e.conjClassesEquiv) := by
  ext i
  simp [classOf_map]

/-- **The classes of transported class data are the images of the classes of `d`.** In
particular they have the same sizes, by `Finset.card_map`. -/
@[simp]
theorem classFinset_map [Fintype G] [Fintype H] (i : Fin (d.map e).numClasses) :
    (d.map e).classFinset i =
      (d.classFinset (Fin.cast (d.numClasses_map e) i)).map (e : G ≃ H).toEmbedding := by
  ext h
  obtain ⟨g, rfl⟩ := e.surjective h
  simp [Fin.ext_iff]

end Executable

end Map

end ClassData

end TauCeti
