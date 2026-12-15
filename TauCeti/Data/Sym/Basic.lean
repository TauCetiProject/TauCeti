/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Sym.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Fintype.Fiber

/-!
# Basic lemmas for symmetric powers

This file records small API extensions for Mathlib's symmetric powers, and the map
`Sym.ofFn` reading an ordered `n`-tuple `f : Fin n → α` as an unordered one.

`ofFn` presents `Sym α n` as a quotient of `Fin n → α`: it is surjective, and its fibres are the
orbits of the permutation action, by `Sym.ofFn_eq_ofFn_iff`. Nothing here is topological;
`TauCeti/Topology/Sym/Basic.lean` uses this to give `Sym α n` the quotient topology coinduced along
`ofFn`.

## Main declarations

* `Sym.ofFn`: the ordered tuple `f : Fin n → α` read as a point of `Sym α n`, and
  `Sym.ofFn_surjective`, that every unordered tuple arises this way.
* `Sym.fin_two_two_cases` and `Sym.fin_two_three_cases`: the unordered pairs and triples over
  `Fin 2`, listed as values of `Sym.ofFn`.
* `Sym.map_ofFn`, `Sym.map_comp_ofFn` and `Sym.ofFn_fin_append`: `ofFn` intertwines
  postcomposition with `Sym.map`, and concatenation of ordered tuples with `Sym.append`.
* `Sym.ofFn_eq_ofFn_iff`: two ordered tuples have the same underlying unordered tuple exactly when
  one is a reindexing of the other by a permutation.
* `Sym.rel_coe_ofFn_iff`: an unordered tuple is matched to `ofFn f` by a relation, in the sense of
  `Multiset.Rel`, exactly when it is `ofFn g` for an ordered tuple `g` related to `f` entrywise.
* `Sym.count_coe_ofFn`: the multiplicity of a value in an unordered tuple is the number of entries
  of the ordered tuple taking that value.
* `Sym.sum_single_eq_sum_single_iff`: two ordered tuples have the same letter counts
  `∑ₜ single (f t) 1` exactly when they have the same underlying unordered tuple.
* `Sym.sortEquiv`: in a linear order, sorting identifies the unordered `n`-tuples with the
  monotone ordered ones, the inverse being `Sym.ofFn`.
* `Sym.basepointDivisor` is the set of unordered tuples containing a fixed point;
  `Sym.range_cons` identifies it with the range of adjoining that point.
* `TauCeti.symFinTwoEquiv`: an unordered `d`-tuple over `Fin 2` is determined by how many of its
  entries are `0`, so there are `d + 1` of them.
-/

public section

namespace Sym

variable {X Y : Type*} {d e : ℕ}

/-- Mapping a function over an appended symmetric-power point is the append of the mapped
symmetric-power points. -/
@[simp]
theorem map_append (f : X → Y) (s : Sym X d) (t : Sym X e) :
    Sym.map f (s.append t) = (Sym.map f s).append (Sym.map f t) :=
  Subtype.ext <| by simp [Multiset.map_add]

variable {α β : Type*} {m n : ℕ}

/-! ### Ordered tuples as unordered ones -/

/-- The ordered `n`-tuple `f : Fin n → α` read as an unordered `n`-tuple.

This is Mathlib's quotient map `Sym.ofVector` precomposed with `List.Vector.ofFn`; the `Fin n → α`
form is the one that carries a product topology, so it is the map that `Sym α n` carries the
quotient topology along in `TauCeti/Topology/Sym/Basic.lean`. -/
def ofFn (f : Fin n → α) : Sym α n :=
  Sym.ofVector (List.Vector.ofFn f)

/-- The multiset underlying `ofFn f` is the list of values of `f`. -/
@[simp]
theorem coe_ofFn (f : Fin n → α) : (ofFn f : Multiset α) = ↑(List.ofFn f) :=
  congrArg _ (List.Vector.toList_ofFn f)

/-- The multiplicity of a value in `ofFn f` is the number of entries of `f` equal to it. -/
theorem count_coe_ofFn [DecidableEq α] (f : Fin n → α) (a : α) :
    Multiset.count a (ofFn f : Multiset α) = (Finset.univ.filter fun i => f i = a).card := by
  simp

/-- The points of `ofFn f` are exactly the values of `f`. -/
@[simp]
theorem mem_ofFn {a : α} {f : Fin n → α} : a ∈ ofFn f ↔ ∃ i, f i = a := by
  rw [← Sym.mem_coe, coe_ofFn]
  simp

/-- An ordered tuple has no repeated entries exactly when it is injective. -/
theorem nodup_coe_ofFn_iff {f : Fin n → α} :
    (ofFn f : Multiset α).Nodup ↔ Function.Injective f := by
  rw [coe_ofFn, Multiset.coe_nodup, List.nodup_ofFn]

/-- Every unordered `n`-tuple is the image of an ordered one: `ofFn` is the quotient map
presenting `Sym α n` as a quotient of `Fin n → α`. -/
theorem ofFn_surjective : Function.Surjective (ofFn : (Fin n → α) → Sym α n) := by
  rintro ⟨s, hs⟩
  obtain ⟨f, hf⟩ := Multiset.exists_map_univ_eq (X := Fin n) s (hs.trans (Fintype.card_fin n).symm)
  exact ⟨f, Sym.coe_injective (by rw [coe_ofFn, ← Fin.univ_val_map, hf, Sym.coe_mk])⟩

/-- **The unordered pairs over `Fin 2`** are `{0, 0}`, `{0, 1}` and `{1, 1}`. -/
theorem fin_two_two_cases (s : Sym (Fin 2) 2) :
    s = ofFn ![0, 0] ∨ s = ofFn ![0, 1] ∨ s = ofFn ![1, 1] := by
  obtain ⟨p, rfl⟩ := ofFn_surjective s
  simp only [← Sym.coe_inj, coe_ofFn]
  revert p
  decide

/-- **The unordered triples over `Fin 2`** are `{0, 0, 0}`, `{0, 0, 1}`, `{0, 1, 1}` and
`{1, 1, 1}`. -/
theorem fin_two_three_cases (s : Sym (Fin 2) 3) :
    s = ofFn ![0, 0, 0] ∨ s = ofFn ![0, 0, 1] ∨ s = ofFn ![0, 1, 1] ∨ s = ofFn ![1, 1, 1] := by
  obtain ⟨p, rfl⟩ := ofFn_surjective s
  simp only [← Sym.coe_inj, coe_ofFn]
  revert p
  decide

/-- Prepending a point to an ordered tuple adjoins it to the unordered one. -/
@[simp]
theorem ofFn_cons (a : α) (f : Fin n → α) : ofFn (Fin.cons a f) = a ::ₛ ofFn f :=
  Subtype.ext <| by simp [Sym.coe_cons, List.ofFn_succ]

/-- An ordered one-point tuple is the singleton `Sym.oneEquiv` of its entry. -/
theorem ofFn_eq_oneEquiv (f : Fin 1 → α) : ofFn f = Sym.oneEquiv (f 0) :=
  Sym.coe_injective <| by simp [List.ofFn_succ]

/-- Applying a function to every entry of an ordered tuple applies it to every point of the
unordered one. -/
@[simp]
theorem map_ofFn (f : α → β) (g : Fin n → α) : Sym.map f (ofFn g) = ofFn (f ∘ g) :=
  Sym.coe_injective <| by simp [Sym.coe_map]

/-- The compatibility of `Sym.map` with `ofFn`, as an equality of maps out of ordered tuples. -/
theorem map_comp_ofFn (f : α → β) :
    (Sym.map f : Sym α n → Sym β n) ∘ ofFn = ofFn ∘ Pi.map fun _ : Fin n => f :=
  funext (map_ofFn f)

/-- The range of the map on symmetric powers consists of the unordered tuples whose every point
lies in the range of the original map. -/
theorem mem_range_map (f : α → β) {w : Sym β n} :
    w ∈ Set.range (Sym.map f) ↔ ∀ b ∈ w, b ∈ Set.range f := by
  refine ⟨?_, fun hw => ?_⟩
  · rintro ⟨s, rfl⟩ b hb
    obtain ⟨a, -, rfl⟩ := Sym.mem_map.1 hb
    exact Set.mem_range_self a
  · choose g hg using fun b : {b // b ∈ w} => hw b b.property
    exact ⟨Sym.map g w.attach,
      (Sym.map_map _ _ _).trans ((Sym.map_congr rfl fun b _ => hg b).trans w.attach_map_coe)⟩

/-- Concatenating two ordered tuples adjoins the two unordered ones. -/
@[simp]
theorem ofFn_fin_append (f : Fin m → α) (g : Fin n → α) :
    ofFn (Fin.append f g) = (ofFn f).append (ofFn g) :=
  Sym.coe_injective <| by simp [Sym.coe_append, List.ofFn_fin_append]

/-! ### The fibres of the quotient map -/

/-- Reindexing an ordered tuple by a permutation leaves the underlying unordered tuple unchanged. -/
theorem ofFn_comp_perm (σ : Equiv.Perm (Fin n)) (f : Fin n → α) : ofFn (f ∘ σ) = ofFn f :=
  Sym.coe_injective <| by simpa using Multiset.coe_eq_coe.2 (σ.ofFn_comp_perm f)

/-- Two ordered tuples have the same underlying unordered tuple exactly when one is a reindexing
of the other: the fibres of `ofFn` are the orbits of the permutation action. -/
theorem ofFn_eq_ofFn_iff {f g : Fin n → α} :
    ofFn f = ofFn g ↔ ∃ σ : Equiv.Perm (Fin n), f ∘ σ = g := by
  refine ⟨fun h => ?_, ?_⟩
  · -- the two tuples take the same multiset of values, so they differ by a permutation
    refine Function.exists_perm_of_map_univ_eq ?_
    rw [Fin.univ_val_map, Fin.univ_val_map, ← coe_ofFn, ← coe_ofFn, h]
  · rintro ⟨σ, rfl⟩
    exact (ofFn_comp_perm σ f).symm

/-! ### Matchings -/

/-- **Matchings with an ordered tuple.** An unordered tuple `s` is matched to `ofFn f` by a
relation `r`, in the sense of `Multiset.Rel`, exactly when `s = ofFn g` for an ordered tuple `g`
whose entries are related to those of `f` index by index. -/
theorem rel_coe_ofFn_iff {r : α → β → Prop} {f : Fin n → α} {s : Sym β n} :
    Multiset.Rel r (ofFn f : Multiset α) s ↔ ∃ g : Fin n → β, ofFn g = s ∧ ∀ i, r (f i) (g i) := by
  induction n with
  | zero =>
    refine ⟨fun _ => ⟨Fin.elim0, Subsingleton.elim _ _, fun i => i.elim0⟩, fun _ => ?_⟩
    rw [Sym.eq_nil_of_card_zero s]
    simp
  | succ n ih =>
    rw [← Fin.cons_self_tail f, ofFn_cons, Sym.coe_cons, Multiset.rel_cons_left]
    constructor
    · rintro ⟨b, t, hb, ht, hs⟩
      have hcard : Multiset.card t = n := by
        have := congrArg Multiset.card hs
        rw [Sym.card_coe, Multiset.card_cons] at this
        omega
      obtain ⟨g, hg, hfg⟩ := (ih (s := ⟨t, hcard⟩)).1 ht
      refine ⟨Fin.cons b g, Sym.coe_injective ?_, Fin.cases hb hfg⟩
      rw [ofFn_cons, Sym.coe_cons, hg, hs]
      rfl
    · rintro ⟨g, rfl, hfg⟩
      refine ⟨g 0, ofFn (Fin.tail g), hfg 0, ih.2 ⟨Fin.tail g, rfl, fun i => hfg i.succ⟩, ?_⟩
      rw [← Sym.coe_cons, ← ofFn_cons, Fin.cons_self_tail]

/-! ### Letter counts -/

/-- Two ordered tuples have the same letter counts exactly when they have the same underlying
unordered tuple. -/
theorem sum_single_eq_sum_single_iff {f g : Fin n → α} :
    (∑ t, Finsupp.single (f t) 1 : α →₀ ℕ) = ∑ t, Finsupp.single (g t) 1 ↔ ofFn f = ofFn g := by
  classical
  refine ⟨fun h => Sym.coe_injective (Multiset.ext.mpr fun a => ?_),
    fun h => Finsupp.ext fun a => ?_⟩
  · simpa only [count_coe_ofFn, Finsupp.sum_single_one_apply, Nat.cast_id] using
      DFunLike.congr_fun h a
  · simpa only [count_coe_ofFn, Finsupp.sum_single_one_apply, Nat.cast_id] using
      congrArg (fun s : Sym α n => Multiset.count a (s : Multiset α)) h

/-! ### Sorting unordered tuples -/

section Sorting

variable [LinearOrder α]

/-- The entries of an unordered tuple, listed in increasing order. -/
private def sortFn (s : Sym α n) : Fin n → α :=
  fun j => (s : Multiset α).sort[(j : ℕ)]'(by simp)

private theorem ofFn_sortFn (s : Sym α n) : List.ofFn (sortFn s) = (s : Multiset α).sort :=
  List.ext_getElem (by simp) fun k _ _ => by rw [List.getElem_ofFn, sortFn]

private theorem monotone_sortFn (s : Sym α n) : Monotone (sortFn s) := by
  rw [← List.sortedLE_ofFn_iff, ofFn_sortFn]
  exact (Multiset.pairwise_sort _ _).sortedLE

/-- **Sorting an unordered tuple.** In a linear order, listing the entries of an unordered
`n`-tuple in increasing order identifies `Sym α n` with the monotone ordered `n`-tuples; the
inverse forgets the order, through `Sym.ofFn`. -/
def sortEquiv : Sym α n ≃ {f : Fin n → α // Monotone f} where
  toFun s := ⟨sortFn s, monotone_sortFn s⟩
  invFun f := ofFn f
  left_inv s := Sym.coe_injective (by rw [coe_ofFn, ofFn_sortFn, Multiset.sort_eq])
  right_inv f := Subtype.ext <| List.ofFn_injective <| by
    -- A monotone tuple is the sorted listing of its entries.
    rw [ofFn_sortFn, coe_ofFn]
    exact List.Perm.eq_of_sortedLE (Multiset.pairwise_sort _ _).sortedLE f.property.sortedLE_ofFn
      (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))

/-- The sorted tuple of `s` lists the entries of `s` in increasing order. -/
theorem coe_sortEquiv_apply (s : Sym α n) (j : Fin n) :
    (sortEquiv s : Fin n → α) j = (Multiset.sort (s : Multiset α))[(j : ℕ)]'(by simp) :=
  (rfl)

/-- The inverse of sorting forgets the order of a monotone tuple. -/
@[simp]
theorem sortEquiv_symm_apply (f : {f : Fin n → α // Monotone f}) :
    sortEquiv.symm f = ofFn (f : Fin n → α) :=
  (rfl)

/-- Forgetting the order of the sorted tuple of `s` gives back `s`. -/
@[simp]
theorem ofFn_sortEquiv_apply (s : Sym α n) : ofFn (sortEquiv s : Fin n → α) = s :=
  sortEquiv.symm_apply_apply s

/-- Sorting the entries of a monotone tuple gives back the tuple. -/
@[simp]
theorem sortEquiv_ofFn {f : Fin n → α} (hf : Monotone f) : (sortEquiv (ofFn f) : Fin n → α) = f :=
  congrArg Subtype.val (sortEquiv.apply_symm_apply ⟨f, hf⟩)

end Sorting

/-! ### Adjoining a fixed point -/

/-- The divisor of unordered tuples containing the fixed point `a`. -/
def basepointDivisor (a : α) : Set (Sym α n) := {s | a ∈ s}

@[simp]
theorem mem_basepointDivisor {a : α} {s : Sym α n} :
    s ∈ basepointDivisor a ↔ a ∈ s := Iff.rfl

/-- No unordered tuple of length zero contains a point. -/
@[simp]
theorem basepointDivisor_zero (a : α) : (basepointDivisor a : Set (Sym α 0)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun s => by simp [Sym.eq_nil_of_card_zero s]

/-- The only one-point unordered tuple containing the point `a` is the singleton `{a}`. -/
@[simp]
theorem basepointDivisor_one (a : α) :
    (basepointDivisor a : Set (Sym α 1)) = {Sym.oneEquiv a} := by
  ext s
  obtain ⟨b, rfl⟩ := Sym.oneEquiv.surjective s
  rw [mem_basepointDivisor, Set.mem_singleton_iff, Sym.oneEquiv.apply_eq_iff_eq]
  -- `simp` reads off the single point of `Sym.oneEquiv b`, leaving `a = b ↔ b = a`
  simp [eq_comm]

/-- The unordered `(n + 1)`-tuples obtained by adjoining the point `a` are exactly those that
contain `a`. -/
@[simp]
theorem range_cons (a : α) :
    Set.range (Sym.cons a : Sym α n → Sym α (n + 1)) = basepointDivisor a := by
  ext s
  exact ⟨fun ⟨t, ht⟩ => ht ▸ Sym.mem_cons_self a t,
    fun hs => (Sym.exists_cons_of_mem hs).imp fun _ => Eq.symm⟩

end Sym

namespace TauCeti

/-! ### Unordered tuples over a two-element type -/

/-- **A multiset of size `d` over `Fin 2` is determined by how many of its entries are `0`**, and
that count can be anything from `0` to `d`: the two counts sum to `d`, so the pair of them runs
over the antidiagonal of `d`.  This is the rank-two instance of the count
`#(Sym α d) = (#α + d - 1).choose d`. -/
noncomputable def symFinTwoEquiv (d : ℕ) : Sym (Fin 2) d ≃ Fin (d + 1) :=
  (Sym.equivNatSumOfFintype (Fin 2) d).trans <|
    ((finTwoArrowEquiv ℕ).subtypeEquiv fun _ => by
      simp [Fin.sum_univ_two, Finset.mem_antidiagonal]).trans
        (Finset.Nat.antidiagonalEquivFin d)

/-- `TauCeti.symFinTwoEquiv` is the number of entries equal to `0`. -/
@[simp]
theorem coe_symFinTwoEquiv_apply (d : ℕ) (s : Sym (Fin 2) d) :
    (symFinTwoEquiv d s : ℕ) = Multiset.count 0 (s : Multiset (Fin 2)) := (rfl)

/-- The inverse of `TauCeti.symFinTwoEquiv` spelled out: `i` many `0`s and `d - i` many `1`s. -/
@[simp]
theorem coe_symFinTwoEquiv_symm_apply (d : ℕ) (i : Fin (d + 1)) :
    (((symFinTwoEquiv d).symm i : Sym (Fin 2) d) : Multiset (Fin 2))
      = Multiset.replicate (i : ℕ) 0 + Multiset.replicate (d - (i : ℕ)) 1 := by
  simp [symFinTwoEquiv, Fin.sum_univ_two, Multiset.nsmul_singleton]

end TauCeti
