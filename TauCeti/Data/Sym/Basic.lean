/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.FinRange
import Mathlib.Data.Multiset.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Fintype.Fiber.Basic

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
* `Sym.finite_setOf_ofFn_eq`: an unordered tuple has finitely many orderings.
* `Sym.rel_coe_ofFn_iff`: an unordered tuple is matched to `ofFn f` by a relation, in the sense of
  `Multiset.Rel`, exactly when it is `ofFn g` for an ordered tuple `g` related to `f` entrywise.
* `Sym.count_coe_ofFn`: the multiplicity of a value in an unordered tuple is the number of entries
  of the ordered tuple taking that value.
* `Sym.sum_single_eq_sum_single_iff`: two ordered tuples have the same letter counts
  `∑ₜ single (f t) 1` exactly when they have the same underlying unordered tuple, and
  `Sym.sum_single_eq_sum_single_iff_exists_perm`: exactly when one is a reindexing of the other by
  a permutation.
* `Sym.monotoneEquiv`: over a linear order, `ofFn` restricts to an equivalence between the weakly
  increasing words `Fin n → α` and `Sym α n`, inverted by sorting (`Sym.ofFn_monotoneEquiv_symm`).
  `Sym.monotoneEquiv_symm_ofFn` computes the inverse on a tuple presented by `Sym.ofFn`.
* `Sym.apply_rev_eq_of_map_ofFn_eq`: if an antitone map carries the letters of a weakly increasing
  word to those of another one, it carries the first word, read backwards, to the second.
* `Sym.basepointDivisor` is the set of unordered tuples containing a fixed point;
  `Sym.range_cons` identifies it with the range of adjoining that point.
* `Sym.exists_apply_notMem`: an unordered tuple misses some value of an injective map out of an
  infinite type.
* `Sym.exists_eq_cons_of_coe_le`: an unordered `(n + 1)`-tuple containing an `n`-tuple `s` is
  `w ::ₛ s` for some point `w`.
* `Sym.mem_oneEquiv` and `Sym.cons_eq_append_oneEquiv`: the one-point tuple `Sym.oneEquiv x`
  has the single point `x`, and adjoining a point is appending its one-point tuple.
* `Sym.exists_eq_append_of_coe_le`: an unordered `(n + k)`-tuple containing an `n`-tuple `s` is
  `s.append r` for some `k`-tuple `r`.
* `Sym.nodup_of_forall_mem_iff` and `Sym.eq_of_forall_mem_iff`: an unordered `n`-tuple whose
  points are those of a set `t` of `n` points lists each point once, so is determined by `t`.
* `TauCeti.symFinTwoEquiv`: an unordered `d`-tuple over `Fin 2` is determined by how many of its
  entries are `0`, so there are `d + 1` of them. By `TauCeti.symFinTwoEquiv_map_rev`, exchanging
  the two letters reverses this number. By `TauCeti.prod_map_symFinTwoEquiv_symm`, a function `f`
  has the product `f 0 ^ i * f 1 ^ (d - i)` over the tuple with `i` entries `0`.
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

/-- The only point of the one-point tuple `Sym.oneEquiv x` is `x`. -/
theorem mem_oneEquiv {a x : α} : a ∈ Sym.oneEquiv x ↔ a = x := by
  simp [Sym.oneEquiv_apply]

/-- Adjoining a point `a` to `s` is appending the one-point tuple `Sym.oneEquiv a`. -/
theorem cons_eq_append_oneEquiv (a : α) (s : Sym α n) : a ::ₛ s = s.append (Sym.oneEquiv a) :=
  Sym.coe_injective (by rw [Sym.coe_cons, Sym.coe_append, Sym.oneEquiv_apply, Sym.coe_mk,
    Multiset.add_comm, Multiset.singleton_add])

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

/-- The constant ordered tuple with value `a` is the unordered tuple of `n` copies of `a`. -/
theorem ofFn_const (a : α) : ofFn (fun _ : Fin n => a) = replicate n a :=
  Sym.coe_injective <| by simp [List.ofFn_const, Sym.coe_replicate, Multiset.coe_replicate]

/-- Mapping a function over `n` copies of `a` gives `n` copies of its value at `a`. -/
@[simp]
theorem map_replicate (f : α → β) (a : α) : Sym.map f (replicate n a) = replicate n (f a) :=
  Sym.coe_injective <| by simp [Sym.coe_map, Sym.coe_replicate, Multiset.map_replicate]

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

/-- An unordered tuple has finitely many orderings, also when the type of entries is infinite. -/
theorem finite_setOf_ofFn_eq (s : Sym α n) : {f : Fin n → α | ofFn f = s}.Finite := by
  rw [← Set.finite_coe_iff, Set.coe_ofPred]
  simpa only [Fin.univ_val_map, ← coe_ofFn, coe_inj] using
    Multiset.finite_subtype_map_univ_eq (X := Fin n) (s : Multiset α)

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

/-- Two ordered tuples have the same letter counts exactly when one is a reindexing of the other by
a permutation. -/
theorem sum_single_eq_sum_single_iff_exists_perm {f g : Fin n → α} :
    (∑ t, Finsupp.single (f t) 1 : α →₀ ℕ) = ∑ t, Finsupp.single (g t) 1 ↔
      ∃ σ : Equiv.Perm (Fin n), f ∘ σ = g :=
  sum_single_eq_sum_single_iff.trans ofFn_eq_ofFn_iff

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

/-- An unordered tuple misses some value of an injective map out of an infinite type. -/
theorem exists_apply_notMem [Infinite α] {f : α → β} (hf : Function.Injective f) (s : Sym β n) :
    ∃ a, f a ∉ s := by
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (((s : Multiset β).toFinset).preimage f hf.injOn)
  exact ⟨a, fun h => ha (by simpa using h)⟩

/-- If adjoining the point `b` to a tuple `s` not containing `a` gives a tuple containing `a`,
then `b = a`. -/
theorem eq_of_cons_mem_basepointDivisor {a b : α} {s : Sym α n} (ha : a ∉ s)
    (h : b ::ₛ s ∈ basepointDivisor a) : b = a :=
  ((Sym.mem_cons.1 h).resolve_right ha).symm

/-- If adjoining `k` copies of the point `b` to a tuple `s` not containing `a` gives a tuple
containing `a`, then `b = a`. -/
theorem eq_of_replicate_append_mem_basepointDivisor {a b : α} {k : ℕ} {s : Sym α n} (ha : a ∉ s)
    (h : (Sym.replicate k b).append s ∈ basepointDivisor a) : b = a :=
  ((Sym.mem_replicate.1 ((Sym.mem_append_iff.1 h).resolve_right ha)).2).symm

/-- An unordered `(n + 1)`-tuple `t` containing an `n`-tuple `s`, with multiplicity, is obtained
from `s` by adjoining one point. -/
theorem exists_eq_cons_of_coe_le {s : Sym α n} {t : Sym α (n + 1)}
    (h : (s : Multiset α) ≤ t) : ∃ w, t = w ::ₛ s := by
  classical
  obtain ⟨w, hw⟩ := Multiset.card_eq_one.1
    (show Multiset.card ((t : Multiset α) - (s : Multiset α)) = 1 by
      rw [Multiset.card_sub h, Sym.card_coe, Sym.card_coe]
      omega)
  refine ⟨w, Sym.coe_injective ?_⟩
  rw [Sym.coe_cons, ← add_tsub_cancel_of_le h, hw, ← Multiset.singleton_add, add_comm]

/-- An unordered `(n + k)`-tuple `t` containing an `n`-tuple `s`, with multiplicity, is obtained
from `s` by appending a `k`-tuple. -/
theorem exists_eq_append_of_coe_le {k : ℕ} {s : Sym α n} {t : Sym α (n + k)}
    (h : (s : Multiset α) ≤ t) : ∃ r : Sym α k, t = s.append r := by
  classical
  have hcard : Multiset.card ((t : Multiset α) - (s : Multiset α)) = k := by
    rw [Multiset.card_sub h, Sym.card_coe, Sym.card_coe, Nat.add_sub_cancel_left]
  refine ⟨Sym.mk _ hcard, Sym.coe_injective ?_⟩
  rw [Sym.coe_append, Sym.coe_mk, add_tsub_cancel_of_le h]

/-! ### Unordered tuples listing a set of points -/

/-- An unordered `n`-tuple whose points are those of a set of `n` points lists each of them once. -/
theorem nodup_of_forall_mem_iff {s : Sym α n} {t : Set α} (hs : ∀ a, a ∈ s ↔ a ∈ t)
    (ht : t.ncard = n) : (s : Multiset α).Nodup := by
  classical
  rw [← Multiset.toFinset_card_eq_card_iff_nodup, Sym.card_coe, ← Set.ncard_coe_finset]
  refine (congrArg Set.ncard ?_).trans ht
  ext a
  simp [hs]

/-- Two unordered `n`-tuples whose points are those of the same set of `n` points are equal. -/
theorem eq_of_forall_mem_iff {s s' : Sym α n} {t : Set α} (hs : ∀ a, a ∈ s ↔ a ∈ t)
    (hs' : ∀ a, a ∈ s' ↔ a ∈ t) (ht : t.ncard = n) : s = s' :=
  Sym.coe_injective <| (Multiset.Nodup.ext (nodup_of_forall_mem_iff hs ht)
    (nodup_of_forall_mem_iff hs' ht)).2 fun a => by rw [Sym.mem_coe, Sym.mem_coe, hs, hs']

section LinearOrder

variable [LinearOrder α]

/-- A weakly increasing word is determined by its multiset of letters. -/
theorem ofFn_injOn_monotone : {f : Fin n → α | Monotone f}.InjOn ofFn := by
  intro f hf g hg hfg
  have hfg : (List.ofFn f : Multiset α) = List.ofFn g := by
    rw [← coe_ofFn, ← coe_ofFn, hfg]
  exact List.ofFn_injective (List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr hf)
    (List.sortedLE_ofFn_iff.mpr hg) (Multiset.coe_eq_coe.mp hfg))

/-- Every multiset of `n` letters is that of a weakly increasing word, which lists it in sorted
order. -/
theorem exists_monotone_ofFn_eq (s : Sym α n) : ∃ f : Fin n → α, Monotone f ∧ ofFn f = s := by
  set l := (s : Multiset α).sort
  have hl : l.length = n := by rw [Multiset.length_sort]; exact s.property
  have hof : List.ofFn (fun i : Fin n => l.get (Fin.cast hl.symm i)) = l := by
    rw [← List.ofFn_congr hl, List.ofFn_get]
  refine ⟨fun i => l.get (Fin.cast hl.symm i), ?_, Sym.ext ?_⟩
  · rw [← List.sortedLE_ofFn_iff, hof]
    exact (Multiset.pairwise_sort (s : Multiset α) _).sortedLE
  · rw [coe_ofFn, hof, Multiset.sort_eq]

/-- **Weakly increasing words are multisets**: reading a weakly increasing word `Fin n → α` as the
multiset of its letters is an equivalence onto `Sym α n`. -/
noncomputable def monotoneEquiv (α : Type*) [LinearOrder α] (n : ℕ) :
    {f : Fin n → α // Monotone f} ≃ Sym α n :=
  Equiv.ofBijective (fun f => ofFn f.val)
    ⟨fun f g h => Subtype.ext (ofFn_injOn_monotone f.property g.property h), fun s =>
      let ⟨f, hf, hfs⟩ := exists_monotone_ofFn_eq s
      ⟨⟨f, hf⟩, hfs⟩⟩

/-- `Sym.monotoneEquiv` reads a weakly increasing word as the multiset of its letters. -/
@[simp]
theorem monotoneEquiv_apply (f : {f : Fin n → α // Monotone f}) :
    monotoneEquiv α n f = ofFn f.val :=
  (rfl)

/-- The weakly increasing word listing an unordered tuple `s` has the letters of `s`. -/
@[simp]
theorem ofFn_monotoneEquiv_symm (s : Sym α n) : ofFn ((monotoneEquiv α n).symm s).val = s := by
  rw [← monotoneEquiv_apply, Equiv.apply_symm_apply]

/-- The word listing an unordered tuple through `Sym.monotoneEquiv` is weakly increasing. -/
theorem monotone_monotoneEquiv_symm (s : Sym α n) : Monotone ((monotoneEquiv α n).symm s).val :=
  ((monotoneEquiv α n).symm s).property

/-- The increasing enumeration of `ofFn z` is obtained by sorting the entries of `z`. -/
@[simp]
theorem monotoneEquiv_symm_ofFn (z : Fin n → α) :
    ((monotoneEquiv α n).symm (ofFn z)).val = z ∘ Tuple.sort z := by
  refine ofFn_injOn_monotone (monotone_monotoneEquiv_symm _) (Tuple.monotone_sort z) ?_
  rw [ofFn_comp_perm, ofFn_monotoneEquiv_symm]

/-- If an antitone map `φ` carries the letters of a weakly increasing word `f` to those of a weakly
increasing word `g`, then it carries `f` read backwards to `g`. For instance, a weakly increasing
word of integers whose multiset of letters is symmetric under negation is negated by reversal. -/
theorem apply_rev_eq_of_map_ofFn_eq [Preorder β] {f : Fin n → β} {g : Fin n → α} {φ : β → α}
    (hf : Monotone f) (hg : Monotone g) (hφ : Antitone φ) (h : Sym.map φ (ofFn f) = ofFn g)
    (i : Fin n) : φ (f i.rev) = g i := by
  have hmono : Monotone ((φ ∘ f) ∘ Fin.revPerm) := fun i j hij ↦
    hφ (hf (Fin.rev_le_rev.2 hij))
  have hrev : ofFn ((φ ∘ f) ∘ Fin.revPerm) = ofFn g := by rw [ofFn_comp_perm, ← map_ofFn, h]
  simpa only [Function.comp_apply, Fin.revPerm_apply] using
    congrFun (ofFn_injOn_monotone hmono hg hrev) i

end LinearOrder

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

/-- The product of the values of `f` over the unordered `d`-tuple with `i` entries `0` is
`f 0 ^ i * f 1 ^ (d - i)`. -/
theorem prod_map_symFinTwoEquiv_symm {M : Type*} [CommMonoid M] (f : Fin 2 → M) {d : ℕ}
    (i : Fin (d + 1)) :
    (((symFinTwoEquiv d).symm i : Multiset (Fin 2)).map f).prod =
      f 0 ^ (i : ℕ) * f 1 ^ (d - i : ℕ) := by
  simp

/-- If the unordered `d`-tuples over `Fin 2` are listed by the number `j` of their entries `1`, the
product of the values of `f` over the `j`-th one is `f 0 ^ (d - j) * f 1 ^ j`. -/
theorem prod_map_symFinTwoEquiv_trans_revPerm_symm {M : Type*} [CommMonoid M] (f : Fin 2 → M)
    {d : ℕ} (j : Fin (d + 1)) :
    ((((symFinTwoEquiv d).trans Fin.revPerm).symm j : Multiset (Fin 2)).map f).prod =
      f 0 ^ (d - j : ℕ) * f 1 ^ (j : ℕ) := by
  rw [Equiv.symm_trans_apply, Fin.revPerm_symm, Fin.revPerm_apply, prod_map_symFinTwoEquiv_symm,
    Fin.val_rev, Nat.add_sub_add_right, Nat.sub_sub_self (Nat.lt_succ_iff.1 j.isLt)]

/-- Exchanging the letters `0` and `1` of an unordered `d`-tuple with `i` entries `0` gives the one
with `d - i` entries `0`. -/
@[simp]
theorem map_rev_symFinTwoEquiv_symm (d : ℕ) (i : Fin (d + 1)) :
    ((symFinTwoEquiv d).symm i).map Fin.rev = (symFinTwoEquiv d).symm i.rev := by
  apply Subtype.ext
  have h := Nat.sub_sub_self (Nat.lt_succ_iff.1 i.isLt)
  simp [Multiset.map_replicate, h, add_comm]

/-- Exchanging the letters `0` and `1` of an unordered `d`-tuple reverses the number of its entries
equal to `0`. -/
@[simp]
theorem symFinTwoEquiv_map_rev (d : ℕ) (s : Sym (Fin 2) d) :
    symFinTwoEquiv d (s.map Fin.rev) = (symFinTwoEquiv d s).rev := by
  rw [← Equiv.eq_symm_apply, ← map_rev_symFinTwoEquiv_symm, Equiv.symm_apply_apply]

/-- For `d = 1` the number of entries `1` of an unordered `d`-tuple over `Fin 2` is its only
entry. -/
theorem symFinTwoEquiv_one_trans_revPerm :
    (symFinTwoEquiv 1).trans Fin.revPerm = (Sym.oneEquiv.symm : Sym (Fin 2) 1 ≃ Fin 2) := by
  refine Equiv.ext fun s ↦ ?_
  obtain ⟨i, rfl⟩ := Sym.oneEquiv.surjective s
  ext
  rw [Equiv.symm_apply_apply, Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev,
    coe_symFinTwoEquiv_apply, Sym.oneEquiv_apply, Sym.coe_mk, Multiset.count_singleton]
  revert i
  decide

end TauCeti
