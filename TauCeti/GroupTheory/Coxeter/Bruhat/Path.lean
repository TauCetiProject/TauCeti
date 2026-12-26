/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
import Mathlib.Data.List.Sort

/-!
# Directed Bruhat paths

A path from `u` is determined by its list of right reflection labels, in traversal order.
`CoxeterSystem.IsBruhatPath` allows every edge of the directed Bruhat graph, including
jumps of more than one in Coxeter length. There are finitely many paths between fixed
endpoints even in infinite rank. Their lengths differ from the length difference of the
endpoints by a nonnegative even number, as needed for the powers in path formulas for
Kazhdan–Lusztig polynomials.

Right multiplication of the vertices by a simple reflection preserves orientation away
from edges bearing that label. It conjugates the remaining labels. This gives a
bijection for `CoxeterSystem.sublistBruhatPaths`, the sets of paths that follow a prescribed
list of available labels.

## References

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups* (2005), §§2.1, 5.3 and 5.5.
* M. J. Dyer, *Hecke algebras and shellings of Bruhat intervals* (1993), §§2–3.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {u v t : W} {p q : List W}

/-- The right label of the edge from `u` to `u * t` is `t`. -/
theorem bruhatStep_mul_right_iff :
    cs.BruhatStep u (u * t) ↔ cs.IsReflection t ∧ cs.length u < cs.length (u * t) := by
  rw [bruhatStep_iff]
  constructor
  · rintro ⟨a, ha, he, hl⟩
    refine ⟨?_, hl⟩
    simpa [← he, mul_assoc] using ha.conj u⁻¹
  · rintro ⟨ht, hl⟩
    exact ⟨_, ht.conj u, by simp [mul_assoc], hl⟩

/-- A simple label is available precisely at a right ascent. -/
theorem bruhatStep_mul_simple_iff {i : B} :
    cs.BruhatStep u (u * cs.simple i) ↔ ¬cs.IsRightDescent u i := by
  rw [cs.not_isRightDescent_iff]
  have := cs.length_mul_simple u i
  constructor
  · intro h
    have := h.length_lt
    omega
  · exact fun h ↦ cs.bruhatStep_mul_simple i (by omega)

variable {cs} in
/-- Every directed reflection edge increases length by an odd number. -/
theorem BruhatStep.odd_length_sub (h : cs.BruhatStep u v) :
    Odd (cs.length v - cs.length u) := by
  obtain ⟨a, ha, rfl, hl⟩ := cs.bruhatStep_iff.mp h
  have := cs.length_mul_mod_two a u
  have := Nat.odd_iff.mp ha.odd_length
  rw [Nat.odd_iff]
  omega

variable {cs} in
/-- Translating both endpoints on the right by a simple reflection preserves an edge
unless the translation exchanges its endpoints. -/
theorem BruhatStep.mul_simple_of_ne (h : cs.BruhatStep u v) {i : B} (hne : u ≠ v * cs.simple i) :
    cs.BruhatStep (u * cs.simple i) (v * cs.simple i) := by
  obtain ⟨a, ha, he, hl⟩ := cs.bruhatStep_iff.mp h
  refine cs.bruhatStep_iff.mpr ⟨a, ha, by rw [he, mul_assoc], ?_⟩
  by_cases hd : cs.IsRightDescent u i
  · exact (h.bruhatLE.mul_simple_mul_simple_of_isRightDescent hd).length_lt_of_ne
      (fun e ↦ (ne_of_lt hl) (congrArg cs.length (mul_right_cancel e)))
  have hlt := (h.bruhatLE.bruhatLE_mul_simple hd).length_lt_of_ne hne
  have hle : cs.length (u * cs.simple i) ≤ cs.length (v * cs.simple i) := by
    rw [cs.not_isRightDescent_iff.mp hd]
    exact hlt
  refine lt_of_le_of_ne hle ?_
  rw [he, mul_assoc]
  exact (ha.length_mul_right_ne _).symm

/-- A directed path from `u` to `v` with successive right reflection labels given by the
list. The empty list stays at its starting vertex. -/
def IsBruhatPath (u v : W) : List W → Prop
  | [] => u = v
  | t :: p => cs.BruhatStep u (u * t) ∧ IsBruhatPath (u * t) v p

@[simp] theorem isBruhatPath_nil : cs.IsBruhatPath u v [] ↔ u = v := by
  rw [IsBruhatPath]

@[simp] theorem isBruhatPath_cons :
    cs.IsBruhatPath u v (t :: p) ↔ cs.BruhatStep u (u * t) ∧ cs.IsBruhatPath (u * t) v p := by
  rw [IsBruhatPath]

/-- Split a path at the vertex determined by its prefix. -/
theorem isBruhatPath_append :
    cs.IsBruhatPath u v (p ++ q) ↔
      cs.IsBruhatPath u (u * p.prod) p ∧ cs.IsBruhatPath (u * p.prod) v q := by
  induction p generalizing u with
  | nil => simp
  | cons t p ih => simp [ih, mul_assoc, and_assoc]

/-- The last label is a right inversion of the endpoint. Removing it moves the endpoint
back by that reflection. -/
theorem isBruhatPath_concat :
    cs.IsBruhatPath u v (p.concat t) ↔ cs.IsRightInversion v t ∧ cs.IsBruhatPath u (v * t) p := by
  induction p generalizing u with
  | nil =>
    simp only [List.concat_nil, isBruhatPath_cons, isBruhatPath_nil, bruhatStep_mul_right_iff,
      IsRightInversion]
    constructor <;> rintro ⟨⟨ht, hl⟩, rfl⟩ <;> simp [ht, mul_assoc, ht.mul_self, hl]
  | cons a p ih => rw [List.concat_cons, isBruhatPath_cons, ih, isBruhatPath_cons, and_left_comm]

namespace IsBruhatPath

variable {cs}

/-- The product of the labels recovers the endpoint from the start. -/
theorem mul_prod_eq (h : cs.IsBruhatPath u v p) : u * p.prod = v := by
  simpa using (cs.isBruhatPath_append (q := [])).mp (by simpa using h) |>.2

/-- Every label is a reflection of the system. -/
theorem isReflection (h : cs.IsBruhatPath u v p) (ht : t ∈ p) : cs.IsReflection t := by
  induction p generalizing u with
  | nil => simp at ht
  | cons a p ih =>
    rw [isBruhatPath_cons, bruhatStep_mul_right_iff] at h
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1.1
    · exact ih h.2 ht

/-- A path witnesses Bruhat comparability. -/
theorem bruhatLE (h : cs.IsBruhatPath u v p) : cs.BruhatLE u v := by
  induction p generalizing u with
  | nil => rw [cs.isBruhatPath_nil.mp h]
  | cons t p ih =>
    rw [isBruhatPath_cons] at h
    exact h.1.bruhatLE.trans (ih h.2)

/-- The number of edges is at most the length difference. -/
theorem length_le (h : cs.IsBruhatPath u v p) : p.length ≤ cs.length v - cs.length u := by
  induction p generalizing u with
  | nil => simp
  | cons t p ih =>
    rw [isBruhatPath_cons] at h
    have := h.1.length_lt
    have := h.2.bruhatLE.length_le
    specialize ih h.2
    rw [List.length_cons]
    omega

/-- The exponent obtained by halving the excess of the length difference over the
number of edges is integral. -/
theorem even_length_sub (h : cs.IsBruhatPath u v p) :
    Even (cs.length v - cs.length u - p.length) := by
  induction p generalizing u with
  | nil => simp [cs.isBruhatPath_nil.mp h]
  | cons t p ih =>
    rw [isBruhatPath_cons] at h
    have := Nat.odd_iff.mp h.1.odd_length_sub
    have := h.2.length_le
    have := h.2.bruhatLE.length_le
    have := Nat.even_iff.mp (ih h.2)
    rw [List.length_cons, Nat.even_iff]
    omega

/-- Right translation by a simple reflection conjugates every label on a path avoiding
that reflection. -/
theorem mul_simple (h : cs.IsBruhatPath u v p) {i : B} (hi : cs.simple i ∉ p) :
    cs.IsBruhatPath (u * cs.simple i) (v * cs.simple i) (p.map (MulAut.conj (cs.simple i))) := by
  induction p generalizing u with
  | nil => simp [cs.isBruhatPath_nil.mp h]
  | cons t p ih =>
    rw [isBruhatPath_cons] at h
    simp only [List.map_cons, isBruhatPath_cons, MulAut.conj_apply, cs.inv_simple,
      ← mul_assoc, cs.simple_mul_simple_cancel_right]
    refine ⟨h.1.mul_simple_of_ne ?_, ih h.2 (fun e ↦ hi (List.mem_cons_of_mem _ e))⟩
    intro he
    have he' := congrArg (· * cs.simple i) he
    rw [cs.simple_mul_simple_cancel_right] at he'
    exact hi (List.mem_cons.mpr (.inl (mul_left_cancel he')))

end IsBruhatPath

/-- The empty path is the only directed path returning to its starting point. -/
@[simp] theorem isBruhatPath_self : cs.IsBruhatPath u u p ↔ p = [] := by
  constructor
  · intro h
    simpa using h.length_le
  · rintro rfl
    simp

/-- Bruhat order is exactly existence of a directed path of right labels. -/
theorem bruhatLE_iff_exists_isBruhatPath :
    cs.BruhatLE u v ↔ ∃ p, cs.IsBruhatPath u v p := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hp⟩ ↦ hp.bruhatLE⟩
  rw [bruhatLE_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @tail a b _ hab ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p ++ [a⁻¹ * b], ?_⟩
    rw [isBruhatPath_append, hp.mul_prod_eq]
    simp [hp, hab]

variable {cs} in
/-- The reversed right inversion sequence of a reduced word gives a saturated path
from the identity. Its intermediate vertices are the products of successive suffixes. -/
theorem IsReduced.isBruhatPath_reverse_rightInvSeq {ω : List B} (hω : cs.IsReduced ω) :
    cs.IsBruhatPath 1 (cs.wordProd ω) (cs.rightInvSeq ω).reverse := by
  induction ω with
  | nil => simp
  | cons i ω ih =>
    rw [rightInvSeq, List.reverse_cons, ← List.concat_eq_append, isBruhatPath_concat]
    refine ⟨cs.isRightInversion_of_mem_rightInvSeq hω (by simp [rightInvSeq]), ?_⟩
    simp only [cs.wordProd_cons, ← mul_assoc, mul_inv_cancel_right,
      cs.simple_mul_simple_self, one_mul]
    exact ih (by simpa using hω.drop 1)

/-- Finiteness of all directed paths in an interval, without finiteness of the group
or its generating set. -/
theorem finite_isBruhatPath (u v : W) : {p | cs.IsBruhatPath u v p}.Finite := by
  induction hv : cs.length v using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
    have hf : (⋃ t ∈ {t | cs.IsRightInversion (cs.wordProd ω) t},
        (fun p : List W ↦ p.concat t) '' {p | cs.IsBruhatPath u (cs.wordProd ω * t) p}).Finite := by
      apply Set.Finite.biUnion
      · simp only [← cs.mem_rightInvSeq_iff_isRightInversion hω]
        exact List.finite_toSet _
      · intro t ht
        exact (ih _ (ht.2.trans_eq hv) _ rfl).image _
    refine (hf.insert []).subset fun p hp ↦ ?_
    rcases p.eq_nil_or_concat with rfl | ⟨q, t, rfl⟩
    · exact Set.mem_insert _ _
    · obtain ⟨ht, hq⟩ := cs.isBruhatPath_concat.mp hp
      exact Set.mem_insert_of_mem _ (Set.mem_biUnion ht ⟨q, hq, rfl⟩)

/-! ### Paths following a list of labels -/

open List

variable {l : List W}

/-- Paths from `u` to `v` obtained by taking a sublist of the given list of labels.
A label list is counted once, independently of the choice of sublist embedding. -/
def sublistBruhatPaths (u v : W) (l : List W) : Set (List W) :=
  {p | cs.IsBruhatPath u v p ∧ p <+ l}

@[simp] theorem mem_sublistBruhatPaths :
    p ∈ cs.sublistBruhatPaths u v l ↔ cs.IsBruhatPath u v p ∧ p <+ l := by
  rw [sublistBruhatPaths, Set.mem_ofPred_eq]

/-- Any fixed list of available labels gives a finite set of paths. -/
theorem finite_sublistBruhatPaths (u v : W) (l : List W) :
    (cs.sublistBruhatPaths u v l).Finite :=
  (cs.finite_isBruhatPath u v).subset fun _ hp ↦ (cs.mem_sublistBruhatPaths.mp hp).1

@[simp] theorem sublistBruhatPaths_nil (u v : W) [Decidable (u = v)] :
    cs.sublistBruhatPaths u v [] = if u = v then {[]} else ∅ := by
  ext p
  cases p <;> split <;> simp_all

/-- Paths either skip the first available label or start with that edge. -/
theorem sublistBruhatPaths_cons (u v t : W) (l : List W) [Decidable (cs.BruhatStep u (u * t))] :
    cs.sublistBruhatPaths u v (t :: l) = cs.sublistBruhatPaths u v l ∪
      (if cs.BruhatStep u (u * t) then List.cons t '' cs.sublistBruhatPaths (u * t) v l
        else ∅) := by
  ext p
  split <;> simp only [mem_sublistBruhatPaths, List.sublist_cons_iff, Set.mem_union,
    Set.mem_image, Set.notMem_empty] <;> grind [isBruhatPath_cons]

/-- Translate both endpoints by `sᵢ` and conjugate the available labels. If `sᵢ` is
unavailable this is a length-preserving bijection on paths. -/
theorem bijOn_map_conj_sublistBruhatPaths (u v : W) {i : B} (hi : cs.simple i ∉ l) :
    Set.BijOn (List.map (MulAut.conj (cs.simple i))) (cs.sublistBruhatPaths u v l)
      (cs.sublistBruhatPaths (u * cs.simple i) (v * cs.simple i)
        (l.map (MulAut.conj (cs.simple i)))) := by
  have hinj := (MulAut.conj (cs.simple i)).injective
  refine ⟨?_, (List.map_injective_iff.mpr hinj).injOn, ?_⟩
  · intro p hp
    obtain ⟨h, hs⟩ := cs.mem_sublistBruhatPaths.mp hp
    exact cs.mem_sublistBruhatPaths.mpr
      ⟨h.mul_simple (fun e ↦ hi (hs.subset e)), hs.map _⟩
  intro p hp
  obtain ⟨h, hs⟩ := cs.mem_sublistBruhatPaths.mp hp
  obtain ⟨q, hq, rfl⟩ := List.sublist_map_iff.mp hs
  refine ⟨q, cs.mem_sublistBruhatPaths.mpr ⟨?_, hq⟩, rfl⟩
  have hn : cs.simple i ∉ q.map (MulAut.conj (cs.simple i)) := by
    rintro he
    obtain ⟨a, ha, he⟩ := List.mem_map.mp he
    have he' : a = cs.simple i := hinj (by simpa [MulAut.conj_apply] using he)
    exact hi (he' ▸ hq.subset ha)
  simpa [List.map_map, Function.comp_def, MulAut.conj_apply, mul_assoc] using h.mul_simple hn

variable {r : W → W → Prop}

variable {cs} in
/-- If the right inversions form a lower set among the reflections, all labels on an
increasing path to `v` are right inversions of `v`. -/
theorem IsBruhatPath.isRightInversion_of_pairwise
    (h : cs.IsBruhatPath u v p) (hp : p.Pairwise r)
    (hl : ∀ {a b}, cs.IsReflection a → cs.IsRightInversion v b → r a b →
      cs.IsRightInversion v a) (ht : t ∈ p) : cs.IsRightInversion v t := by
  rcases p.eq_nil_or_concat with rfl | ⟨q, b, rfl⟩
  · simp at ht
  have hb := (cs.isBruhatPath_concat.mp h).1
  have href := h.isReflection ht
  rw [List.concat_eq_append, List.pairwise_append] at hp
  rw [List.concat_eq_append, List.mem_append, List.mem_singleton] at ht
  rcases ht with ht | rfl
  · exact hl href hb (hp.2.2 _ ht _ List.mem_cons_self)
  · exact hb

/-- For a strict order beginning with the reversed right inversion sequence, the
increasing paths are exactly the paths following that sequence. -/
theorem sublistBruhatPaths_eq_setOf_pairwise [Std.Asymm r] (u : W) {ω : List B}
    (hω : cs.IsReduced ω) (hr : (cs.rightInvSeq ω).reverse.Pairwise r)
    (hl : ∀ {a b}, cs.IsReflection a → cs.IsRightInversion (cs.wordProd ω) b → r a b →
      cs.IsRightInversion (cs.wordProd ω) a) :
    cs.sublistBruhatPaths u (cs.wordProd ω) (cs.rightInvSeq ω).reverse =
      {p | cs.IsBruhatPath u (cs.wordProd ω) p ∧ p.Pairwise r} := by
  ext p
  rw [mem_sublistBruhatPaths, Set.mem_ofPred_eq]
  apply and_congr_right
  intro h
  refine ⟨fun hs ↦ hr.sublist hs, fun hp ↦ ?_⟩
  apply List.sublist_of_subperm_of_pairwise _ hp hr
  apply List.subperm_of_subset hp.nodup
  intro t ht
  rw [List.mem_reverse, cs.mem_rightInvSeq_iff_isRightInversion hω]
  exact h.isRightInversion_of_pairwise hp hl ht

/-- For a reflection of length three, including the longest permutation of three letters,
the two paths in inversion order are the direct jump and the saturated path. -/
theorem sublistBruhatPaths_one_of_isReflection_of_length_eq_three {ω : List B}
    (hω : cs.IsReduced ω) (ht : cs.IsReflection (cs.wordProd ω)) (hn : ω.length = 3) :
    cs.sublistBruhatPaths 1 (cs.wordProd ω) (cs.rightInvSeq ω).reverse =
      {[cs.wordProd ω], (cs.rightInvSeq ω).reverse} := by
  ext p
  rw [mem_sublistBruhatPaths, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hs⟩
    have he := hp.even_length_sub
    have hb := hp.length_le
    rw [cs.length_one, hω.eq, hn, Nat.even_iff] at he
    rw [cs.length_one, hω.eq, hn] at hb
    by_cases h : p.length = 1
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h
      left
      simpa using hp.mul_prod_eq
    · exact Or.inr (hs.eq_of_length (by rw [List.length_reverse, cs.length_rightInvSeq]; omega))
  · rintro (rfl | rfl)
    · refine ⟨by simp [cs.one_bruhatStep ht], ?_⟩
      rw [List.singleton_sublist, List.mem_reverse, cs.mem_rightInvSeq_iff_isRightInversion hω]
      exact ⟨ht, by rw [ht.mul_self, cs.length_one]; exact ht.odd_length.pos⟩
    · exact ⟨hω.isBruhatPath_reverse_rightInvSeq, List.Sublist.refl _⟩

end CoxeterSystem
