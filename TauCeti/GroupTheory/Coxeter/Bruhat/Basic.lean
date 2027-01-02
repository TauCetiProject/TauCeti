/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
public import TauCeti.GroupTheory.Coxeter.StrongExchange
public import Mathlib.Order.RelSeries
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.Coxeter.Length

/-!
# The Bruhat order on a Coxeter group

Let `cs : CoxeterSystem M W` be a Coxeter system. The **Bruhat graph** of `cs` has an edge from `u`
to `w` whenever `w = t * u` for a reflection `t` and `w` is the longer of the two; the **Bruhat
order** `cs.BruhatLE` is the reachability relation of that graph, the reflexive transitive closure
of the edge relation.

Two things make this a well-behaved order rather than a bare relation. It is a **partial order**:
an edge strictly increases the length, so a cycle would have to be constant, and
`cs.bruhatPartialOrder` packages the three order axioms as data. And it satisfies the **necessary
direction of the subword property**: if `u ≤ w` then `u` is spelled by a sublist of *every* word
spelling `w`, reduced or not (`CoxeterSystem.BruhatLE.exists_sublist_wordProd_eq`). Since a
reduced word for `w` is in
particular a word for `w`, this says that *every* reduced word for `w`, not merely some one of
them, has a subword spelling `u`.

The **subword property** identifies this graph-theoretic order with the classical reduced-word
description: `u ≤ w` exactly when a reduced word for `w` has a subword spelling `u`. The converse
direction follows from the right-multiplication lifting property, which controls how Bruhat
comparisons change when both endpoints are multiplied by the same simple reflection.

## Main definitions

* `CoxeterSystem.BruhatStep`: the edge relation of the Bruhat graph, `w = t * u` for a reflection
  `t` with `ℓ u < ℓ w`.
* `CoxeterSystem.BruhatLE`: the Bruhat order, the reflexive transitive closure of `BruhatStep`.
* `CoxeterSystem.bruhatPartialOrder`: the Bruhat order as a `PartialOrder` on `W`.
* `CoxeterSystem.MinimalCosetRepCovBy`: the covering relation of the Bruhat order of a parabolic
  quotient `W / W_J`, on minimal coset representatives.
* `CoxeterSystem.MinimalCosetRepChain`: the saturated chains of `W / W_J`, descending through
  covers, as Mathlib `RelSeries`.

## Main results

* `CoxeterSystem.BruhatLE.length_le` and `CoxeterSystem.BruhatLE.length_lt_of_ne`: the length is
  monotone along the order, and strictly monotone below the top.
* `CoxeterSystem.BruhatLE.eq_of_length_le`: comparable elements are equal if the larger one is
  not longer; `CoxeterSystem.simple_bruhatLE_simple_iff` is the case of simple reflections.
* `CoxeterSystem.BruhatLE.antisymm`: **the Bruhat order is antisymmetric**, so together with
  reflexivity and transitivity it is a partial order.
* `CoxeterSystem.bruhatPartialOrder_wellFoundedLT`: the Bruhat order is well-founded.
* `CoxeterSystem.one_bruhatLE` and `CoxeterSystem.bruhatLE_one_iff`: the identity is the least
  element.
* `CoxeterSystem.bruhatLE_inv_iff`: the order is invariant under inversion.
* `CoxeterSystem.bruhatLE_iff_bruhatStep_of_length_eq_add_one`: below an element one longer, the
  Bruhat order is a single edge of the Bruhat graph.
* `CoxeterSystem.BruhatLE.exists_sublist_wordProd_eq` and
  `CoxeterSystem.BruhatLE.exists_sublist_wordProd_eq_length_eq`: **an element below `w` is spelled
  by a sublist of every word spelling `w`**, and by a *reduced* such sublist. This is the
  necessary direction of the subword property.
* `CoxeterSystem.bruhatLE_wordProd_eraseIdx`: deleting one letter of a reduced word moves down the
  order.
* `CoxeterSystem.bruhatLE_wordProd_of_sublist`: every subword of a reduced word spells an element
  below the product of the whole word.
* `CoxeterSystem.bruhatLE_iff_exists_sublist_wordProd_eq`: the full subword characterization of
  Bruhat order.
* `CoxeterSystem.BruhatLE.mem_parabolic`: a standard parabolic subgroup is a lower set for the
  Bruhat order.
* `CoxeterSystem.bruhatLE_apply_iff_of_length_eq`: a length-preserving homomorphism of Coxeter
  groups preserves and reflects the Bruhat order.
* `CoxeterSystem.bruhatLE_map_iff`: a group isomorphism carries the Bruhat order of a Coxeter system
  to that of the transported system.
* `CoxeterSystem.finite_setOf_bruhatLE` and `CoxeterSystem.interval_finite`: principal lower sets
  and intervals are finite, even for infinite groups and infinite sets of simple reflections.
  `CoxeterSystem.bruhatLocallyFiniteOrder` makes finite interval sums available for the Bruhat
  partial order.
* `CoxeterSystem.BruhatLE.bruhatLE_mul_simple`: the lifting property in the form `u ≤ w * s` when
  `u ≤ w` and `s` lengthens `u`.
* `CoxeterSystem.BruhatLE.mul_simple_mul_simple_of_isRightDescent`: if `u ≤ w` and `s` shortens
  `u` on the right, then `u * s ≤ w * s`.
* `CoxeterSystem.BruhatLE.simple_mul_of_isLeftDescent`,
  `CoxeterSystem.BruhatLE.simple_mul_of_not_isLeftDescent`,
  `CoxeterSystem.BruhatLE.simple_mul_simple_mul_of_isLeftDescent` and
  `CoxeterSystem.BruhatLE.bruhatLE_simple_mul`: the left-multiplication forms of the lifting
  property.
* `CoxeterSystem.bruhatLE_simple_mul_iff`: the elements below `s * w`, if the simple reflection `s`
  lengthens `w`.
* `CoxeterSystem.BruhatLE.bruhatLE_or_simple_mul_mul_simple_of_length_eq` and
  `CoxeterSystem.BruhatLE.bruhatLE_or_simple_mul_mul_simple_of_length_lt`: if `u ≤ w` and `s`, `t`
  are simple reflections, one of `u` and `s * u * t` lies below `s * w * t` when this has the length
  of `w`, and below `s * w` when `s * w * t` is shorter than `w`.
* `CoxeterSystem.IsMinimalCosetRep.bruhatLE_mul` and
  `CoxeterSystem.isMinimalCosetRep_iff_forall_bruhatLE_mul`: a minimal representative of a left
  coset of a standard parabolic subgroup is the Bruhat-least element of that coset.
* `CoxeterSystem.IsMinimalCosetRep.bruhatLE_of_bruhatLE_mul` and
  `CoxeterSystem.BruhatLE.minimalCosetRep`: the projection to minimal coset representatives is
  monotone; `CoxeterSystem.minimalCosetRep_bruhatLE` says that it moves down.
* `CoxeterSystem.MinimalCosetRepChain.bruhatLE_of_le`: a saturated chain of `W / W_J` descends in
  the Bruhat order.
* `CoxeterSystem.MinimalCosetRepCovBy.exists_isReflection`: a cover of a parabolic quotient is the
  projection of a Bruhat edge `t * x < x`; `CoxeterSystem.minimalCosetRepCovBy_one_simple` is the
  cover of the identity by a simple reflection.

## References

The Coxeter-system input is `CoxeterSystem.strongExchange` of
`TauCeti/GroupTheory/Coxeter/StrongExchange.lean`, together with Mathlib's length, reflection and
inversion-sequence API for `CoxeterSystem`.

* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer GTM 231 (2005),
  Sections 2.1, 2.2 and 2.5.
* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitres IV-VI, Ch. IV, §1, Exercise 3.
* J. E. Humphreys, *Reflection Groups and Coxeter Groups*, CUP (1990), Section 5.9.
-/

public section

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) {u v w : W}

local prefix:100 "ℓ " => cs.length
local prefix:100 "π " => cs.wordProd
local prefix:100 "lis " => cs.leftInvSeq

/-! ### The Bruhat graph -/

/-- One step up in the Bruhat order: `w` is obtained from `u` by multiplying by a reflection, and
is the longer of the two. This is the edge relation of the Bruhat graph of `cs`. -/
def BruhatStep (u w : W) : Prop := ∃ t : W, cs.IsReflection t ∧ w = t * u ∧ ℓ u < ℓ w

theorem bruhatStep_iff :
    cs.BruhatStep u w ↔ ∃ t : W, cs.IsReflection t ∧ w = t * u ∧ ℓ u < ℓ w :=
  Iff.rfl

theorem bruhatStep_mul_left {t : W} (ht : cs.IsReflection t) (h : ℓ u < ℓ (t * u)) :
    cs.BruhatStep u (t * u) :=
  ⟨t, ht, rfl, h⟩

section

variable {cs}

theorem BruhatStep.length_lt (h : cs.BruhatStep u w) : ℓ u < ℓ w := by
  obtain ⟨-, -, -, h⟩ := h
  exact h

/-- Every directed reflection edge increases length by an odd number. -/
theorem BruhatStep.odd_length_sub (h : cs.BruhatStep u v) :
    Odd (ℓ v - ℓ u) := by
  obtain ⟨a, ha, rfl, hl⟩ := cs.bruhatStep_iff.mp h
  have := cs.length_mul_mod_two a u
  have := Nat.odd_iff.mp ha.odd_length
  rw [Nat.odd_iff]
  omega

/-- The Bruhat graph is invariant under inversion: conjugating the reflection of an edge by `u`
turns an edge `u → w` into an edge `u⁻¹ → w⁻¹`. -/
theorem BruhatStep.inv (h : cs.BruhatStep u w) : cs.BruhatStep u⁻¹ w⁻¹ := by
  obtain ⟨t, ht, rfl, hlt⟩ := h
  refine ⟨u⁻¹ * t * u, by simpa using ht.conj u⁻¹, ?_, ?_⟩
  · rw [mul_inv_rev, ht.inv]
    group
  · rwa [cs.length_inv, cs.length_inv]

end

/-- A reflection lies above the identity in the Bruhat graph: its length is odd, hence positive. -/
theorem one_bruhatStep {t : W} (ht : cs.IsReflection t) : cs.BruhatStep 1 t := by
  refine ⟨t, ht, by rw [mul_one], ?_⟩
  rw [cs.length_one]
  exact ht.odd_length.pos

/-- Multiplying by a reflection always produces an edge of the Bruhat graph, in one direction or
the other: a reflection never preserves the length. -/
theorem bruhatStep_or_bruhatStep_mul_left {t : W} (ht : cs.IsReflection t) (u : W) :
    cs.BruhatStep u (t * u) ∨ cs.BruhatStep (t * u) u := by
  rcases lt_or_gt_of_ne (Ne.symm (ht.length_mul_right_ne u)) with h | h
  · exact Or.inl (cs.bruhatStep_mul_left ht h)
  · exact Or.inr ⟨t, ht, by rw [← mul_assoc, ht.mul_self, one_mul], h⟩

/-- Appending a simple reflection on the right is an edge of the Bruhat graph whenever it
lengthens: the conjugate `w * s i * w⁻¹` is the reflection realizing it. -/
theorem bruhatStep_mul_simple (i : B) (h : ℓ w < ℓ (w * cs.simple i)) :
    cs.BruhatStep w (w * cs.simple i) := by
  refine ⟨w * cs.simple i * w⁻¹, (cs.isReflection_simple i).conj w, ?_, h⟩
  group

/-- The Bruhat graph has an edge from `u` to `u * t` exactly when `t` is a reflection
and `u * t` is longer than `u`. -/
theorem bruhatStep_mul_right_iff {t : W} :
    cs.BruhatStep u (u * t) ↔ cs.IsReflection t ∧ ℓ u < ℓ (u * t) := by
  rw [bruhatStep_iff]
  constructor
  · rintro ⟨a, ha, he, hl⟩
    refine ⟨?_, hl⟩
    simpa [← he, mul_assoc] using ha.conj u⁻¹
  · rintro ⟨ht, hl⟩
    exact ⟨_, ht.conj u, by simp [mul_assoc], hl⟩

/-- A simple label is available precisely at a right ascent. -/
@[simp] theorem bruhatStep_mul_simple_iff {i : B} :
    cs.BruhatStep u (u * cs.simple i) ↔ ¬cs.IsRightDescent u i := by
  rw [cs.not_isRightDescent_iff]
  have := cs.length_mul_simple u i
  constructor
  · intro h
    have := h.length_lt
    omega
  · exact fun h ↦ cs.bruhatStep_mul_simple i (by omega)

/-- Prepending a simple reflection is an edge of the Bruhat graph whenever it lengthens. -/
theorem bruhatStep_simple_mul (i : B) (h : ℓ w < ℓ (cs.simple i * w)) :
    cs.BruhatStep w (cs.simple i * w) :=
  cs.bruhatStep_mul_left (cs.isReflection_simple i) h

/-- Deleting a letter of a word is an edge of the Bruhat graph as soon as it shortens: the entry
of the left inversion sequence at that position is the reflection realizing it. -/
theorem bruhatStep_wordProd_eraseIdx {ω : List B} {j : ℕ}
    (h : ℓ (π (ω.eraseIdx j)) < ℓ (π ω)) : cs.BruhatStep (π (ω.eraseIdx j)) (π ω) := by
  have hj : j < ω.length := by
    by_contra! hj
    rw [List.eraseIdx_of_length_le hj] at h
    exact h.false
  have hj' : j < (lis ω).length := by rwa [cs.length_leftInvSeq]
  have hmem : (lis ω).getD j 1 ∈ lis ω := by
    rw [List.getD_eq_getElem (lis ω) 1 hj']
    exact List.getElem_mem hj'
  have ht := cs.isReflection_of_mem_leftInvSeq ω hmem
  refine ⟨(lis ω).getD j 1, ht, ?_, h⟩
  rw [← cs.getD_leftInvSeq_mul_wordProd ω j, ← mul_assoc, ht.mul_self, one_mul]

/-! ### The Bruhat order -/

/-- **The Bruhat order** on a Coxeter group: `u ≤ w` when `w` is reachable from `u` in the Bruhat
graph, that is, when a chain of reflections leads from `u` up to `w` with the length increasing at
each step. -/
def BruhatLE (u w : W) : Prop := Relation.ReflTransGen cs.BruhatStep u w

theorem bruhatLE_iff_reflTransGen :
    cs.BruhatLE u w ↔ Relation.ReflTransGen cs.BruhatStep u w :=
  Iff.rfl

@[refl]
theorem bruhatLE_refl (w : W) : cs.BruhatLE w w := Relation.ReflTransGen.refl

section

variable {cs}

theorem BruhatStep.bruhatLE (h : cs.BruhatStep u w) : cs.BruhatLE u w :=
  Relation.ReflTransGen.single h

@[trans]
theorem BruhatLE.trans (h₁ : cs.BruhatLE u v) (h₂ : cs.BruhatLE v w) : cs.BruhatLE u w :=
  Relation.ReflTransGen.trans h₁ h₂

theorem BruhatLE.tail (h : cs.BruhatLE u v) (hs : cs.BruhatStep v w) : cs.BruhatLE u w :=
  Relation.ReflTransGen.tail h hs

/-- **The length is monotone along the Bruhat order**, each edge increasing it. -/
theorem BruhatLE.length_le (h : cs.BruhatLE u w) : ℓ u ≤ ℓ w := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.length_lt.le

/-- Below the top, the length increases **strictly**: a nontrivial chain has at least one edge. -/
theorem BruhatLE.length_lt_of_ne (h : cs.BruhatLE u w) (hne : u ≠ w) : ℓ u < ℓ w := by
  obtain rfl | ⟨v, hs, hv⟩ := Relation.ReflTransGen.cases_head h
  · exact absurd rfl hne
  · exact hs.length_lt.trans_le (BruhatLE.length_le hv)

/-- Elements comparable in Bruhat order are equal if the larger one is not longer. -/
theorem BruhatLE.eq_of_length_le (h : cs.BruhatLE u w) (hlen : ℓ w ≤ ℓ u) : u = w := by
  by_contra hne
  exact hlen.not_gt (h.length_lt_of_ne hne)

/-- **The Bruhat order is antisymmetric**: a two-way chain cannot increase the length. -/
theorem BruhatLE.antisymm (h₁ : cs.BruhatLE u w) (h₂ : cs.BruhatLE w u) : u = w :=
  h₁.eq_of_length_le h₂.length_le

/-- The Bruhat order is invariant under inversion. -/
theorem BruhatLE.inv (h : cs.BruhatLE u w) : cs.BruhatLE u⁻¹ w⁻¹ :=
  Relation.ReflTransGen.lift (fun x : W => x⁻¹) (fun _ _ hs => BruhatStep.inv hs) u w h

end

/-- Simple reflections are comparable in Bruhat order only when they are equal. -/
@[simp]
theorem simple_bruhatLE_simple_iff {i j : B} :
    cs.BruhatLE (cs.simple i) (cs.simple j) ↔ cs.simple i = cs.simple j :=
  ⟨fun h => h.eq_of_length_le (by simp), fun h => h ▸ cs.bruhatLE_refl _⟩

/-- **The Bruhat order is invariant under inversion**: `u⁻¹ ≤ w⁻¹` exactly when `u ≤ w`, since
inverting a chain of edges term by term is an involution on chains. -/
@[simp]
theorem bruhatLE_inv_iff : cs.BruhatLE u⁻¹ w⁻¹ ↔ cs.BruhatLE u w :=
  ⟨fun h => by simpa using h.inv, BruhatLE.inv⟩

/-- **The identity is the least element** of the Bruhat order: every element of a Coxeter group
lies above `1`. -/
@[simp]
theorem one_bruhatLE (w : W) : cs.BruhatLE 1 w := by
  suffices H : ∀ n : ℕ, ∀ w : W, ℓ w ≤ n → cs.BruhatLE 1 w from H (ℓ w) w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    rw [Nat.le_zero, cs.length_eq_zero_iff] at hw
    exact hw ▸ Relation.ReflTransGen.refl
  | succ n ih =>
    intro w hw
    rcases eq_or_ne w 1 with rfl | hne
    · exact Relation.ReflTransGen.refl
    obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hne
    have hi' : ℓ (cs.simple i * w) + 1 = ℓ w := cs.isLeftDescent_iff.mp hi
    have hstep : cs.BruhatStep (cs.simple i * w) w := by
      refine ⟨cs.simple i, cs.isReflection_simple i, ?_, by omega⟩
      rw [← mul_assoc, cs.simple_mul_simple_self, one_mul]
    exact (ih (cs.simple i * w) (by omega)).tail hstep

/-- **The only element below the identity is the identity itself**, since `1` is the least element
of the Bruhat order and the order is antisymmetric. -/
@[simp]
theorem bruhatLE_one_iff : cs.BruhatLE w 1 ↔ w = 1 :=
  ⟨fun h => h.antisymm (cs.one_bruhatLE w), fun h => h ▸ Relation.ReflTransGen.refl⟩

/-- Below an element one longer, the Bruhat order is a single step of the Bruhat graph. -/
theorem bruhatLE_iff_bruhatStep_of_length_eq_add_one {u w : W} (h : ℓ w = ℓ u + 1) :
    cs.BruhatLE u w ↔ cs.BruhatStep u w := by
  refine ⟨fun huw ↦ ?_, BruhatStep.bruhatLE⟩
  rcases ((cs.bruhatLE_iff_reflTransGen).mp huw).cases_tail with rfl | ⟨v, huv, hvw⟩
  · omega
  obtain rfl : u = v := by
    by_contra hne
    have h₁ := ((cs.bruhatLE_iff_reflTransGen).mpr huv).length_lt_of_ne hne
    have h₂ := hvw.length_lt
    omega
  exact hvw

/-- **The Bruhat order as a partial order** on the Coxeter group. It is stated as data rather than
as an instance: a Coxeter group carries no order of its own, and a second Coxeter system on the
same group need not give the same one. -/
@[instance_reducible]
def bruhatPartialOrder : PartialOrder W where
  le := cs.BruhatLE
  le_refl := cs.bruhatLE_refl
  le_trans _ _ _ := BruhatLE.trans
  le_antisymm _ _ := BruhatLE.antisymm

/-- The `≤` of `CoxeterSystem.bruhatPartialOrder` is `CoxeterSystem.BruhatLE`. -/
@[simp]
theorem bruhatPartialOrder_le : cs.bruhatPartialOrder.le = cs.BruhatLE := (rfl)

/-- The `<` of `CoxeterSystem.bruhatPartialOrder` is `CoxeterSystem.BruhatLE` away from the
diagonal. -/
@[simp]
theorem bruhatPartialOrder_lt : cs.bruhatPartialOrder.lt u w ↔ cs.BruhatLE u w ∧ u ≠ w :=
  @lt_iff_le_and_ne W cs.bruhatPartialOrder u w

/-- Length is strictly increasing for the Bruhat partial order. -/
theorem bruhatPartialOrder_length_strictMono :
    letI := cs.bruhatPartialOrder
    StrictMono cs.length := by
  intro u v h
  obtain ⟨huv, hne⟩ := cs.bruhatPartialOrder_lt.mp h
  exact huv.length_lt_of_ne hne

/-- The Bruhat partial order is well-founded, because length is strictly increasing for it. -/
theorem bruhatPartialOrder_wellFoundedLT :
    letI := cs.bruhatPartialOrder
    WellFoundedLT W :=
  letI := cs.bruhatPartialOrder
  cs.bruhatPartialOrder_length_strictMono.wellFoundedLT

/-! ### The subword description -/

section

variable {cs}

/-- **An element below `w` is spelled by a sublist of every word spelling `w`.** The word need not
be reduced, so in particular *every* reduced word for `w`, not merely some one of them, has a
subword spelling `u`. This is the necessary direction of the subword property; the converse is not
proved here. -/
theorem BruhatLE.exists_sublist_wordProd_eq {u w : W} (h : cs.BruhatLE u w) :
    ∀ ω : List B, π ω = w → ∃ σ : List B, σ.Sublist ω ∧ π σ = u := by
  induction h with
  | refl => exact fun ω hω => ⟨ω, List.Sublist.refl ω, hω⟩
  | @tail v w _ hs ih =>
    intro ω hω
    obtain ⟨t, ht, rfl, hlt⟩ := hs
    have hinv : cs.IsLeftInversion (π ω) t := by
      refine ⟨ht, ?_⟩
      rw [hω, ← mul_assoc, ht.mul_self, one_mul]
      exact hlt
    obtain ⟨j, _, hje⟩ := strongExchange cs hinv
    have hv : π (ω.eraseIdx j) = v := by
      rw [← hje, hω, ← mul_assoc, ht.mul_self, one_mul]
    obtain ⟨σ, hσ, hσprod⟩ := ih (ω.eraseIdx j) hv
    exact ⟨σ, hσ.trans (List.eraseIdx_sublist ω j), hσprod⟩

/-- **An element below `w` is spelled by a reduced sublist of every word spelling `w`**, whose
length is therefore its own Coxeter length. This refines
`CoxeterSystem.BruhatLE.exists_sublist_wordProd_eq` by shrinking the sublist to a reduced one. -/
theorem BruhatLE.exists_sublist_wordProd_eq_length_eq {u w : W} (h : cs.BruhatLE u w)
    (ω : List B) (hω : π ω = w) :
    ∃ σ : List B, σ.Sublist ω ∧ π σ = u ∧ σ.length = ℓ u := by
  obtain ⟨σ, hσ, hσprod⟩ := h.exists_sublist_wordProd_eq ω hω
  obtain ⟨σ', hσ', hσ'red, hσ'prod⟩ := cs.exists_isReduced_sublist σ
  exact ⟨σ', hσ'.trans hσ, hσ'prod.trans hσprod, by rw [← hσ'red.eq, hσ'prod, hσprod]⟩

end

/-- **Deleting one letter of a reduced word moves down the Bruhat order.** This is the one-letter
case of the converse of `CoxeterSystem.BruhatLE.exists_sublist_wordProd_eq`; the general case,
which would identify `cs.BruhatLE` with the classical reduced-word definition, is not proved
here. -/
theorem bruhatLE_wordProd_eraseIdx {ω : List B} (hω : cs.IsReduced ω) {j : ℕ}
    (hj : j < ω.length) : cs.BruhatLE (π (ω.eraseIdx j)) (π ω) := by
  refine (cs.bruhatStep_wordProd_eraseIdx ?_).bruhatLE
  have h₁ := cs.length_wordProd_le (ω.eraseIdx j)
  have h₂ := List.length_eraseIdx_add_one hj
  rw [hω.eq]
  omega

/-! ### The lifting property and the subword characterization -/

section

variable {cs}

/-- Right multiplication by a simple reflection preserves a Bruhat edge when it lengthens the
upper endpoint. -/
theorem BruhatStep.mul_simple_of_not_isRightDescent (h : cs.BruhatStep u w) (i : B)
    (hw : ¬cs.IsRightDescent w i) :
    cs.BruhatStep (u * cs.simple i) (w * cs.simple i) := by
  obtain ⟨t, ht, rfl, hlt⟩ := h
  refine ⟨t, ht, by rw [mul_assoc], ?_⟩
  rw [cs.not_isRightDescent_iff] at hw
  have := cs.length_mul_simple u i
  omega

/-- A right descent gives the downward Bruhat edge obtained by multiplying by that simple
reflection. -/
theorem bruhatStep_mul_simple_of_isRightDescent (i : B) (hw : cs.IsRightDescent w i) :
    cs.BruhatStep (w * cs.simple i) w := by
  have hlt : ℓ (w * cs.simple i) < ℓ w := by
    rw [cs.isRightDescent_iff] at hw
    omega
  simpa only [mul_assoc, cs.simple_mul_simple_self, mul_one] using
    cs.bruhatStep_mul_simple (w := w * cs.simple i) i (by
      simpa only [mul_assoc, cs.simple_mul_simple_self, mul_one] using hlt)

/-- The local exceptional case in the lifting property. If a Bruhat edge is lengthened at its
lower endpoint and shortened at its upper endpoint by the same simple reflection, then either the
lower endpoint is the right-multiplied upper endpoint or the right-multiplied endpoints still form
an edge. -/
private theorem BruhatStep.eq_mul_simple_or_mul_simple (h : cs.BruhatStep u w) (i : B)
    (hu : ¬cs.IsRightDescent u i) (hw : cs.IsRightDescent w i) :
    u = w * cs.simple i ∨ cs.BruhatStep (u * cs.simple i) (w * cs.simple i) := by
  have huw := h.bruhatLE
  obtain ⟨t, ht, hwu, hlt⟩ := h
  have huLen : ℓ (u * cs.simple i) = ℓ u + 1 := cs.not_isRightDescent_iff.mp hu
  have hwLen : ℓ (w * cs.simple i) + 1 = ℓ w := cs.isRightDescent_iff.mp hw
  by_cases hmul : ℓ (u * cs.simple i) < ℓ (w * cs.simple i)
  · exact Or.inr ⟨t, ht, by rw [hwu, mul_assoc], hmul⟩
  left
  have hne : ℓ (w * cs.simple i) ≠ ℓ (u * cs.simple i) := by
    rw [hwu, mul_assoc]
    exact ht.length_mul_right_ne (u * cs.simple i)
  have hshort : ℓ (w * cs.simple i) = ℓ u := by omega
  obtain ⟨α, hαred, hαprod⟩ := cs.exists_isReduced (w * cs.simple i)
  have hwordProd : π (α ++ [i]) = w := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hαprod]
    rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
  obtain ⟨σ, hσsub, hσprod, hσlen⟩ :=
    huw.exists_sublist_wordProd_eq_length_eq (α ++ [i]) hwordProd
  obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := List.sublist_append_iff.mp hσsub
  rcases List.sublist_singleton.mp hσ₂ with rfl | rfl
  · have hlen : σ₁.length = α.length := by
      have hσ₁len : σ₁.length = ℓ u := by simpa using hσlen
      have hαlen : α.length = ℓ u := by rw [← hαred.eq, ← hαprod, hshort]
      exact hσ₁len.trans hαlen.symm
    have : σ₁ = α := hσ₁.eq_of_length hlen
    subst σ₁
    have hprod : π α = u := by simpa using hσprod
    exact hprod.symm.trans hαprod.symm
  · have hle := cs.length_wordProd_le σ₁
    have hprod : π σ₁ = u * cs.simple i := by
      rw [← hσprod, cs.wordProd_append, cs.wordProd_singleton]
      rw [mul_assoc, cs.simple_mul_simple_self, mul_one]
    rw [hprod, huLen] at hle
    have hlen : σ₁.length + 1 = ℓ u := by simpa using hσlen
    omega

/-- The two right-multiplication forms of the lifting property. At a right descent of the upper
endpoint, multiplying the lower endpoint remains below it; at a right ascent, multiplying both
endpoints preserves the order. -/
private theorem BruhatLE.mul_simple_lifting (h : cs.BruhatLE u w) (i : B) :
    (cs.IsRightDescent w i → cs.BruhatLE (u * cs.simple i) w) ∧
      (¬cs.IsRightDescent w i → cs.BruhatLE (u * cs.simple i) (w * cs.simple i)) := by
  induction h with
  | refl =>
      constructor
      · intro hw
        exact (cs.bruhatStep_mul_simple_of_isRightDescent i hw).bruhatLE
      · exact fun _ => cs.bruhatLE_refl _
  | @tail v w _ hs ih =>
      constructor
      · intro hw
        by_cases hv : cs.IsRightDescent v i
        · exact (ih.1 hv).tail hs
        · rcases hs.eq_mul_simple_or_mul_simple i hv hw with hvw | hmul
          · have huv := ih.2 hv
            rw [hvw, mul_assoc, cs.simple_mul_simple_self, mul_one] at huv
            exact huv
          · exact ((ih.2 hv).tail hmul).tail
              (cs.bruhatStep_mul_simple_of_isRightDescent i hw)
      · intro hw
        by_cases hv : cs.IsRightDescent v i
        · exact ((ih.1 hv).tail hs).tail
              (cs.bruhatStep_mul_simple i (cs.not_isRightDescent_iff.mp hw ▸ Nat.lt_succ_self _))
        · exact (ih.2 hv).tail (hs.mul_simple_of_not_isRightDescent i hw)

/-- At a right descent of the upper endpoint, right multiplication of the lower endpoint by the
same simple reflection remains below the original upper endpoint. -/
theorem BruhatLE.mul_simple_of_isRightDescent (h : cs.BruhatLE u w) (i : B)
    (hw : cs.IsRightDescent w i) : cs.BruhatLE (u * cs.simple i) w :=
  (h.mul_simple_lifting i).1 hw

/-- At a right ascent of the upper endpoint, right multiplication of both endpoints by the same
simple reflection preserves Bruhat order. -/
theorem BruhatLE.mul_simple_of_not_isRightDescent (h : cs.BruhatLE u w) (i : B)
    (hw : ¬cs.IsRightDescent w i) : cs.BruhatLE (u * cs.simple i) (w * cs.simple i) :=
  (h.mul_simple_lifting i).2 hw

end

/-- **Every subword of a reduced word spells an element below the product of that word.** The
subword itself need not be reduced. This is the converse of
`CoxeterSystem.BruhatLE.exists_sublist_wordProd_eq`. -/
theorem bruhatLE_wordProd_of_sublist {σ ω : List B} (hω : cs.IsReduced ω)
    (hσω : σ.Sublist ω) : cs.BruhatLE (π σ) (π ω) := by
  induction ω using List.reverseRecOn generalizing σ with
  | nil =>
      have : σ = [] := List.eq_nil_of_sublist_nil hσω
      subst σ
      exact cs.bruhatLE_refl _
  | append_singleton ω i ih =>
      obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := List.sublist_append_iff.mp hσω
      have hωred : cs.IsReduced ω := by
        simpa using hω.take ω.length
      have htop : ¬cs.IsRightDescent (π ω) i := by
        rw [cs.not_isRightDescent_iff, hωred.eq]
        rw [CoxeterSystem.IsReduced, cs.wordProd_append, cs.wordProd_singleton,
          List.length_append, List.length_singleton] at hω
        exact hω
      rcases List.sublist_singleton.mp hσ₂ with rfl | rfl
      · simpa only [List.append_nil, cs.wordProd_append, cs.wordProd_singleton] using
          (ih hωred hσ₁).tail (cs.bruhatStep_mul_simple i
            (cs.not_isRightDescent_iff.mp htop ▸ Nat.lt_succ_self _))
      · simpa only [cs.wordProd_append, cs.wordProd_singleton] using
          (ih hωred hσ₁).mul_simple_of_not_isRightDescent i htop

/-- **The subword characterization of Bruhat order for a fixed reduced word.** An element is below
the product of `ω` exactly when some subword of `ω` spells it. -/
theorem bruhatLE_iff_exists_sublist_wordProd_eq {u : W} {ω : List B} (hω : cs.IsReduced ω) :
    cs.BruhatLE u (π ω) ↔ ∃ σ : List B, σ.Sublist ω ∧ π σ = u := by
  constructor
  · exact fun h => h.exists_sublist_wordProd_eq ω rfl
  · rintro ⟨σ, hσ, rfl⟩
    exact cs.bruhatLE_wordProd_of_sublist hω hσ

/-- The subword criterion as membership in the list of products of subwords. -/
theorem bruhatLE_wordProd_iff_mem {w : W} {ω : List B} (hω : cs.IsReduced ω) :
    cs.BruhatLE w (cs.wordProd ω) ↔ w ∈ ω.sublists.map cs.wordProd := by
  rw [cs.bruhatLE_iff_exists_sublist_wordProd_eq hω]
  simp only [List.mem_map, List.mem_sublists]

variable {cs} in
/-- **A standard parabolic subgroup is a lower set for the Bruhat order**: an element below an
element of `cs.parabolic J` lies in `cs.parabolic J`. -/
theorem BruhatLE.mem_parabolic {J : Set B} (h : cs.BruhatLE u w) (hw : w ∈ cs.parabolic J) :
    u ∈ cs.parabolic J := by
  -- A word for `w` with letters in `J` has a subword spelling `u`, whose letters are in `J` too.
  obtain ⟨ω, hωJ, rfl⟩ := cs.exists_wordProd_eq_of_mem_parabolic hw
  obtain ⟨σ, hσ, rfl⟩ := h.exists_sublist_wordProd_eq ω rfl
  exact cs.wordProd_mem_parabolic fun i hi ↦ hωJ i (hσ.subset hi)

/-- **A length-preserving homomorphism of Coxeter groups preserves and reflects the Bruhat
order.** -/
theorem bruhatLE_apply_iff_of_length_eq {B' H F : Type*} [Group H] {M' : CoxeterMatrix B'}
    [FunLike F W H] [MonoidHomClass F W H] (cs' : CoxeterSystem M' H) (φ : F)
    (hφ : ∀ w, cs'.length (φ w) = ℓ w) {u w : W} :
    cs'.BruhatLE (φ u) (φ w) ↔ cs.BruhatLE u w := by
  -- `φ` carries simple reflections to simple reflections, hence words to words.
  choose f hf using fun i ↦ cs'.length_eq_one_iff.mp ((hφ (cs.simple i)).trans (cs.length_simple i))
  have hword (ω : List B) : φ (π ω) = cs'.wordProd (ω.map f) := by
    induction ω with
    | nil => simp
    | cons i ω ih => simp [wordProd_cons, hf, ih]
  have hinj : Function.Injective φ := (injective_iff_map_eq_one φ).mpr fun w hw ↦ by
    rw [← cs.length_eq_zero_iff, ← hφ, hw, cs'.length_one]
  -- It carries the subwords of a reduced word bijectively onto the subwords of its image.
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hω' : cs'.IsReduced (ω.map f) := by
    rw [IsReduced, ← hword, hφ, hω.eq, List.length_map]
  rw [hword, cs'.bruhatLE_iff_exists_sublist_wordProd_eq hω',
    cs.bruhatLE_iff_exists_sublist_wordProd_eq hω]
  constructor
  · rintro ⟨τ, hτ, hprod⟩
    obtain ⟨σ, hσ, rfl⟩ := List.sublist_map_iff.mp hτ
    exact ⟨σ, hσ, hinj ((hword σ).trans hprod)⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ.map f, hσ.map f, (hword σ).symm⟩

/-- Pushing a Coxeter system through a group isomorphism preserves the Bruhat order. -/
@[simp]
theorem bruhatLE_map_iff {H : Type*} [Group H] (e : W ≃* H) {u w : W} :
    (cs.map e).BruhatLE (e u) (e w) ↔ cs.BruhatLE u w :=
  cs.bruhatLE_apply_iff_of_length_eq (cs.map e) e (cs.length_map e)

/-! ### Finite intervals -/

/-- Every principal lower set of Bruhat order is finite. No finiteness assumption on the
Coxeter group or its simple reflections is needed. -/
theorem finite_setOf_bruhatLE (w : W) : {u : W | cs.BruhatLE u w}.Finite := by
  -- A fixed word for the upper endpoint has finitely many subwords, and every element of the
  -- lower set is the product of one of them.
  obtain ⟨ω, -, hω⟩ := cs.exists_isReduced w
  refine ((ω.sublists.finite_toSet).image cs.wordProd).subset ?_
  intro u hu
  obtain ⟨σ, hσ, rfl⟩ := hu.exists_sublist_wordProd_eq ω hω.symm
  exact ⟨σ, List.mem_sublists.mpr hσ, rfl⟩

/-- Every closed Bruhat interval is finite, including when its endpoints are incomparable
(in which case the interval is empty). -/
theorem interval_finite (u v : W) :
    {w : W | cs.BruhatLE u w ∧ cs.BruhatLE w v}.Finite :=
  (cs.finite_setOf_bruhatLE v).subset fun _ hw => hw.2

/-- The lower endpoint belongs to every nonempty finite Bruhat interval. -/
theorem left_mem_interval_toFinset {u v : W} (huv : cs.BruhatLE u v) :
    u ∈ (cs.interval_finite u v).toFinset := by
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨cs.bruhatLE_refl u, huv⟩

/-- The upper endpoint belongs to every nonempty finite Bruhat interval. -/
theorem right_mem_interval_toFinset {u v : W} (huv : cs.BruhatLE u v) :
    v ∈ (cs.interval_finite u v).toFinset := by
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨huv, cs.bruhatLE_refl v⟩

variable [DecidableEq W] in
/-- Removing the lower endpoint of a finite Bruhat interval leaves comparable pairs with
strictly smaller length difference to the upper endpoint. -/
theorem bruhatLE_and_length_sub_lt_of_mem_interval_erase {u v a : W}
    (ha : a ∈ (cs.interval_finite u v).toFinset.erase u) :
    cs.BruhatLE u a ∧ cs.BruhatLE a v ∧
      cs.length v - cs.length a < cs.length v - cs.length u := by
  obtain ⟨hau, ha⟩ := Finset.mem_erase.mp ha
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
  have hlen := ha.1.length_lt_of_ne (Ne.symm hau)
  have hle := ha.2.length_le
  exact ⟨ha.1, ha.2, by omega⟩

/-- The locally finite order structure for the Bruhat partial order. Install it locally with
`letI := cs.bruhatPartialOrder` and `letI := cs.bruhatLocallyFiniteOrder` to use finite intervals
and incidence algebras. Like `bruhatPartialOrder`, this is data rather than a global instance,
since a group may carry more than one Coxeter system or order. -/
@[instance_reducible]
noncomputable def bruhatLocallyFiniteOrder :
    letI := cs.bruhatPartialOrder
    LocallyFiniteOrder W := by
  letI := cs.bruhatPartialOrder
  exact LocallyFiniteOrder.ofFiniteIcc (fun u v => cs.interval_finite u v)

/-- Finite intervals of the Bruhat partial order are the native Bruhat intervals. -/
theorem bruhatLocallyFiniteOrder_Icc (u v : W) :
    letI := cs.bruhatPartialOrder
    letI := cs.bruhatLocallyFiniteOrder
    Finset.Icc u v = (cs.interval_finite u v).toFinset := by
  let _ := cs.bruhatPartialOrder
  let _ := cs.bruhatLocallyFiniteOrder
  ext x
  simp only [Finset.mem_Icc, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rw [← cs.bruhatPartialOrder_le]

section

variable {cs}

/-- **Lifting property, lower form.** If `u ≤ w` and the simple reflection `s i` lengthens `u`,
then `u ≤ w * s i`. This is the substantial case of the lifting property when `s i` shortens `w`;
when it lengthens `w`, already `w ≤ w * s i`. -/
theorem BruhatLE.bruhatLE_mul_simple (h : cs.BruhatLE u w) {i : B}
    (hu : ¬cs.IsRightDescent u i) : cs.BruhatLE u (w * cs.simple i) := by
  obtain ⟨α, hαred, hαprod⟩ := cs.exists_isReduced (w * cs.simple i)
  have hwordProd : π (α ++ [i]) = w := by
    rw [cs.wordProd_append, cs.wordProd_singleton, ← hαprod, mul_assoc,
      cs.simple_mul_simple_self, mul_one]
  -- `u` is spelled by a reduced subword of `α ++ [i]`; it cannot use the last letter.
  obtain ⟨σ, hσsub, hσprod, hσlen⟩ :=
    h.exists_sublist_wordProd_eq_length_eq (α ++ [i]) hwordProd
  obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := List.sublist_append_iff.mp hσsub
  rcases List.sublist_singleton.mp hσ₂ with rfl | rfl
  · rw [List.append_nil] at hσprod
    rw [hαprod, ← hσprod]
    exact cs.bruhatLE_wordProd_of_sublist hαred hσ₁
  · have hprod : π σ₁ = u * cs.simple i := by
      rw [← hσprod, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    have hle := cs.length_wordProd_le σ₁
    rw [hprod, cs.not_isRightDescent_iff.mp hu] at hle
    rw [List.length_append, List.length_singleton] at hσlen
    omega

/-! The left-multiplication forms of the lifting property follow by inversion. -/

/-- At a left descent of the upper endpoint, left multiplication of the lower endpoint by the
same simple reflection remains below the original upper endpoint. -/
theorem BruhatLE.simple_mul_of_isLeftDescent (h : cs.BruhatLE u w) (i : B)
    (hw : cs.IsLeftDescent w i) : cs.BruhatLE (cs.simple i * u) w := by
  simpa only [mul_inv_rev, cs.inv_simple, inv_inv] using
    (h.inv.mul_simple_of_isRightDescent i (cs.isRightDescent_inv_iff.mpr hw)).inv

/-- At a left ascent of the upper endpoint, left multiplication of both endpoints by the same
simple reflection preserves Bruhat order. -/
theorem BruhatLE.simple_mul_of_not_isLeftDescent (h : cs.BruhatLE u w) (i : B)
    (hw : ¬cs.IsLeftDescent w i) : cs.BruhatLE (cs.simple i * u) (cs.simple i * w) := by
  simpa only [mul_inv_rev, cs.inv_simple, inv_inv] using
    (h.inv.mul_simple_of_not_isRightDescent i
      (cs.isRightDescent_inv_iff.not.mpr hw)).inv

/-- **Lifting property, lower left form.** If `u ≤ w` and the simple reflection `s i` lengthens
`u` on the left, then `u ≤ s i * w`. -/
theorem BruhatLE.bruhatLE_simple_mul (h : cs.BruhatLE u w) {i : B}
    (hu : ¬cs.IsLeftDescent u i) : cs.BruhatLE u (cs.simple i * w) := by
  simpa only [mul_inv_rev, cs.inv_simple, inv_inv] using
    (h.inv.bruhatLE_mul_simple (cs.isRightDescent_inv_iff.not.mpr hu)).inv

/-- At a left descent of the lower endpoint, left multiplication of both endpoints by that simple
reflection preserves Bruhat order. -/
theorem BruhatLE.simple_mul_simple_mul_of_isLeftDescent (h : cs.BruhatLE u w) {i : B}
    (hu : cs.IsLeftDescent u i) : cs.BruhatLE (cs.simple i * u) (cs.simple i * w) := by
  by_cases hw : cs.IsLeftDescent w i
  · exact (h.simple_mul_of_isLeftDescent i hw).bruhatLE_simple_mul
      (cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hu)
  · exact h.simple_mul_of_not_isLeftDescent i hw

/-- If the simple reflection `s i` lengthens `w` on the left, then the elements below `s i * w` are
those `u` for which `u` or `s i * u` lies below `w`. -/
theorem bruhatLE_simple_mul_iff {i : B} (hw : ¬cs.IsLeftDescent w i) :
    cs.BruhatLE u (cs.simple i * w) ↔ cs.BruhatLE u w ∨ cs.BruhatLE (cs.simple i * u) w := by
  constructor
  · intro h
    by_cases hu : cs.IsLeftDescent u i
    · exact .inr (by simpa using h.simple_mul_simple_mul_of_isLeftDescent hu)
    · exact .inl (by simpa using h.bruhatLE_simple_mul hu)
  · rintro (h | h)
    · exact h.trans ((cs.bruhatLE_refl w).bruhatLE_simple_mul hw)
    · simpa using h.simple_mul_of_not_isLeftDescent i hw

/-- At a right descent of the lower endpoint, right multiplication of both endpoints by that
simple reflection preserves Bruhat order. -/
theorem BruhatLE.mul_simple_mul_simple_of_isRightDescent (h : cs.BruhatLE u w) {i : B}
    (hu : cs.IsRightDescent u i) : cs.BruhatLE (u * cs.simple i) (w * cs.simple i) := by
  simpa only [mul_inv_rev, cs.inv_simple, inv_inv] using
    (h.inv.simple_mul_simple_mul_of_isLeftDescent (cs.isLeftDescent_inv_iff.mpr hu)).inv

/-- Translating both endpoints on the right by a simple reflection preserves an edge
unless the translation exchanges its endpoints. -/
theorem BruhatStep.mul_simple_of_ne (h : cs.BruhatStep u v) {i : B} (hne : u ≠ v * cs.simple i) :
    cs.BruhatStep (u * cs.simple i) (v * cs.simple i) := by
  by_cases hd : cs.IsRightDescent u i
  · obtain ⟨a, ha, he, hl⟩ := cs.bruhatStep_iff.mp h
    refine cs.bruhatStep_iff.mpr ⟨a, ha, by rw [he, mul_assoc], ?_⟩
    exact (h.bruhatLE.mul_simple_mul_simple_of_isRightDescent hd).length_lt_of_ne
      (fun e ↦ (ne_of_lt hl) (congrArg cs.length (mul_right_cancel e)))
  by_cases hv : cs.IsRightDescent v i
  · exact (h.eq_mul_simple_or_mul_simple i hd hv).resolve_left hne
  · exact h.mul_simple_of_not_isRightDescent i hv

/-! ### Two-sided multiplication by simple reflections -/

/-- Let `s` and `t` be simple reflections, and let `a * t ≤ v` for all `a ≤ s * w`. If `u ≤ w`, then
`u ≤ v`, or `s * u * t` is not longer than `u` and `s * u * t ≤ v`. -/
private theorem BruhatLE.bruhatLE_or_simple_mul_mul_simple (h : cs.BruhatLE u w) {i j : B}
    (hj : ∀ a, cs.BruhatLE a (cs.simple i * w) → cs.BruhatLE (a * cs.simple j) v) :
    cs.BruhatLE u v ∨ ℓ (cs.simple i * u * cs.simple j) ≤ ℓ u ∧
      cs.BruhatLE (cs.simple i * u * cs.simple j) v := by
  -- The hypothesis for `a = s w` or for `a = s w t` gives `s w ≤ v`.
  have hv : cs.BruhatLE (cs.simple i * w) v := by
    have hr := cs.bruhatLE_refl (cs.simple i * w)
    by_cases hd : cs.IsRightDescent (cs.simple i * w) j
    · simpa using hj _ (hr.mul_simple_of_isRightDescent j hd)
    · exact (hr.bruhatLE_mul_simple hd).trans (hj _ hr)
  by_cases hu : cs.IsLeftDescent u i
  · refine .inr ⟨?_, hj _ (h.simple_mul_simple_mul_of_isLeftDescent hu)⟩
    have := cs.length_mul_simple (cs.simple i * u) j
    have := cs.isLeftDescent_iff.mp hu
    omega
  · exact .inl ((h.bruhatLE_simple_mul hu).trans hv)

/-- **Two-sided lifting, for a product of the same length.** Let `s` and `t` be simple reflections
with `ℓ (s * w * t) = ℓ w`. If `u ≤ w`, then `u ≤ s * w * t`, or `s * u * t` is not longer than `u`
and `s * u * t ≤ s * w * t`. -/
theorem BruhatLE.bruhatLE_or_simple_mul_mul_simple_of_length_eq (h : cs.BruhatLE u w) {i j : B}
    (hw : ℓ (cs.simple i * w * cs.simple j) = ℓ w) :
    cs.BruhatLE u (cs.simple i * w * cs.simple j) ∨
      ℓ (cs.simple i * u * cs.simple j) ≤ ℓ u ∧
      cs.BruhatLE (cs.simple i * u * cs.simple j) (cs.simple i * w * cs.simple j) := by
  by_cases hi : cs.IsLeftDescent w i
  · -- `s` shortens `w`, and `t` lengthens `s w`.
    have hj : ¬cs.IsRightDescent (cs.simple i * w) j := by
      rw [cs.not_isRightDescent_iff, hw, cs.isLeftDescent_iff.mp hi]
    exact h.bruhatLE_or_simple_mul_mul_simple fun a ha ↦ ha.mul_simple_of_not_isRightDescent j hj
  by_cases hj : cs.IsRightDescent w j
  · -- `t` shortens `w`, and `s` lengthens `w t`.
    have hi' : ¬cs.IsLeftDescent (w * cs.simple j) i := by
      rw [cs.not_isLeftDescent_iff, ← mul_assoc, hw, cs.isRightDescent_iff.mp hj]
    rw [mul_assoc _ w, mul_assoc _ u]
    by_cases hu : cs.IsRightDescent u j
    · refine .inr ⟨?_,
        (h.mul_simple_mul_simple_of_isRightDescent hu).simple_mul_of_not_isLeftDescent i hi'⟩
      have := cs.length_simple_mul (u * cs.simple j) i
      have := cs.isRightDescent_iff.mp hu
      omega
    · exact .inl ((h.bruhatLE_mul_simple hu).trans ((cs.bruhatLE_refl _).bruhatLE_simple_mul hi'))
  · -- Both `s` and `t` lengthen `w`, so `w ≤ s w t`.
    exact .inl (h.trans (((cs.bruhatLE_refl w).bruhatLE_simple_mul hi).bruhatLE_mul_simple hj))

/-- **Two-sided lifting, for a shorter product.** Let `s` and `t` be simple reflections with
`ℓ (s * w * t) < ℓ w`. If `u ≤ w`, then `u ≤ s * w`, or `s * u * t` is not longer than `u` and
`s * u * t ≤ s * w`. -/
theorem BruhatLE.bruhatLE_or_simple_mul_mul_simple_of_length_lt (h : cs.BruhatLE u w) {i j : B}
    (hw : ℓ (cs.simple i * w * cs.simple j) < ℓ w) :
    cs.BruhatLE u (cs.simple i * w) ∨
      ℓ (cs.simple i * u * cs.simple j) ≤ ℓ u ∧
      cs.BruhatLE (cs.simple i * u * cs.simple j) (cs.simple i * w) := by
  refine h.bruhatLE_or_simple_mul_mul_simple fun a ha ↦ ha.mul_simple_of_isRightDescent j ?_
  have := cs.length_simple_mul w i
  have := cs.length_mul_simple (cs.simple i * w) j
  rw [cs.isRightDescent_iff]
  omega

end

/-! ### Minimal coset representatives -/

/-- **A minimal coset representative lies below every element of its coset.** If `u` has minimal
length in `u · cs.parabolic J` and `v ∈ cs.parabolic J`, then `u ≤ u * v`: lengths add, so a
reduced word for `u` followed by one for `v` is a reduced word for `u * v` containing the first as
a subword. -/
theorem IsMinimalCosetRep.bruhatLE_mul {J : Set B} {u : W} (hu : cs.IsMinimalCosetRep J u)
    {v : W} (hv : v ∈ cs.parabolic J) : cs.BruhatLE u (u * v) := by
  have hlen := cs.length_mul_of_isMinimalCosetRep hu hv
  obtain ⟨α, hα, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  have hαω := hα.append_of_length_mul hω hlen
  rw [← cs.wordProd_append]
  exact cs.bruhatLE_wordProd_of_sublist hαω (List.sublist_append_left α ω)

/-- **Minimal coset representatives are the Bruhat-least elements of their cosets.** -/
theorem isMinimalCosetRep_iff_forall_bruhatLE_mul {J : Set B} {u : W} :
    cs.IsMinimalCosetRep J u ↔ ∀ v ∈ cs.parabolic J, cs.BruhatLE u (u * v) :=
  ⟨fun hu _ hv ↦ hu.bruhatLE_mul cs hv, fun h ↦ cs.isMinimalCosetRep_iff.mpr fun i hi hdesc ↦
    (h _ (cs.simple_mem_parabolic hi)).length_le.not_gt (by rwa [IsRightDescent] at hdesc)⟩

/-- **Projection to minimal coset representatives is monotone.** If a minimal coset representative
`y` lies below an element `v * p` of the coset of `v`, then `y ≤ v`. -/
theorem IsMinimalCosetRep.bruhatLE_of_bruhatLE_mul {J : Set B} {y v p : W}
    (hy : cs.IsMinimalCosetRep J y) (hp : p ∈ cs.parabolic J)
    (h : cs.BruhatLE y (v * p)) : cs.BruhatLE y v := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ (v * p) = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases hmin : cs.IsMinimalCosetRep J (v * p)
    -- The minimal representative `v * p` lies below `v = (v * p) * p⁻¹`.
    · exact h.trans (by simpa using hmin.bruhatLE_mul cs (inv_mem hp))
    -- Remove a right descent `s i` of `v * p` with `i ∈ J`; it is not a right descent of `y`.
    obtain ⟨i, hi, hdesc⟩ : ∃ i ∈ J, cs.IsRightDescent (v * p) i := by
      simpa using hmin
    have h' := h.bruhatLE_mul_simple (cs.isMinimalCosetRep_iff.mp hy i hi)
    rw [mul_assoc] at h'
    have hlen := cs.isRightDescent_iff.mp hdesc
    rw [mul_assoc] at hlen
    exact ih _ (by omega) (mul_mem hp (cs.simple_mem_parabolic hi)) h' rfl

/-- The minimal coset representative of `w` lies below `w` in the Bruhat order. -/
theorem minimalCosetRep_bruhatLE (J : Set B) (w : W) : cs.BruhatLE (cs.minimalCosetRep J w) w := by
  simpa using (cs.isMinimalCosetRep_minimalCosetRep J w).bruhatLE_mul cs
    (inv_mem (cs.inv_mul_minimalCosetRep_mem J w))

variable {cs} in
/-- **Projection to minimal coset representatives is monotone** for the Bruhat order. -/
theorem BruhatLE.minimalCosetRep (J : Set B) (h : cs.BruhatLE v w) :
    cs.BruhatLE (cs.minimalCosetRep J v) (cs.minimalCosetRep J w) :=
  (cs.isMinimalCosetRep_minimalCosetRep J v).bruhatLE_of_bruhatLE_mul cs
    (inv_mem (cs.inv_mul_minimalCosetRep_mem J w))
    (by simpa using (cs.minimalCosetRep_bruhatLE J v).trans h)

/-- `y` is **covered by** `x` in the Bruhat order of the parabolic quotient `W / W_J`, modelled on
the minimal coset representatives: both are minimal coset representatives, `y < x`, and no minimal
coset representative lies strictly between them. -/
structure MinimalCosetRepCovBy (J : Set B) (y x : W) : Prop where
  /-- The lower element is a minimal coset representative. -/
  isMinimalCosetRep_left : cs.IsMinimalCosetRep J y
  /-- The upper element is a minimal coset representative. -/
  isMinimalCosetRep_right : cs.IsMinimalCosetRep J x
  /-- The lower element lies below the upper one. -/
  bruhatLE : cs.BruhatLE y x
  /-- The two elements are distinct. -/
  ne : y ≠ x
  /-- No minimal coset representative lies strictly between them. -/
  eq_or_eq : ∀ z, cs.IsMinimalCosetRep J z → cs.BruhatLE y z → cs.BruhatLE z x → z = y ∨ z = x

/-- **A simple reflection outside a standard parabolic subgroup covers the identity** in the Bruhat
order of the parabolic quotient. -/
theorem minimalCosetRepCovBy_one_simple {J : Set B} {i : B} (hi : cs.simple i ∉ cs.parabolic J) :
    cs.MinimalCosetRepCovBy J 1 (cs.simple i) where
  isMinimalCosetRep_left := cs.isMinimalCosetRep_one J
  isMinimalCosetRep_right := cs.isMinimalCosetRep_iff.mpr fun j hj hdesc ↦ hi <| by
    -- A right descent `s j` of `s i` satisfies `s i * s j = 1`, so `s i = s j` is parabolic.
    have hlen := cs.isRightDescent_iff.mp hdesc
    rw [cs.length_simple] at hlen
    have h1 : cs.simple i * cs.simple j = 1 := cs.length_eq_zero_iff.mp (by omega)
    rw [mul_eq_one_iff_eq_inv, cs.inv_simple] at h1
    exact h1 ▸ cs.simple_mem_parabolic hj
  bruhatLE := (cs.one_bruhatStep (cs.isReflection_simple i)).bruhatLE
  ne h := hi (h ▸ one_mem _)
  eq_or_eq z _ _ hz := by
    obtain ⟨σ, hσ, rfl⟩ := hz.exists_sublist_wordProd_eq [i] (cs.wordProd_singleton i)
    rcases List.sublist_singleton.mp hσ with rfl | rfl
    · exact Or.inl cs.wordProd_nil
    · exact Or.inr (cs.wordProd_singleton i)

/-- **A cover in the parabolic quotient comes from a reflection.** If `y` is covered by `x` among
the minimal coset representatives for `J`, then there is a reflection `t` with `t * x < x` in the
Bruhat graph such that `y` is the minimal representative of the coset of `t * x`. -/
theorem MinimalCosetRepCovBy.exists_isReflection {J : Set B} {y x : W}
    (h : cs.MinimalCosetRepCovBy J y x) :
    ∃ t, cs.IsReflection t ∧ cs.BruhatStep (t * x) x ∧ y⁻¹ * (t * x) ∈ cs.parabolic J := by
  -- The last edge of a Bruhat path from `y` to `x` ends with a reflection `t`.
  obtain ⟨c, hyc, t, ht, rfl, hlt⟩ := h.bruhatLE.cases_tail.resolve_left h.ne.symm
  have htc : t * (t * c) = c := by rw [← mul_assoc, ht.mul_self, one_mul]
  -- Project `c` to the minimal representative `v = c * p` of its coset.
  obtain ⟨p, hp, hv⟩ := cs.exists_isMinimalCosetRep J c
  have hyv : cs.BruhatLE y (c * p) :=
    h.isMinimalCosetRep_left.bruhatLE_of_bruhatLE_mul cs (inv_mem hp)
      (by rwa [mul_inv_cancel_right])
  have hvc : cs.BruhatLE (c * p) c := by
    simpa using hv.bruhatLE_mul cs (inv_mem hp)
  have hvx : cs.BruhatLE (c * p) (t * c) := hvc.tail ⟨t, ht, rfl, hlt⟩
  have hvne : c * p ≠ t * c := fun heq ↦ (hvc.length_le.trans_lt hlt).ne (congrArg _ heq)
  have hvy := (h.eq_or_eq _ hv hyv hvx).resolve_right hvne
  refine ⟨t, ht, ?_, ?_⟩
  · rw [htc]
    exact ⟨t, ht, rfl, hlt⟩
  · rw [htc, ← hvy, mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem hp

/-- A **saturated chain** of the parabolic quotient `W / W_J`, descending through covers: a
`RelSeries` `x₀, x₁, …, x_l` of minimal coset representatives, as elements of the subtype
`{w // cs.IsMinimalCosetRep J w}`, in which each `x_{i+1}` is covered by `x_i`
(`CoxeterSystem.MinimalCosetRepChain.minimalCosetRepCovBy`). Its length `l` is the number of
covers, and the chain of length `0` at `x` is `RelSeries.singleton _ x`. -/
abbrev MinimalCosetRepChain (J : Set B) : Type _ :=
  RelSeries {p : {w : W // cs.IsMinimalCosetRep J w} × {w : W // cs.IsMinimalCosetRep J w} |
    cs.MinimalCosetRepCovBy J p.2 p.1}

/-- Each step `x_{i+1} ⋖ x_i` of a saturated chain of `W / W_J` is a cover. -/
theorem MinimalCosetRepChain.minimalCosetRepCovBy {cs : CoxeterSystem M W} {J : Set B}
    (C : cs.MinimalCosetRepChain J) (i : Fin C.length) :
    cs.MinimalCosetRepCovBy J (C i.succ) (C i.castSucc) :=
  C.step i

/-- In a saturated chain `x₀ ⋗ x₁ ⋗ ⋯ ⋗ x_l` of `W / W_J`, a later element lies below an earlier
one in the Bruhat order. -/
theorem MinimalCosetRepChain.bruhatLE_of_le {cs : CoxeterSystem M W} {J : Set B}
    (C : cs.MinimalCosetRepChain J) {i j : Fin (C.length + 1)} (hij : i ≤ j) :
    cs.BruhatLE (C j) (C i) := by
  induction j using Fin.induction with
  | zero => obtain rfl := Fin.le_zero_iff.mp hij; exact cs.bruhatLE_refl _
  | succ j ih =>
    rcases hij.lt_or_eq with hij | rfl
    · exact (C.minimalCosetRepCovBy j).bruhatLE.trans (ih (Fin.le_castSucc_iff.mpr hij))
    · exact cs.bruhatLE_refl _

/-- The last element of a saturated chain of `W / W_J` lies below its first element in the Bruhat
order. -/
theorem MinimalCosetRepChain.bruhatLE_last_head {cs : CoxeterSystem M W} {J : Set B}
    (C : cs.MinimalCosetRepChain J) : cs.BruhatLE C.last C.head :=
  C.bruhatLE_of_le (Fin.zero_le _)

end CoxeterSystem
