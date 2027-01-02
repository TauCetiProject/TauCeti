/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GeneratingVector.Basic
public import TauCeti.GroupTheory.BranchTuple.Hurwitz.Basic
import TauCeti.GroupTheory.BranchTuple.Hurwitz.Pure
import Mathlib.Tactic.FinCases
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Braid equivalence of generating vectors

Moving the branch points of the quotient `X / G` of an action around each other changes the
branch entries `c₁, …, c_r` of its generating vector by the Hurwitz action of the braid group
`TauCeti.BraidGroup r` on branch tuples (`TauCeti.BranchTuple.hurwitzAction`), and leaves the
handle entries alone; changing the base point conjugates all entries simultaneously. Two
generating vectors `v` and `w` of signature `σ` are *braid equivalent* when a braid `β` and an
element `g : G` satisfy

`β • v.c = g • w.c`, `v.a = g • w.a`, `v.b = g • w.b`,

with `G` acting by simultaneous conjugation. This is an equivalence relation on `GenVector G σ`,
and its classes, the *braid classes*, refine the topological classes of actions.

The Hurwitz action preserves the ordered product of the branch entries and the subgroup they
generate, and it permutes the orders of the entries along the strands of the braid. So the moved
branch entries, together with the unchanged handle entries, again form a generating vector of
signature `σ` exactly when the periods are constant along the strand permutation of `β`; this is
`TauCeti.GenVector.hurwitz`. For any other braid the orders of the moved branch entries are the
periods of `σ` in an order that is no longer nondecreasing, so they are not the periods of any
`TauCeti.Signature`, and a further braid must sort them before the entries form a generating vector
again.

Simultaneously conjugate vectors are braid equivalent, so every braid class is a union of classes
up to simultaneous conjugation. With at most one branch point the two relations agree. In quotient
genus zero with at most three branch points of distinct periods they agree too: such a braid
equivalence must be realized by a pure braid, and on at most three strands pure braids act on
product-one tuples by simultaneous conjugation
(`TauCeti.BranchTuple.exists_hurwitzAction_eq_conj_smul_of_mem_pureSubgroup`). With repeated
periods the half-twist exchanging two entries of the same period can identify distinct classes.

For finite `G` there are finitely many braid classes, as `GenVector G σ` is finite.

## Main definitions

* `TauCeti.GenVector.hurwitz β v hβ`: the generating vector whose branch entries are moved by the
  braid `β`, when the periods are constant along its strand permutation.
* `TauCeti.GenVector.BraidEquiv`: braid equivalence of generating vectors.
* `TauCeti.GenVector.braidSetoid`, `TauCeti.GenVector.braidClass`: the setoid of braid
  equivalence and the braid class of a generating vector.

## Main results

* `TauCeti.GenVector.orderOf_hurwitzAction_c`: a braid permutes the orders of the branch entries
  along its strands.
* `TauCeti.GenVector.closure_range_hurwitzAction_c`: the moved branch entries generate `G`
  together with the handle entries.
* `TauCeti.GenVector.exists_eq_hurwitzAction_iff`: the moved entries form a generating vector of
  the same signature exactly when the periods are constant along the strand permutation.
* `TauCeti.GenVector.braidEquiv_iff_exists_hurwitz`: braid equivalence as an equation between
  generating vectors.
* `TauCeti.GenVector.braidClass_eq_braidClass_iff`, `TauCeti.GenVector.braidClass_smul`,
  `TauCeti.GenVector.braidClass_hurwitz`, `TauCeti.GenVector.orbitRel_le_braidSetoid`: braid
  classes, and their invariance under simultaneous conjugation and braids.
* `TauCeti.GenVector.braidEquiv_map_iff`, `TauCeti.GenVector.braidEquiv_mulAut_smul_iff`: group
  isomorphisms and automorphisms of `G` preserve braid equivalence.
* `TauCeti.GenVector.BraidEquiv.classMultiset_c_eq`: braid equivalent vectors have the same
  multiset of classes of branch entries.
* `TauCeti.GenVector.braidEquiv_iff_innClass_eq_of_r_le_one`: with at most one branch point,
  braid equivalence is simultaneous conjugation.
* `TauCeti.GenVector.braidEquiv_iff_innClass_eq_of_injective`: in quotient genus zero with at most
  three branch points of distinct periods, braid equivalence is simultaneous conjugation.

## References

* S. A. Broughton, *Classifying finite group actions on surfaces of low genus*, J. Pure Appl.
  Algebra 69 (1991), §2.
* T. Breuer, *Characters and Automorphism Groups of Compact Riemann Surfaces*, LMS Lecture Note
  Series 280, Cambridge University Press, 2000, §3 and §14.
* H. Völklein, *Groups as Galois groups*, Cambridge Stud. Adv. Math. 53 (1996), Chapter 9.
-/

public section

namespace TauCeti

namespace GenVector

open BraidGroup BranchTuple

variable {G : Type*} [Group G] {σ : Signature}

/-! ### Moving the branch entries by a braid -/

/-- **A braid permutes the orders of the branch entries along its strands**: the entry of `β • v.c`
at position `j` has the period at position `(permHom σ.r β)⁻¹ j` as its order. -/
theorem orderOf_hurwitzAction_c (v : GenVector G σ) (β : BraidGroup σ.r) (j : Fin σ.r) :
    orderOf (hurwitzAction β v.c j) = σ.m ((permHom σ.r β)⁻¹ j) := by
  rw [← (isConj_hurwitzAction_apply β v.c j).orderOf_eq, v.orderOf_c]

/-- The branch entries moved by a braid still generate `G` together with the handle entries. -/
theorem closure_range_hurwitzAction_c (v : GenVector G σ) (β : BraidGroup σ.r) :
    Subgroup.closure (Set.range v.a ∪ Set.range v.b ∪ Set.range (hurwitzAction β v.c)) = ⊤ := by
  rw [← v.closure_eq_top, Subgroup.closure_union, Subgroup.closure_union _ (Set.range v.c),
    ← generated_def (hurwitzAction β v.c), generated_hurwitzAction, generated_def]

/-- The generating vector obtained from `v` by letting the braid `β` act on its branch entries by
Hurwitz moves, with the same handle entries. It is a generating vector of the same signature
because the periods are constant along the strand permutation of `β`, the hypothesis `hβ`; this
holds for every pure braid (`TauCeti.GenVector.m_permHom_inv_apply_eq_of_mem_pureSubgroup`). -/
def hurwitz (β : BraidGroup σ.r) (v : GenVector G σ)
    (hβ : ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j) : GenVector G σ where
  a := v.a
  b := v.b
  c := hurwitzAction β v.c
  rel := by
    rw [← product_def (hurwitzAction β v.c), product_hurwitzAction, product_def]
    exact v.rel
  orderOf_c j := by rw [orderOf_hurwitzAction_c, hβ]
  closure_eq_top := v.closure_range_hurwitzAction_c β

section hurwitz

variable (β : BraidGroup σ.r) (v : GenVector G σ) (hβ : ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j)

@[simp]
theorem hurwitz_a : (v.hurwitz β hβ).a = v.a := (rfl)

@[simp]
theorem hurwitz_b : (v.hurwitz β hβ).b = v.b := (rfl)

@[simp]
theorem hurwitz_c : (v.hurwitz β hβ).c = hurwitzAction β v.c := (rfl)

/-- Moving the branch entries commutes with transport along a group isomorphism. -/
@[simp]
theorem hurwitz_map {H : Type*} [Group H] (e : G ≃* H) :
    (v.map e).hurwitz β hβ = (v.hurwitz β hβ).map e := by
  ext1
  · exact funext fun i ↦ by simp
  · exact funext fun i ↦ by simp
  · rw [hurwitz_c, map_c_eq_comp, map_c_eq_comp, hurwitz_c, hurwitzAction_comp]

/-- Moving the branch entries commutes with automorphisms of `G`. -/
@[simp]
theorem hurwitz_mulAut_smul (α : MulAut G) : (α • v).hurwitz β hβ = α • v.hurwitz β hβ := by
  rw [mulAut_smul_def, mulAut_smul_def, hurwitz_map]

/-- Moving the branch entries commutes with simultaneous conjugation. -/
@[simp]
theorem hurwitz_smul (g : G) : (g • v).hurwitz β hβ = g • v.hurwitz β hβ := by
  rw [← mulAut_conj_smul, ← mulAut_conj_smul, hurwitz_mulAut_smul]

end hurwitz

/-- The trivial braid does not move a generating vector. -/
@[simp]
theorem hurwitz_one (v : GenVector G σ) (h : ∀ j, σ.m ((permHom σ.r 1)⁻¹ j) = σ.m j) :
    v.hurwitz 1 h = v := by
  ext1
  · rfl
  · rfl
  · rw [hurwitz_c, map_one, Equiv.Perm.one_apply]

/-- Moving a generating vector by `β` and then by `β'` is moving it by `β' * β`. -/
@[simp]
theorem hurwitz_hurwitz (β β' : BraidGroup σ.r) (v : GenVector G σ)
    (hβ : ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j)
    (hβ' : ∀ j, σ.m ((permHom σ.r β')⁻¹ j) = σ.m j) :
    (v.hurwitz β hβ).hurwitz β' hβ' =
      v.hurwitz (β' * β) fun j ↦ by rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply, hβ, hβ'] := by
  ext1
  · rfl
  · rfl
  · rw [hurwitz_c, hurwitz_c, hurwitz_c, map_mul, Equiv.Perm.mul_apply]

/-- A pure braid keeps the periods in place, so it moves every generating vector of `σ` to a
generating vector of `σ`. -/
theorem m_permHom_inv_apply_eq_of_mem_pureSubgroup {β : BraidGroup σ.r}
    (hβ : β ∈ pureSubgroup σ.r) (j : Fin σ.r) : σ.m ((permHom σ.r β)⁻¹ j) = σ.m j := by
  rw [mem_pureSubgroup.1 hβ, inv_one, Equiv.Perm.one_apply]

/-- **The moved branch entries form a generating vector exactly when the periods allow it.** The
handle entries of `v` and the branch entries `β • v.c` form a generating vector of signature `σ`
exactly when the periods are constant along the strand permutation of `β`. -/
theorem exists_eq_hurwitzAction_iff (v : GenVector G σ) (β : BraidGroup σ.r) :
    (∃ w : GenVector G σ, w.a = v.a ∧ w.b = v.b ∧ w.c = hurwitzAction β v.c) ↔
      ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j := by
  refine ⟨fun ⟨w, _, _, hw⟩ j ↦ ?_, fun hβ ↦ ⟨v.hurwitz β hβ, rfl, rfl, rfl⟩⟩
  rw [← orderOf_hurwitzAction_c v β j, ← hw, w.orderOf_c]

/-! ### Braid equivalence -/

/-- **Braid equivalence** of generating vectors: `v` and `w` are braid equivalent when some braid
`β`, acting on the branch entries of `v` by Hurwitz moves, and simultaneous conjugation by some
`g : G` of the entries of `w` give the same tuples: `β • v.c = g • w.c`, `v.a = g • w.a` and
`v.b = g • w.b`. The handle entries are not moved by the braid. -/
def BraidEquiv (v w : GenVector G σ) : Prop :=
  ∃ (β : BraidGroup σ.r) (g : G), hurwitzAction β v.c = MulAut.conj g • w.c ∧
    v.a = MulAut.conj g • w.a ∧ v.b = MulAut.conj g • w.b

/-- The defining condition of braid equivalence. -/
theorem braidEquiv_iff {v w : GenVector G σ} :
    BraidEquiv v w ↔ ∃ (β : BraidGroup σ.r) (g : G), hurwitzAction β v.c = MulAut.conj g • w.c ∧
      v.a = MulAut.conj g • w.a ∧ v.b = MulAut.conj g • w.b :=
  Iff.rfl

/-- If the branch entries of `v` moved by `β` are simultaneously conjugate to those of `w`, then
the periods are constant along the strand permutation of `β`. -/
theorem m_permHom_inv_apply_eq {v w : GenVector G σ} {β : BraidGroup σ.r} {g : G}
    (h : hurwitzAction β v.c = MulAut.conj g • w.c) (j : Fin σ.r) :
    σ.m ((permHom σ.r β)⁻¹ j) = σ.m j := by
  rw [← orderOf_hurwitzAction_c v β j, h, ← smul_c_eq_conj_smul, (g • w).orderOf_c]

/-- Braid equivalence as an equation of generating vectors: `v` and `w` are braid equivalent
exactly when the vector obtained from `v` by a braid is simultaneously conjugate to `w`. -/
theorem braidEquiv_iff_exists_hurwitz {v w : GenVector G σ} :
    BraidEquiv v w ↔ ∃ (β : BraidGroup σ.r) (hβ : ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j) (g : G),
      v.hurwitz β hβ = g • w := by
  refine ⟨fun ⟨β, g, hc, ha, hb⟩ ↦ ⟨β, m_permHom_inv_apply_eq hc, g, ?_⟩,
    fun ⟨β, hβ, g, h⟩ ↦ ⟨β, g, ?_, ?_, ?_⟩⟩
  · ext1
    · rw [hurwitz_a, smul_a_eq_conj_smul, ha]
    · rw [hurwitz_b, smul_b_eq_conj_smul, hb]
    · rw [hurwitz_c, smul_c_eq_conj_smul, hc]
  · rw [← smul_c_eq_conj_smul, ← h, hurwitz_c]
  · rw [← smul_a_eq_conj_smul, ← h, hurwitz_a]
  · rw [← smul_b_eq_conj_smul, ← h, hurwitz_b]

namespace BraidEquiv

/-- Braid equivalence is reflexive. -/
@[refl]
protected theorem refl (v : GenVector G σ) : BraidEquiv v v :=
  ⟨1, 1, by simp⟩

/-- Braid equivalence is symmetric. -/
@[symm]
protected theorem symm {v w : GenVector G σ} (h : BraidEquiv v w) : BraidEquiv w v := by
  obtain ⟨β, g, hc, ha, hb⟩ := h
  refine ⟨β⁻¹, g⁻¹, ?_, ?_, ?_⟩
  · rw [map_inv MulAut.conj g, eq_inv_smul_iff, ← hurwitzAction_smul, ← hc, ← Equiv.Perm.mul_apply,
      ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  · rw [map_inv MulAut.conj g, eq_inv_smul_iff, ha]
  · rw [map_inv MulAut.conj g, eq_inv_smul_iff, hb]

/-- Braid equivalence is transitive. -/
@[trans]
protected theorem trans {u v w : GenVector G σ} (h : BraidEquiv u v) (h' : BraidEquiv v w) :
    BraidEquiv u w := by
  obtain ⟨β, hβ, g, h⟩ := braidEquiv_iff_exists_hurwitz.1 h
  obtain ⟨β', hβ', g', h'⟩ := braidEquiv_iff_exists_hurwitz.1 h'
  exact braidEquiv_iff_exists_hurwitz.2 ⟨β' * β, _, g * g', by
    rw [← hurwitz_hurwitz β β' u hβ hβ', h, hurwitz_smul, h', mul_smul]⟩

/-- Braid equivalence is an equivalence relation. -/
theorem equivalence : Equivalence (BraidEquiv (G := G) (σ := σ)) :=
  ⟨BraidEquiv.refl, BraidEquiv.symm, BraidEquiv.trans⟩

/-- Simultaneously conjugate generating vectors are braid equivalent. -/
theorem smul_left (g : G) (v : GenVector G σ) : BraidEquiv (g • v) v :=
  ⟨1, g, by simp [smul_c_eq_conj_smul], smul_a_eq_conj_smul g v, smul_b_eq_conj_smul g v⟩

/-- A generating vector is braid equivalent to the vector obtained from it by a braid. -/
theorem hurwitz_left (β : BraidGroup σ.r) (v : GenVector G σ)
    (hβ : ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j) : BraidEquiv (v.hurwitz β hβ) v :=
  BraidEquiv.symm ⟨β, 1, by simp⟩

/-- Transport along a group isomorphism preserves braid equivalence. -/
theorem map {H : Type*} [Group H] {v w : GenVector G σ} (h : BraidEquiv v w) (e : G ≃* H) :
    BraidEquiv (v.map e) (w.map e) := by
  obtain ⟨β, hβ, g, h⟩ := braidEquiv_iff_exists_hurwitz.1 h
  exact braidEquiv_iff_exists_hurwitz.2 ⟨β, hβ, e g, by rw [hurwitz_map, h, GenVector.map_smul]⟩

/-- Applying an automorphism of `G` to both vectors preserves braid equivalence. -/
theorem mulAut_smul {v w : GenVector G σ} (h : BraidEquiv v w) (α : MulAut G) :
    BraidEquiv (α • v) (α • w) := by
  rw [mulAut_smul_def, mulAut_smul_def]
  exact h.map α

/-- Braid equivalent vectors have the same multiset of classes of branch entries. -/
theorem classMultiset_c_eq {v w : GenVector G σ} (h : BraidEquiv v w) :
    classMultiset v.c = classMultiset w.c := by
  obtain ⟨β, g, hc, -, -⟩ := braidEquiv_iff.1 h
  rw [← classMultiset_hurwitzAction β v.c, hc, classMultiset_conj_smul]

end BraidEquiv

/-- Transport along a group isomorphism preserves and reflects braid equivalence. -/
@[simp]
theorem braidEquiv_map_iff {H : Type*} [Group H] {v w : GenVector G σ} (e : G ≃* H) :
    BraidEquiv (v.map e) (w.map e) ↔ BraidEquiv v w :=
  ⟨fun h ↦ by simpa using h.map e.symm, fun h ↦ h.map e⟩

/-- Automorphisms of `G` preserve and reflect braid equivalence. -/
@[simp]
theorem braidEquiv_mulAut_smul_iff {v w : GenVector G σ} (α : MulAut G) :
    BraidEquiv (α • v) (α • w) ↔ BraidEquiv v w := by
  rw [mulAut_smul_def, mulAut_smul_def, braidEquiv_map_iff]

/-! ### Braid classes -/

variable (G σ) in
/-- The setoid of braid equivalence on the generating vectors of `G` with signature `σ`. Its
quotient is the set of braid classes, which is finite when `G` is. -/
def braidSetoid : Setoid (GenVector G σ) :=
  ⟨BraidEquiv, BraidEquiv.equivalence⟩

@[simp]
theorem braidSetoid_apply {v w : GenVector G σ} : braidSetoid G σ v w ↔ BraidEquiv v w :=
  Iff.rfl

/-- The **braid class** of a generating vector, its class up to braid equivalence. -/
def braidClass (v : GenVector G σ) : Quotient (braidSetoid G σ) :=
  Quotient.mk _ v

theorem braidClass_def (v : GenVector G σ) : v.braidClass = Quotient.mk _ v := (rfl)

/-- Two generating vectors have the same braid class exactly when they are braid equivalent. -/
theorem braidClass_eq_braidClass_iff {v w : GenVector G σ} :
    v.braidClass = w.braidClass ↔ BraidEquiv v w :=
  Quotient.eq

theorem braidClass_surjective : Function.Surjective (braidClass : GenVector G σ → _) :=
  Quotient.mk_surjective

/-- Simultaneously conjugate generating vectors have the same braid class. -/
@[simp]
theorem braidClass_smul (g : G) (v : GenVector G σ) : (g • v).braidClass = v.braidClass :=
  braidClass_eq_braidClass_iff.2 (BraidEquiv.smul_left g v)

/-- The vector obtained from `v` by a braid has the braid class of `v`. -/
@[simp]
theorem braidClass_hurwitz (β : BraidGroup σ.r) (v : GenVector G σ)
    (hβ : ∀ j, σ.m ((permHom σ.r β)⁻¹ j) = σ.m j) :
    (v.hurwitz β hβ).braidClass = v.braidClass :=
  braidClass_eq_braidClass_iff.2 (BraidEquiv.hurwitz_left β v hβ)

/-- Simultaneous conjugacy implies braid equivalence. -/
theorem BraidEquiv.of_innClass_eq {v w : GenVector G σ} (h : v.innClass = w.innClass) :
    BraidEquiv v w := by
  obtain ⟨g, rfl⟩ := innClass_eq_innClass_iff.1 h
  exact (BraidEquiv.smul_left g v).symm

/-- Every braid class is a union of classes up to simultaneous conjugation: the orbit relation of
simultaneous conjugation is finer than braid equivalence. -/
theorem orbitRel_le_braidSetoid : MulAction.orbitRel G (GenVector G σ) ≤ braidSetoid G σ :=
  fun _ _ ⟨g, hg⟩ ↦ hg ▸ BraidEquiv.smul_left g _

/-! ### Comparison with simultaneous conjugation -/

/-- **With at most one branch point, braid equivalence is simultaneous conjugation.** -/
theorem braidEquiv_iff_innClass_eq_of_r_le_one (hr : σ.r ≤ 1) {v w : GenVector G σ} :
    BraidEquiv v w ↔ v.innClass = w.innClass := by
  refine ⟨fun h ↦ ?_, BraidEquiv.of_innClass_eq⟩
  obtain ⟨β, hβ, g, h⟩ := braidEquiv_iff_exists_hurwitz.1 h
  obtain rfl := eq_one_of_le_one hr β
  rw [hurwitz_one] at h
  rw [h, innClass_smul]

/-- **Braid classes are inner classes for three distinct periods.** In quotient genus zero with at
most three branch points of pairwise distinct periods, two generating vectors are braid equivalent
exactly when they are simultaneously conjugate. -/
theorem braidEquiv_iff_innClass_eq_of_injective (hh : σ.h = 0) (hr : σ.r ≤ 3)
    (hm : Function.Injective σ.m) {v w : GenVector G σ} :
    BraidEquiv v w ↔ v.innClass = w.innClass := by
  refine ⟨fun ⟨β, g, hc, _, _⟩ ↦ ?_, BraidEquiv.of_innClass_eq⟩
  -- A braid relating the two vectors fixes every strand, so it is pure, and on at most three
  -- strands a pure braid acts on the product-one tuple of branch entries by conjugation.
  have hβ : β ∈ pureSubgroup σ.r :=
    mem_pureSubgroup.2 (inv_eq_one.1 (Equiv.ext fun j ↦ hm (m_permHom_inv_apply_eq hc j)))
  obtain ⟨g', hg'⟩ :=
    exists_hurwitzAction_eq_conj_smul_of_mem_pureSubgroup hr hβ (v.product_c_eq_one hh)
  refine innClass_eq_innClass_iff.2 ⟨g⁻¹ * g', ?_⟩
  ext1
  · exact funext fun i ↦ absurd i.isLt (by omega)
  · exact funext fun i ↦ absurd i.isLt (by omega)
  · rw [smul_c_eq_conj_smul, map_mul, mul_smul, ← hg', hc, map_inv MulAut.conj g, inv_smul_smul]

/-! ### Examples -/

/-- The signature `(0; 3, 3)`. -/
private abbrev sig33 : Signature where
  h := 0
  r := 2
  m _ := 3
  two_le _ := by decide
  mono _ _ _ := le_rfl

/-- The generating vector of `C₃` with signature `(0; 3, 3)` and branch entries `(x, -x)`. -/
private def vec33 (x : ZMod 3) (hx : x ≠ 0) : GenVector (Multiplicative (ZMod 3)) sig33 where
  a := Fin.elim0
  b := Fin.elim0
  c := ![.ofAdd x, .ofAdd (-x)]
  rel := by simp [List.ofFn_succ]
  orderOf_c j := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have h3 : ∀ y : ZMod 3, y ≠ 0 → orderOf (Multiplicative.ofAdd y) = 3 := by
      intro y hy
      refine orderOf_eq_prime ?_ (by simpa using hy)
      revert y; decide
    fin_cases j
    · exact h3 x hx
    · exact h3 (-x) (neg_ne_zero.2 hx)
  closure_eq_top := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [eq_top_iff]
    rintro y -
    have hmem : Multiplicative.ofAdd x ∈ Subgroup.closure
        (Set.range (Fin.elim0 : Fin 0 → Multiplicative (ZMod 3)) ∪ Set.range Fin.elim0 ∪
          Set.range ![Multiplicative.ofAdd x, .ofAdd (-x)]) :=
      Subgroup.subset_closure (Or.inr ⟨0, rfl⟩)
    exact Subgroup.zpowers_le.2 hmem
      (mem_zpowers_of_prime_card (p := 3) (by simp) (by simpa using hx))

/-- **Braid classes are coarser than inner classes.** In the cyclic group of order `3` with
signature `(0; 3, 3)`, the generating vectors with branch entries `(1, 2)` and `(2, 1)` are braid
equivalent, by the elementary braid, but not simultaneously conjugate. -/
example : BraidEquiv (vec33 1 one_ne_zero) (vec33 2 (by decide)) ∧
    (vec33 1 one_ne_zero).innClass ≠ (vec33 2 (by decide)).innClass := by
  refine ⟨⟨sigma ⟨0, by simp⟩, 1, ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun h ↦ ?_⟩
  · -- On two strands the only Hurwitz move acts on the positions `0` and `1`.
    have h₀ (i : Fin (sig33.r - 1)) : strand i = 0 := Fin.ext (by have := i.isLt; simp)
    have h₁ (i : Fin (sig33.r - 1)) : strandSucc i = 1 := Fin.ext (by have := i.isLt; simp)
    funext k
    fin_cases k <;>
      simp only [hurwitzAction_sigma, map_one, one_smul, hurwitzMove_apply, h₀, h₁] <;>
      decide
  · have := congrArg (fun v ↦ v.c 0) (innClass_injective h)
    exact absurd this (by decide)

end GenVector

end TauCeti
