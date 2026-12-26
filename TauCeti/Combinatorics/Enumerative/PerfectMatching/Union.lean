/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.InvolutionTransversal
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Bipartite
public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.Symmetric.ClassSize
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import TauCeti.GroupTheory.Perm.Cycle.Colouring
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# The union of two perfect matchings

Let `D` and `E` be perfect matchings of `α`. Colour the arcs of `D` red and those of `E` blue, and
keep an arc of `D` apart from an arc of `E` even when they join the same two points. In this
two-coloured multigraph every point lies on one arc of each colour, so its connected components
are cycles along which the colours alternate, and a component with `2 r` points is a cycle with `r`
arcs of each colour. For `r = 1` it consists of two coincident arcs. The multiset of the numbers `r`
is the *cycle type of the union*, `TauCeti.PerfectMatching.unionCycleType D E`.

The cycle type of the union is a complete invariant of the pair `(D, E)` up to relabelling of the
points. The reason is a normal form. An alternating cycle has even length, so the points can be
divided into two halves such that every arc, red or blue, joins the two halves: a common
transversal of the involutions `D` and `E`. The arcs of `D` identify the two halves with each other,
and then `E` becomes a permutation of one half, whose cycle type is that of the union.

The same normal form counts the matchings `E` with a prescribed cycle type `m` relative to a fixed
`D`: each of them has `2 ^ ℓ` common transversals with `D`, one binary choice for each of the `ℓ`
cycles.

## Main definitions

* `TauCeti.PerfectMatching.unionSetoid D E`: two points are related when they lie on the same
  alternating cycle of `D` and `E`.
* `TauCeti.PerfectMatching.unionCycleType D E`: the multiset of the half-lengths of the alternating
  cycles.
* `TauCeti.PerfectMatching.unionPartition`: this multiset as a partition of `n`, for matchings of
  `2 n` points.
* `TauCeti.IsInvolutionTransversal.sumEquiv`: a transversal `T` of a perfect matching of `α`
  identifies `α` with `T ⊕ T`.

## Main results

* `TauCeti.PerfectMatching.unionCycleType_ofEquiv`: for two matchings between the summands of
  `α ⊕ β`, given by `e, e' : α ≃ β`, the cycle type of the union is that of `e.symm ∘ e'`.
* `TauCeti.PerfectMatching.two_nsmul_unionCycleType`: the cycle type of the permutation `D * E` is
  that of the union with every part repeated.
* `TauCeti.PerfectMatching.exists_congr_ofEquiv_eq`: the normal form of a pair of matchings.
* `TauCeti.PerfectMatching.exists_congr_eq_and_congr_eq_iff`: two pairs of matchings differ by a
  relabelling of the points exactly when their unions have the same cycle type.
* `TauCeti.PerfectMatching.card_isInvolutionTransversal_pair`: two matchings have `2 ^ ℓ` common
  transversals, where `ℓ` is the number of alternating cycles.
* `TauCeti.PerfectMatching.card_unionCycleType_eq_mul`: among the matchings of `2 n` points, those
  whose union with a fixed one has the cycle type `μ`, a partition of `n` with `ℓ` parts, number
  `2 ^ n * n ! / (2 ^ ℓ * z_μ)`; in particular there is one
  (`TauCeti.PerfectMatching.exists_unionCycleType_eq`).

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VII.2, pp. 401–402.
-/

public section

open Equiv Equiv.Perm Finset
open scoped Nat

namespace TauCeti

variable {α β γ : Type*}

/-! ### The halves cut out by a transversal -/

namespace IsInvolutionTransversal

variable [Fintype α] {D : PerfectMatching α} {T : Finset α}

/-- A transversal `T` of a perfect matching of `α` identifies `α` with two copies of `T`: the
first copy is `T` itself and the second one consists of the partners of its elements. -/
def sumEquiv [DecidableEq α] (hT : IsInvolutionTransversal D.val univ T) :
    {x // x ∈ T} ⊕ {x // x ∈ T} ≃ α :=
  ((Equiv.refl _).sumCongr
    (D.val.subtypeEquiv fun a ↦ hT.mem_iff_notMem a (mem_univ a))).trans (Equiv.sumCompl (· ∈ T))

variable [DecidableEq α]

@[simp]
theorem sumEquiv_inl (hT : IsInvolutionTransversal D.val univ T) (x : {x // x ∈ T}) :
    hT.sumEquiv (.inl x) = x := (rfl)

@[simp]
theorem sumEquiv_inr (hT : IsInvolutionTransversal D.val univ T) (x : {x // x ∈ T}) :
    hT.sumEquiv (.inr x) = D.val x := (rfl)

@[simp]
theorem sumEquiv_symm_coe (hT : IsInvolutionTransversal D.val univ T) (x : {x // x ∈ T}) :
    hT.sumEquiv.symm x = .inl x := by
  rw [Equiv.symm_apply_eq, sumEquiv_inl]

@[simp]
theorem sumEquiv_symm_apply_coe (hT : IsInvolutionTransversal D.val univ T) (x : {x // x ∈ T}) :
    hT.sumEquiv.symm (D.val x) = .inr x := by
  rw [Equiv.symm_apply_eq, sumEquiv_inr]

/-- Under the identification of `α` with two copies of a transversal of `D`, the matching `D`
joins the two copies of each point. -/
@[simp]
theorem congr_sumEquiv_ofEquiv_refl (hT : IsInvolutionTransversal D.val univ T) :
    PerfectMatching.congr hT.sumEquiv (.ofEquiv (Equiv.refl _)) = D := by
  ext a
  obtain ⟨x | x, rfl⟩ := hT.sumEquiv.surjective a <;> simp

/-- A transversal `T` of `D` is also a transversal of `E` exactly when, under the identification of
`α` with two copies of `T`, the matching `E` is given by a permutation of `T`. -/
theorem isInvolutionTransversal_iff_exists_congr_sumEquiv_eq
    (hT : IsInvolutionTransversal D.val univ T) {E : PerfectMatching α} :
    IsInvolutionTransversal E.val univ T ↔
      ∃ c : Perm {x // x ∈ T}, PerfectMatching.congr hT.sumEquiv (.ofEquiv c) = E := by
  have hmem (x : {x // x ∈ T}) : D.val x ∉ T := hT.map_notMem_of_mem x.property
  constructor
  · intro hE
    have hval (z) : hT.sumEquiv ((PerfectMatching.congr hT.sumEquiv.symm E).val z) =
        E.val (hT.sumEquiv z) := by
      simp
    obtain ⟨c, hc⟩ := (PerfectMatching.congr hT.sumEquiv.symm E).exists_eq_ofEquiv_iff.2 ⟨by
      intro x
      by_contra h
      obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (Sum.not_isRight.1 h)
      have := hval (.inl x)
      rw [hy, sumEquiv_inl, sumEquiv_inl] at this
      exact hE.map_notMem_of_mem x.property (this ▸ y.property), by
      intro x
      by_contra h
      obtain ⟨y, hy⟩ := Sum.isRight_iff.1 (Sum.not_isLeft.1 h)
      have := hval (.inr x)
      rw [hy, sumEquiv_inr, sumEquiv_inr] at this
      exact hmem y (this ▸ hE.map_mem_of_notMem (mem_univ _) (hmem x))⟩
    exact ⟨c, by rw [← hc, PerfectMatching.congr_trans, Equiv.symm_trans_self,
      PerfectMatching.congr_refl]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨subset_univ _, fun a _ ↦ ?_⟩
    obtain ⟨x | x, rfl⟩ := hT.sumEquiv.surjective a <;> simp [hmem]

end IsInvolutionTransversal

namespace PerfectMatching

/-- Transporting a perfect matching and a set of points along an equivalence does not change
whether the set is a transversal. -/
theorem isInvolutionTransversal_congr_map_iff [Fintype α] [Fintype β] (e : α ≃ β)
    {D : PerfectMatching α} {T : Finset α} :
    IsInvolutionTransversal (congr e D).val univ (T.map e.toEmbedding) ↔
      IsInvolutionTransversal D.val univ T := by
  refine ⟨fun h ↦ ⟨subset_univ _, fun a _ ↦ ?_⟩, fun h ↦ ⟨subset_univ _, fun b _ ↦ ?_⟩⟩
  · simpa [congr_val_apply_apply] using h.mem_iff_notMem (e a) (mem_univ _)
  · obtain ⟨a, rfl⟩ := e.surjective b
    simpa [congr_val_apply_apply] using h.mem_iff_notMem a (mem_univ _)

/-! ### Alternating cycles -/

/-- Two points are related by `unionSetoid D E` when they lie on the same alternating cycle of the
perfect matchings `D` and `E`, that is, when one is reached from the other along arcs of `D` and
of `E`. -/
def unionSetoid (D E : PerfectMatching α) : Setoid α :=
  Relation.EqvGen.setoid fun a b ↦ b = E.val a ∨ b = D.val a

/-- The two ends of an arc of `D` lie on the same alternating cycle. -/
theorem unionSetoid_apply_left (D E : PerfectMatching α) (a : α) :
    unionSetoid D E a (D.val a) := .rel _ _ (.inr rfl)

/-- The two ends of an arc of `E` lie on the same alternating cycle. -/
theorem unionSetoid_apply_right (D E : PerfectMatching α) (a : α) :
    unionSetoid D E a (E.val a) := .rel _ _ (.inl rfl)

/-- A function taking the same value at the two ends of every arc of `D` and of `E` is constant on
the alternating cycles. -/
theorem apply_eq_of_unionSetoid {D E : PerfectMatching α} {m : α → γ}
    (hD : ∀ a, m (D.val a) = m a) (hE : ∀ a, m (E.val a) = m a) {a b : α}
    (h : unionSetoid D E a b) : m a = m b := by
  induction h with
  | rel a b h => rcases h with rfl | rfl <;> simp [hD, hE]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

/-- The alternating cycles do not depend on the order of the two matchings. -/
theorem unionSetoid_comm (D E : PerfectMatching α) : unionSetoid D E = unionSetoid E D := by
  simp only [unionSetoid, or_comm]

/-- The alternating cycle of `x` consists of the cycle of `x` and the cycle of `E x` under the
permutation `D * E`. -/
theorem unionSetoid_iff_sameCycle {D E : PerfectMatching α} {x y : α} :
    unionSetoid D E x y ↔
      (D.val * E.val).SameCycle x y ∨ (D.val * E.val).SameCycle (E.val x) y :=
  D.prop.involutive.eqvGen_iff_sameCycle E.prop.involutive

/-- **The cycle type of the union of two perfect matchings.** The union of `D` and `E`, with
coincident arcs kept distinct, consists of cycles along which arcs of `D` and of `E` alternate; an
alternating cycle through `2 r` points contributes the part `r`. -/
noncomputable def unionCycleType [Finite α] (D E : PerfectMatching α) : Multiset ℕ :=
  letI := Fintype.ofFinite (Quotient (unionSetoid D E))
  (univ : Finset (Quotient (unionSetoid D E))).val.map
    fun q ↦ Nat.card {x // Quotient.mk (unionSetoid D E) x = q} / 2

/-- The cycle type of the union, read through any function `m` onto a finite type whose fibres are
the alternating cycles. -/
theorem unionCycleType_eq_map_univ [Finite α] [Fintype γ] {D E : PerfectMatching α} (m : α → γ)
    (hs : Function.Surjective m) (hm : ∀ x y, unionSetoid D E x y ↔ m x = m y) :
    unionCycleType D E = (univ : Finset γ).val.map fun c ↦ Nat.card {x // m x = c} / 2 := by
  let := Fintype.ofFinite (Quotient (unionSetoid D E))
  let ε : Quotient (unionSetoid D E) ≃ γ := Equiv.ofBijective
    (Quotient.lift m fun x y h ↦ (hm x y).1 h)
    ⟨by rintro ⟨x⟩ ⟨y⟩ h; exact Quotient.sound ((hm x y).2 h),
      fun c ↦ (hs c).elim fun x hx ↦ ⟨Quotient.mk _ x, hx⟩⟩
  have hε (x : α) : ε (Quotient.mk _ x) = m x := rfl
  rw [← Multiset.map_univ_val_equiv ε, Multiset.map_map, unionCycleType]
  refine Multiset.map_congr rfl fun q _ ↦ ?_
  simp only [Function.comp_apply, ← hε, ε.injective.eq_iff]

/-- The cycle type of the union does not depend on the order of the two matchings. -/
theorem unionCycleType_comm [Finite α] (D E : PerfectMatching α) :
    unionCycleType D E = unionCycleType E D := by
  let := Fintype.ofFinite (Quotient (unionSetoid E D))
  exact unionCycleType_eq_map_univ (Quotient.mk (unionSetoid E D)) Quotient.mk_surjective
    fun x y ↦ by rw [unionSetoid_comm D E]; exact Quotient.eq.symm

/-- The cycle type of the union has one part for each alternating cycle. -/
theorem card_unionCycleType [Finite α] (D E : PerfectMatching α) :
    Multiset.card (unionCycleType D E) = Nat.card (Quotient (unionSetoid D E)) := by
  let := Fintype.ofFinite (Quotient (unionSetoid D E))
  rw [unionCycleType_eq_map_univ (Quotient.mk (unionSetoid D E)) Quotient.mk_surjective
    fun _ _ ↦ Quotient.eq.symm, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Nat.card_eq_fintype_card]

/-- Relabelling the points along `e` relabels the alternating cycles. -/
@[simp]
theorem unionSetoid_congr_apply_apply_iff (e : α ≃ β) {D E : PerfectMatching α} {x y : α} :
    unionSetoid (congr e D) (congr e E) (e x) (e y) ↔ unionSetoid D E x y := by
  constructor
  · intro h
    have := apply_eq_of_unionSetoid (m := fun b ↦ Quotient.mk (unionSetoid D E) (e.symm b))
      (fun b ↦ Quotient.sound ?_) (fun b ↦ Quotient.sound ?_) h
    · simpa using Quotient.exact this
    · simpa [congr_val_apply] using (unionSetoid D E).symm (unionSetoid_apply_left D E (e.symm b))
    · simpa [congr_val_apply] using (unionSetoid D E).symm (unionSetoid_apply_right D E (e.symm b))
  · intro h
    refine Quotient.exact (apply_eq_of_unionSetoid
      (m := fun a ↦ Quotient.mk (unionSetoid (congr e D) (congr e E)) (e a))
      (fun a ↦ Quotient.sound ?_) (fun a ↦ Quotient.sound ?_) h)
    · rw [← congr_val_apply_apply]
      exact (unionSetoid _ _).symm (unionSetoid_apply_left _ _ _)
    · rw [← congr_val_apply_apply]
      exact (unionSetoid _ _).symm (unionSetoid_apply_right _ _ _)

/-- Relabelling the points does not change the cycle type of the union of two matchings. -/
@[simp]
theorem unionCycleType_congr [Finite α] [Finite β] (e : α ≃ β) (D E : PerfectMatching α) :
    unionCycleType (congr e D) (congr e E) = unionCycleType D E := by
  let S := unionSetoid (congr e D) (congr e E)
  let := Fintype.ofFinite (Quotient S)
  rw [unionCycleType_eq_map_univ (Quotient.mk S) Quotient.mk_surjective
      fun _ _ ↦ Quotient.eq.symm,
    unionCycleType_eq_map_univ (Quotient.mk S ∘ e) (Quotient.mk_surjective.comp e.surjective)
      fun x y ↦ (unionSetoid_congr_apply_apply_iff e).symm.trans Quotient.eq.symm]
  refine Multiset.map_congr rfl fun q _ ↦ congrArg (· / 2) (Nat.card_congr ?_)
  exact (e.subtypeEquiv fun _ ↦ Iff.rfl).symm

/-- For the matchings of `α ⊕ β` given by two bijections `e, e' : α ≃ β`, the alternating cycles are
the cycles of the permutation `e.symm ∘ e'` of `α`, each together with its image under `e`. -/
theorem unionSetoid_ofEquiv_iff {e e' : α ≃ β} {x y : α ⊕ β} :
    unionSetoid (ofEquiv e) (ofEquiv e') x y ↔
      SameCycle (e'.trans e.symm) (Sum.elim id e.symm x) (Sum.elim id e.symm y) := by
  set c : Perm α := e'.trans e.symm with hc
  have hce (a : α) : e (c a) = e' a := by simp [hc]
  constructor
  · intro h
    refine Quotient.exact (apply_eq_of_unionSetoid
      (m := fun z ↦ Quotient.mk (SameCycle.setoid c) (Sum.elim id e.symm z)) ?_ ?_ h)
    · rintro (a | b) <;> simp
    · rintro (a | b)
      · have h : c.SameCycle (c a) a := (SameCycle.refl c a).apply_left
        simpa [← hce] using Quotient.sound (s := SameCycle.setoid c) h
      · obtain ⟨a, rfl⟩ := e'.surjective b
        have h : c.SameCycle a (c a) := (SameCycle.refl c a).apply_right
        simpa [c] using Quotient.sound (s := SameCycle.setoid c) h
  · intro h
    let S := unionSetoid (ofEquiv e) (ofEquiv e')
    -- Every point lies on the alternating cycle of its partner in the first summand.
    have hl (z : α ⊕ β) : S z (.inl (Sum.elim id e.symm z)) := by
      rcases z with a | b
      · exact S.refl _
      · simpa using unionSetoid_apply_left (ofEquiv e) (ofEquiv e') (.inr b)
    refine S.trans (hl x) (S.trans (Quotient.exact (h.apply_eq_of_apply_eq
      (f := fun a ↦ Quotient.mk S (.inl a)) fun a ↦ Quotient.sound ?_)) (S.symm (hl y)))
    refine S.trans (unionSetoid_apply_left (ofEquiv e) (ofEquiv e') _) (S.symm ?_)
    simpa [hce] using unionSetoid_apply_right (ofEquiv e) (ofEquiv e') (.inl a)

/-- For the matchings of `α ⊕ β` given by two bijections `e, e' : α ≃ β`, the cycle type of the
union is the cycle type of the permutation `e.symm ∘ e'` of `α`, fixed points included. -/
@[simp]
theorem unionCycleType_ofEquiv [Fintype α] [DecidableEq α] [Finite β] (e e' : α ≃ β) :
    unionCycleType (ofEquiv e) (ofEquiv e') = fullCycleType (e'.trans e.symm) := by
  set c : Perm α := e'.trans e.symm
  let := Fintype.ofFinite (Quotient (SameCycle.setoid c))
  let q := Quotient.mk (SameCycle.setoid c)
  have hq (x y : α) : c.SameCycle x y ↔ q x = q y := (Quotient.eq (r := SameCycle.setoid c)).symm
  rw [unionCycleType_eq_map_univ (fun z ↦ q (Sum.elim id e.symm z))
      (fun a ↦ Quotient.ind (motive := fun a ↦ ∃ z, q (Sum.elim id e.symm z) = a)
        (fun a ↦ ⟨.inl a, rfl⟩) a)
      fun _ _ ↦ unionSetoid_ofEquiv_iff.trans (hq _ _),
    fullCycleType_eq_map_degree c q Quotient.mk_surjective hq
      (fun a ↦ Nat.card {x // q x = a}) fun _ ↦ rfl]
  refine Multiset.map_congr rfl fun a _ ↦ ?_
  have h : Nat.card {b // q (e.symm b) = a} = Nat.card {x // q x = a} :=
    Nat.card_congr (e.symm.subtypeEquiv fun _ ↦ Iff.rfl)
  rw [Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, id_eq, h]
  omega

/-! ### The normal form of a pair of matchings -/

/-- **Two perfect matchings have a common transversal**: the points can be divided into two halves
such that every arc of either matching joins the two halves. -/
theorem exists_isInvolutionTransversal_pair [Fintype α] (D E : PerfectMatching α) :
    ∃ T : Finset α, IsInvolutionTransversal D.val univ T ∧
      IsInvolutionTransversal E.val univ T := by
  classical
  let S := unionSetoid D E
  let c := D.val * E.val
  -- On each alternating cycle, choose the cycle of `D * E` through a representative `r x`.
  let r (x : α) : α := (Quotient.mk S x).out
  have hr {x y : α} (h : S x y) : r y = r x := congrArg Quotient.out (Quotient.sound h).symm
  have hE (x : α) : c.SameCycle (r x) (E.val x) ↔ ¬ c.SameCycle (r x) x := by
    have hswap : c.SameCycle (r x) (E.val x) ↔ c.SameCycle (E.val (r x)) x := by
      simpa using D.prop.involutive.sameCycle_apply_apply_iff E.prop.involutive
        (x := E.val (r x)) (y := x)
    rw [hswap]
    refine ⟨fun h h' ↦ D.prop.not_sameCycle_self_apply E.prop (r x) (h'.trans h.symm), fun h ↦ ?_⟩
    exact (unionSetoid_iff_sameCycle.1 (Quotient.exact (Quotient.out_eq _))).resolve_left h
  refine ⟨univ.filter fun x ↦ c.SameCycle (r x) x, ⟨subset_univ _, fun x _ ↦ ?_⟩,
    ⟨subset_univ _, fun x _ ↦ ?_⟩⟩
  · have hc : D.val x = c (E.val x) := by simp [c]
    simp only [mem_filter, mem_univ, true_and, hr (unionSetoid_apply_left D E x)]
    rw [hc, sameCycle_apply_right, hE, not_not]
  · simp only [mem_filter, mem_univ, true_and, hr (unionSetoid_apply_right D E x)]
    rw [hE, not_not]

/-- **The normal form of a pair of perfect matchings.** The points can be identified with two copies
of a finite set `T` such that the first matching joins the two copies of each `x : T` and the second
one joins the first copy of `x` to the second copy of `c x`, for a permutation `c` of `T`. -/
theorem exists_congr_ofEquiv_eq [Finite α] (D E : PerfectMatching α) :
    ∃ (T : Finset α) (e : {x // x ∈ T} ⊕ {x // x ∈ T} ≃ α) (c : Perm {x // x ∈ T}),
      congr e (ofEquiv (Equiv.refl _)) = D ∧ congr e (ofEquiv c) = E := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨T, hD, hE⟩ := exists_isInvolutionTransversal_pair D E
  obtain ⟨c, hc⟩ := hD.isInvolutionTransversal_iff_exists_congr_sumEquiv_eq.1 hE
  exact ⟨T, hD.sumEquiv, c, hD.congr_sumEquiv_ofEquiv_refl, hc⟩

/-- The half-lengths of the alternating cycles of two matchings add up to half the number of
points. -/
theorem two_mul_sum_unionCycleType [Fintype α] (D E : PerfectMatching α) :
    2 * (unionCycleType D E).sum = Fintype.card α := by
  classical
  obtain ⟨T, e, c, rfl, rfl⟩ := exists_congr_ofEquiv_eq D E
  simp [← Fintype.card_congr e, two_mul]

/-- The half-length of an alternating cycle is positive. -/
theorem pos_of_mem_unionCycleType [Finite α] {D E : PerfectMatching α} {r : ℕ}
    (hr : r ∈ unionCycleType D E) : 0 < r := by
  classical
  obtain ⟨T, e, c, rfl, rfl⟩ := exists_congr_ofEquiv_eq D E
  rw [unionCycleType_congr, unionCycleType_ofEquiv] at hr
  exact pos_of_mem_fullCycleType hr

/-- The union of a perfect matching with itself consists of two-point cycles. -/
@[simp]
theorem unionCycleType_self [Fintype α] (D : PerfectMatching α) :
    unionCycleType D D = Multiset.replicate (Fintype.card α / 2) 1 := by
  classical
  obtain ⟨T, e, c, hD, -⟩ := exists_congr_ofEquiv_eq D D
  rw [← hD, unionCycleType_congr, unionCycleType_ofEquiv, Equiv.self_trans_symm,
    ← Equiv.Perm.one_def, fullCycleType_one, ← Fintype.card_congr e, Fintype.card_sum]
  congr 1
  omega

/-- The permutation `D * E` runs along each alternating cycle of `D` and `E` two steps at a time,
once in each direction, so its cycle type is that of the union with every part repeated. -/
theorem two_nsmul_unionCycleType [Fintype α] [DecidableEq α] (D E : PerfectMatching α) :
    2 • unionCycleType D E = fullCycleType (D.val * E.val) := by
  obtain ⟨T, e, c, rfl, rfl⟩ := exists_congr_ofEquiv_eq D E
  have h : (ofEquiv (Equiv.refl _)).val * (ofEquiv c).val = Perm.sumCongr c c⁻¹ := by
    ext (x | x) <;> simp [Perm.inv_def]
  rw [congr_val, congr_val, ← permCongr_mul, h, fullCycleType_permCongr, unionCycleType_congr,
    unionCycleType_ofEquiv, fullCycleType_def, fullCycleType_def, parts_partition_sumCongr,
    parts_partition_inv, two_nsmul, Equiv.refl_symm, Equiv.trans_refl]

/-- **Classification of pairs of perfect matchings.** Two pairs of perfect matchings differ by a
relabelling of the points exactly when their unions have the same cycle type. -/
theorem exists_congr_eq_and_congr_eq_iff [Finite α] [Finite β] {D E : PerfectMatching α}
    {D' E' : PerfectMatching β} :
    (∃ e : α ≃ β, congr e D = D' ∧ congr e E = E') ↔
      unionCycleType D E = unionCycleType D' E' := by
  classical
  refine ⟨fun ⟨e, hD, hE⟩ ↦ by rw [← hD, ← hE, unionCycleType_congr], fun h ↦ ?_⟩
  obtain ⟨T, e, c, rfl, rfl⟩ := exists_congr_ofEquiv_eq D E
  obtain ⟨T', e', c', rfl, rfl⟩ := exists_congr_ofEquiv_eq D' E'
  simp only [unionCycleType_congr, unionCycleType_ofEquiv, Equiv.refl_symm, Equiv.trans_refl] at h
  -- Identify `T` with `T'`; then `c` and `c'` have the same cycle type, so they are conjugate.
  have hcard : Fintype.card {x // x ∈ T} = Fintype.card {x // x ∈ T'} := by
    rw [← sum_fullCycleType c, h, sum_fullCycleType]
  let ε := Fintype.equivOfCardEq hcard
  obtain ⟨g, hg⟩ : IsConj (ε.permCongr c) c' := partition_eq_of_isConj.2 <| Nat.Partition.ext <| by
    rw [← fullCycleType_def, fullCycleType_permCongr, h, fullCycleType_def]
  let f : {x // x ∈ T} ≃ {x // x ∈ T'} := ε.trans (g : Perm _)
  have hf (x) : f (c x) = c' (f x) := by
    simpa [f] using DFunLike.congr_fun hg.eq (ε x)
  refine ⟨e.symm.trans ((f.sumCongr f).trans e'), ?_, ?_⟩ <;>
  · rw [congr_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans, ← congr_trans]
    congr 1
    ext z
    obtain ⟨x | x, rfl⟩ := (f.sumCongr f).surjective z
    · simp [hf]
    · rw [congr_val_apply_apply]
      simp [Equiv.eq_symm_apply, ← hf]

/-- Any two perfect matchings of a finite type differ by a relabelling of the points. -/
theorem exists_congr_eq [Finite α] (D E : PerfectMatching α) : ∃ g : Perm α, congr g D = E := by
  have := Fintype.ofFinite α
  obtain ⟨g, hg, -⟩ := exists_congr_eq_and_congr_eq_iff.2
    ((unionCycleType_self D).trans (unionCycleType_self E).symm)
  exact ⟨g, hg⟩

/-! ### Counting -/

/-- The common transversals of the matchings of `β ⊕ β` given by the identity and by a permutation
`c` are the two-colourings of `β` that are invariant under `c`. -/
private noncomputable def transversalPairEquiv [Fintype β] (c : Perm β) :
    {T : Finset (β ⊕ β) // IsInvolutionTransversal (ofEquiv (Equiv.refl β)).val univ T ∧
      IsInvolutionTransversal (ofEquiv c).val univ T} ≃ {f : β → Prop // f ∘ c = f} where
  toFun T := ⟨fun x ↦ .inl x ∈ T.val, funext fun x ↦ propext <| by
    have h₁ := T.property.1.mem_iff_notMem (.inl (c x)) (mem_univ _)
    have h₂ := T.property.2.mem_iff_notMem (.inl x) (mem_univ _)
    simp only [ofEquiv_apply_inl, Equiv.refl_apply] at h₁ h₂
    exact h₁.trans h₂.symm⟩
  invFun f := by
    classical
    refine ⟨univ.filter (Sum.elim f.val fun x ↦ ¬ f.val x), ⟨subset_univ _, ?_⟩,
      ⟨subset_univ _, ?_⟩⟩
    · rintro (x | x) - <;> simp
    · have hf (x : β) : f.val (c x) ↔ f.val x := iff_of_eq (congrFun f.property x)
      rintro (x | x) -
      · simp [hf]
      · obtain ⟨x, rfl⟩ := c.surjective x
        simp [hf]
  left_inv T := by
    ext (x | x)
    · simp
    · have := T.property.1.mem_iff_notMem (.inl x) (mem_univ _)
      simp only [ofEquiv_apply_inl, Equiv.refl_apply] at this
      simp [this]
  right_inv f := by
    ext x
    simp

/-- Two perfect matchings have `2 ^ ℓ` common transversals, where `ℓ` is the number of alternating
cycles of their union: one binary choice for each cycle. -/
theorem card_isInvolutionTransversal_pair [Fintype α] (D E : PerfectMatching α) :
    Nat.card {T : Finset α // IsInvolutionTransversal D.val univ T ∧
      IsInvolutionTransversal E.val univ T} = 2 ^ Multiset.card (unionCycleType D E) := by
  classical
  obtain ⟨T, e, c, rfl, rfl⟩ := exists_congr_ofEquiv_eq D E
  rw [← Nat.card_congr (e.finsetCongr.subtypeEquiv fun S ↦ by
      rw [Equiv.finsetCongr_apply, isInvolutionTransversal_congr_map_iff,
        isInvolutionTransversal_congr_map_iff]),
    Nat.card_congr (transversalPairEquiv c), card_invariantColouring]
  simp

/-- The perfect matchings `E` that have a given transversal `T` of `D` as a common transversal with
`D`, and whose union with `D` has cycle type `m`, correspond to the permutations of `T` with
cycle type `m`. -/
private theorem card_isInvolutionTransversal_and_unionCycleType_eq [Fintype α] [DecidableEq α]
    {D : PerfectMatching α} {T : Finset α} (hT : IsInvolutionTransversal D.val univ T)
    (m : Multiset ℕ) :
    Nat.card {E : PerfectMatching α // unionCycleType D E = m ∧
      IsInvolutionTransversal E.val univ T} =
      Nat.card {c : Perm {x // x ∈ T} // c.partition.parts = m} := by
  have htype (c : Perm {x // x ∈ T}) :
      unionCycleType D (congr hT.sumEquiv (ofEquiv c)) = c.partition.parts := by
    have h := unionCycleType_congr hT.sumEquiv (ofEquiv (Equiv.refl _)) (ofEquiv c)
    rw [hT.congr_sumEquiv_ofEquiv_refl] at h
    simpa [fullCycleType_def] using h
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun c ↦ ⟨congr hT.sumEquiv (ofEquiv c.val), (htype c).trans c.property,
      hT.isInvolutionTransversal_iff_exists_congr_sumEquiv_eq.2 ⟨c, rfl⟩⟩) ⟨fun c c' h ↦ ?_, ?_⟩)
  · simpa [Subtype.ext_iff] using h
  · rintro ⟨E, hE, hET⟩
    obtain ⟨c, rfl⟩ := hT.isInvolutionTransversal_iff_exists_congr_sumEquiv_eq.1 hET
    exact ⟨⟨c, (htype c).symm.trans hE⟩, rfl⟩

/-- **The number of perfect matchings with a given position relative to `D`.** On `2 n` points, the
number of perfect matchings `E` whose union with `D` has the cycle type `μ`, a partition of `n`
with `ℓ` parts, is `2 ^ n * n ! / (2 ^ ℓ * z_μ)`.

Both sides, divided by `z_μ`, count the pairs of such a matching `E` and a common transversal of `D`
and `E`. -/
theorem card_unionCycleType_eq_mul [Fintype α] {n : ℕ} (hα : Fintype.card α = 2 * n)
    (D : PerfectMatching α) (μ : n.Partition) :
    Nat.card {E : PerfectMatching α // unionCycleType D E = μ.parts} *
      (2 ^ Multiset.card μ.parts * zPart μ) = 2 ^ n * n ! := by
  classical
  -- Every matching `E` of the given type has `2 ^ ℓ` common transversals with `D`, and every
  -- transversal `T` of `D` is shared with one matching `E` for each permutation of `T` of type `μ`.
  have hT {T : Finset α} (hT : IsInvolutionTransversal D.val univ T) :
      Nat.card {E : PerfectMatching α // unionCycleType D E = μ.parts ∧
        IsInvolutionTransversal E.val univ T} * zPart μ = n ! := by
    rw [card_isInvolutionTransversal_and_unionCycleType_eq hT]
    refine card_partition_parts_mul_zPart ?_ μ
    rw [Fintype.card_coe]
    have := hT.two_mul_card (by simp) (by simp)
    rw [Finset.card_univ] at this
    omega
  have hD : #{T : Finset α | IsInvolutionTransversal D.val univ T} = 2 ^ n := by
    have h := ncard_setOf_isInvolutionTransversal (f := D.val) (S := univ) (by simp) (by simp)
      (by simp)
    rwa [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_univ, hα,
      Nat.mul_div_cancel_left n two_pos] at h
  let r (E : PerfectMatching α) (T : Finset α) : Prop := IsInvolutionTransversal E.val univ T
  let s : Finset (PerfectMatching α) := {E | unionCycleType D E = μ.parts}
  let t : Finset (Finset α) := {T | IsInvolutionTransversal D.val univ T}
  have hs : ∀ E ∈ s, #(t.bipartiteAbove r E) = 2 ^ Multiset.card μ.parts := fun E hE ↦ by
    rw [← (mem_filter.1 hE).2, ← card_isInvolutionTransversal_pair, Nat.card_eq_fintype_card,
      Fintype.card_subtype, bipartiteAbove, filter_filter]
  have ht : ∀ T ∈ t, #(s.bipartiteBelow r T) * zPart μ = n ! := fun T hT' ↦ by
    rw [← hT (mem_filter.1 hT').2, Nat.card_eq_fintype_card, Fintype.card_subtype, bipartiteBelow,
      filter_filter]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← mul_assoc, ← hD]
  calc #s * 2 ^ Multiset.card μ.parts * zPart μ
      = (∑ E ∈ s, #(t.bipartiteAbove r E)) * zPart μ := by rw [sum_const_nat hs]
    _ = ∑ T ∈ t, #(s.bipartiteBelow r T) * zPart μ := by
      rw [sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow, sum_mul]
    _ = #t * n ! := sum_const_nat ht

/-- Relative to a fixed perfect matching `D` of `2 n` points, every partition of `n` is the cycle
type of the union of `D` with some perfect matching. -/
theorem exists_unionCycleType_eq [Fintype α] {n : ℕ} (hα : Fintype.card α = 2 * n)
    (D : PerfectMatching α) (μ : n.Partition) :
    ∃ E : PerfectMatching α, unionCycleType D E = μ.parts := by
  have h : Nat.card {E : PerfectMatching α // unionCycleType D E = μ.parts} ≠ 0 := fun h ↦ by
    have := card_unionCycleType_eq_mul hα D μ
    rw [h, zero_mul] at this
    exact (by positivity : 2 ^ n * n ! ≠ 0) this.symm
  obtain ⟨E, hE⟩ := (Nat.card_ne_zero.1 h).1
  exact ⟨E, hE⟩

/-- The cycle type of the union of two perfect matchings of `2 n` points, as a partition of `n`. -/
noncomputable def unionPartition [Fintype α] {n : ℕ} (D E : PerfectMatching α)
    (hα : Fintype.card α = 2 * n) : n.Partition where
  parts := unionCycleType D E
  parts_pos := pos_of_mem_unionCycleType
  parts_sum := by
    have := two_mul_sum_unionCycleType D E
    omega

@[simp]
theorem parts_unionPartition [Fintype α] {n : ℕ} (D E : PerfectMatching α)
    (hα : Fintype.card α = 2 * n) : (unionPartition D E hα).parts = unionCycleType D E := (rfl)

end PerfectMatching

end TauCeti
