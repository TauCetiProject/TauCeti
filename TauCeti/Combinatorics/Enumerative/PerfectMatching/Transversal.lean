/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.InvolutionTransversal
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Bipartite

/-!
# Transversals of perfect matchings

A transversal of a perfect matching `D` of a finite type `α`, in the sense of
`TauCeti.IsInvolutionTransversal`, is a set `T` containing exactly one end of every arc of `D`. The
arcs of `D` then identify `T` with its complement, so `α` is identified with two copies of `T`, and
`D` becomes the matching that joins the two copies of each point. The other matchings with the
transversal `T` are those given in the same way by the permutations of `T`.

Any two perfect matchings `D` and `E` of `α` have a common transversal. The arcs of `D` and of `E`
together form cycles along which the two matchings alternate. Such a cycle has even length, so its
points can be coloured alternately with two colours. Hence the points of `α` can be divided into two
halves such that every arc of either matching joins the two halves.

The proof uses the permutation `D * E`. It splits each alternating cycle into two cycles, exchanged
by `D` and by `E`, and a common transversal chooses one of the two.

## Main definitions

* `TauCeti.IsInvolutionTransversal.sumEquiv`: a transversal `T` of a perfect matching of `α`
  identifies `α` with `T ⊕ T`.

## Main results

* `TauCeti.IsInvolutionTransversal.isInvolutionTransversal_iff_exists_congr_sumEquiv_eq`: a
  transversal `T` of `D` is a transversal of `E` exactly when `E` is given by a permutation of `T`.
* `TauCeti.IsInvolutionTransversal.sign_eq_one_of_commute`: a permutation commuting with `D` and
  preserving a transversal of `D` is even.
* `TauCeti.PerfectMatching.isInvolutionTransversal_congr_map_iff`: transport of transversals along
  an equivalence.
* `TauCeti.PerfectMatching.exists_isInvolutionTransversal_pair`: two perfect matchings have a common
  transversal.
-/

public section

open Equiv Equiv.Perm Finset

namespace TauCeti

variable {α β : Type*}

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
theorem sumEquiv_symm_apply_coe (hT : IsInvolutionTransversal D.val univ T) (x : {x // x ∈ T}) :
    hT.sumEquiv.symm x = .inl x := by
  rw [Equiv.symm_apply_eq, sumEquiv_inl]

@[simp]
theorem sumEquiv_symm_apply_val_coe (hT : IsInvolutionTransversal D.val univ T) (x : {x // x ∈ T}) :
    hT.sumEquiv.symm (D.val x) = .inr x := by
  rw [Equiv.symm_apply_eq, sumEquiv_inr]

/-- Under the identification of `α` with two copies of a transversal of `D`, the matching `D`
joins the two copies of each point. -/
@[simp]
theorem congr_sumEquiv_ofEquiv_refl (hT : IsInvolutionTransversal D.val univ T) :
    PerfectMatching.congr hT.sumEquiv (.ofEquiv (Equiv.refl _)) = D := by
  ext a
  obtain ⟨x | x, rfl⟩ := hT.sumEquiv.surjective a <;> simp

/-- A permutation that commutes with a perfect matching and preserves a transversal of it is even:
it permutes the two halves cut out by the transversal in the same way. -/
theorem sign_eq_one_of_commute (hT : IsInvolutionTransversal D.val univ T) {q : Perm α}
    (hq : Commute q D.val) (hqT : ∀ x, q x ∈ T ↔ x ∈ T) : sign q = 1 := by
  have h : q = hT.sumEquiv.permCongr
      (Perm.sumCongr (q.subtypePerm hqT) (q.subtypePerm hqT)) := by
    ext a
    obtain ⟨x | x, rfl⟩ := hT.sumEquiv.surjective a
    · simp
    · simpa using congrArg (· x.val) hq.eq
  rw [h, sign_permCongr, sign_sumCongr, Int.units_mul_self]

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
  rw [← Finset.map_univ_equiv e]
  exact isInvolutionTransversal_map_iff e.toEmbedding fun a _ ↦ congr_val_apply_apply e D a

/-- **Two perfect matchings have a common transversal**: the points can be divided into two halves
such that every arc of either matching joins the two halves. -/
theorem exists_isInvolutionTransversal_pair [Fintype α] (D E : PerfectMatching α) :
    ∃ T : Finset α, IsInvolutionTransversal D.val univ T ∧
      IsInvolutionTransversal E.val univ T := by
  classical
  let S : Setoid α := Relation.EqvGen.setoid fun a b ↦ b = E.val a ∨ b = D.val a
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
    exact ((D.prop.involutive.eqvGen_iff_sameCycle E.prop.involutive).1
      (Quotient.exact (Quotient.out_eq (Quotient.mk S x)))).resolve_left h
  refine ⟨univ.filter fun x ↦ c.SameCycle (r x) x, ⟨subset_univ _, fun x _ ↦ ?_⟩,
    ⟨subset_univ _, fun x _ ↦ ?_⟩⟩
  · have hc : D.val x = c (E.val x) := by simp [c]
    simp only [mem_filter, mem_univ, true_and, hr (.rel x (D.val x) (.inr rfl))]
    rw [hc, sameCycle_apply_right, hE, not_not]
  · simp only [mem_filter, mem_univ, true_and, hr (.rel x (E.val x) (.inl rfl))]
    rw [hE, not_not]

end PerfectMatching

end TauCeti
