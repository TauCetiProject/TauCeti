/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.BigOperators.Sym
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# Sums over unordered pairs by their increasing representatives

Over a linear order, a finset `F` of unordered pairs from `s` with no diagonal pair `s(a, a)` has
one element for each increasing pair `a < b` of `s` with `s(a, b) ∈ F`. Summing a function over
`F` is therefore a double sum over `s` restricted to `a < b`
(`Finset.sum_eq_sum_sum_ite_lt_of_subset_sym2`); this is Mathlib's
`Finset.sum_sym2_filter_not_isDiag` restricted to `F`, written as a double sum so that it can be
compared term by term with other double sums over `a < b`. Over a finite type the cardinality form
is `Finset.card_eq_sum_sum_ite_lt_of_forall_mk_notMem`. For a symmetric function the sum over the
increasing pairs does not see the order, so it is invariant under permutations
(`Finset.sum_filter_lt_comp_perm`, and `Finset.prod_filter_lt_comp_perm` for products).

Without an order, every unordered pair `s(a, b)` with `a ≠ b` comes from exactly the two ordered
pairs `(a, b)` and `(b, a)`, so a double sum over ordered pairs of distinct points is twice the sum
over the non-diagonal unordered pairs (`Finset.sum_sum_ite_eq_two_nsmul_sum_sym2`, or
`Finset.sum_offDiag_eq_two_nsmul_sum_sym2` for a sum over `Finset.offDiag`). Pair interactions
written over unordered pairs, such as the Hamiltonian of a lattice spin system, are compared with
their ordered-pair form through these lemmas. In particular the square of a sum is the sum of the
squares plus twice the sum of the products over the non-diagonal unordered pairs
(`Finset.sq_sum_eq_sum_sq_add_two_mul_sum_sym2`).
-/

public section

open Finset

namespace Finset

variable {α : Type*} [LinearOrder α]

/-- A sum over a finset `F ⊆ s.sym2` of unordered pairs without diagonal pairs is a double sum over
the increasing pairs `a < b` of `s`. -/
theorem sum_eq_sum_sum_ite_lt_of_subset_sym2 {M : Type*} [AddCommMonoid M] {s : Finset α}
    {F : Finset (Sym2 α)} (hFs : F ⊆ s.sym2) (hF : ∀ a ∈ s, s(a, a) ∉ F) (f : Sym2 α → M) :
    ∑ e ∈ F, f e = ∑ a ∈ s, ∑ b ∈ s, if a < b ∧ s(a, b) ∈ F then f s(a, b) else 0 := by
  have hdiag : ∀ e ∈ F, ¬ e.IsDiag := fun e he hd => by
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      exact hF a (mem_sym2_iff.mp (hFs he) a (Sym2.mem_mk_left a a)) he
  calc ∑ e ∈ F, f e = ∑ e ∈ s.sym2 with ¬ e.IsDiag, if e ∈ F then f e else 0 := by
        rw [sum_ite_mem, inter_eq_right.mpr fun e he => mem_filter.mpr ⟨hFs he, hdiag e he⟩]
    _ = ∑ p ∈ s.offDiag with p.1 < p.2, if s(p.1, p.2) ∈ F then f s(p.1, p.2) else 0 :=
        sum_sym2_filter_not_isDiag _ _
    _ = ∑ p ∈ s ×ˢ s with p.1 < p.2, if s(p.1, p.2) ∈ F then f s(p.1, p.2) else 0 := by
        congr 1
        ext p
        simp only [mem_filter, mem_offDiag, mem_product]
        exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, fun h => ⟨⟨h.1.1, h.1.2, h.2.ne⟩, h.2⟩⟩
    _ = ∑ a ∈ s, ∑ b ∈ s, if a < b ∧ s(a, b) ∈ F then f s(a, b) else 0 := by
        rw [sum_filter, sum_product]
        simp only [ite_and]

/-- Over a finite linear order, a finset of unordered pairs without diagonal pairs is counted over
the increasing pairs `a < b`. -/
theorem card_eq_sum_sum_ite_lt_of_forall_mk_notMem [Fintype α] (F : Finset (Sym2 α))
    (hF : ∀ a, s(a, a) ∉ F) :
    #F = ∑ a : α, ∑ b : α, if a < b ∧ s(a, b) ∈ F then 1 else 0 := by
  rw [card_eq_sum_ones]
  exact sum_eq_sum_sum_ite_lt_of_subset_sym2 (fun e _ => by simp)
    (fun a _ => hF a) _

/-- A sum of a symmetric function over the increasing pairs `a < b` of a finite linear order is a
sum over unordered pairs, so it is unchanged when a permutation is applied to both entries. -/
theorem sum_filter_lt_comp_perm {ι M : Type*} [Fintype ι] [LinearOrder ι] [AddCommMonoid M]
    (F : ι → ι → M) (hF : ∀ i j, F i j = F j i) (σ : Equiv.Perm ι) :
    ∑ p : ι × ι with p.1 < p.2, F (σ p.1) (σ p.2) = ∑ p : ι × ι with p.1 < p.2, F p.1 p.2 := by
  let F' : Sym2 ι → M := Sym2.lift ⟨F, hF⟩
  have h (s : ι → ι) : ∑ p : ι × ι with p.1 < p.2, F (s p.1) (s p.2) =
      ∑ x ∈ univ.sym2 with ¬ x.IsDiag, F' (x.map s) := by
    rw [sum_sym2_filter_not_isDiag]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext p
    simpa using fun h ↦ ne_of_lt h
  refine (h σ).trans (Eq.trans ?_ (h id).symm)
  refine sum_bij (fun x _ ↦ x.map σ) (fun x hx ↦ ?_)
    (fun x _ y _ hxy ↦ Sym2.map.injective σ.injective hxy) (fun x hx ↦ ?_) fun x _ ↦ by simp
  · simpa [Sym2.isDiag_map σ.injective] using hx
  · refine ⟨x.map σ.symm, ?_, by simp [Sym2.map_map]⟩
    simpa [Sym2.isDiag_map σ.symm.injective] using hx

/-- A product of a symmetric function over the increasing pairs `a < b` of a finite linear order is
unchanged when a permutation is applied to both entries. -/
theorem prod_filter_lt_comp_perm {ι M : Type*} [Fintype ι] [LinearOrder ι] [CommMonoid M]
    (F : ι → ι → M) (hF : ∀ i j, F i j = F j i) (σ : Equiv.Perm ι) :
    ∏ p : ι × ι with p.1 < p.2, F (σ p.1) (σ p.2) = ∏ p : ι × ι with p.1 < p.2, F p.1 p.2 :=
  sum_filter_lt_comp_perm (M := Additive M) F hF σ

end Finset

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- A double sum over ordered pairs `(a, b)` of distinct points of `s` is twice the sum over the
unordered pairs of `s` that are not on the diagonal: `s(a, b)` with `a ≠ b` comes from exactly the
ordered pairs `(a, b)` and `(b, a)`. -/
theorem sum_sum_ite_eq_two_nsmul_sum_sym2 {M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : Sym2 α → M) :
    ∑ a ∈ s, ∑ b ∈ s, (if a = b then 0 else f s(a, b)) =
      2 • ∑ e ∈ s.sym2 with ¬ e.IsDiag, f e := by
  rw [sum_filter, ← sum_nsmul, ← sum_product' (f := fun a b ↦ if a = b then 0 else f s(a, b)),
    ← sum_fiberwise_of_maps_to (g := fun p : α × α ↦ s(p.1, p.2)) (t := s.sym2)
      (fun p hp ↦ mk_mem_sym2_iff.mpr (mem_product.mp hp))]
  refine sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp he
    by_cases hab : a = b
    · subst hab
      refine (sum_eq_zero fun p hp ↦ ?_).trans (by simp)
      obtain ⟨-, hp⟩ := mem_filter.mp hp
      rw [Sym2.eq_iff] at hp
      simp only [ite_eq_left_iff]
      grind
    · have hfib : {p ∈ s ×ˢ s | s(p.1, p.2) = s(a, b)} = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [mem_filter, mem_product, Sym2.eq_iff, mem_insert, mem_singleton,
          Prod.mk.injEq]
        grind
      rw [hfib, sum_pair (by simpa [eq_comm] using hab)]
      simp [hab, Ne.symm hab, Sym2.eq_swap (a := b), two_nsmul]

/-- A sum over the ordered pairs `(a, b)` of distinct points of `s` is twice the sum over the
unordered pairs of `s` that are not on the diagonal. -/
theorem sum_offDiag_eq_two_nsmul_sum_sym2 {M : Type*} [AddCommMonoid M] (s : Finset α)
    (f : Sym2 α → M) :
    ∑ p ∈ s.offDiag, f s(p.1, p.2) = 2 • ∑ e ∈ s.sym2 with ¬ e.IsDiag, f e := by
  let g : α × α → M := fun p ↦ if p.1 = p.2 then 0 else f s(p.1, p.2)
  calc ∑ p ∈ s.offDiag, f s(p.1, p.2)
      = ∑ p ∈ s.offDiag, g p :=
        sum_congr rfl fun p hp ↦ (ite_eq_right (mem_offDiag.1 hp).2.2).symm
    _ = ∑ p ∈ s ×ˢ s, g p := sum_offDiag_eq_sum_product s fun _ _ ↦ ite_eq_left rfl
    _ = ∑ a ∈ s, ∑ b ∈ s, g (a, b) := sum_product s s g
    _ = 2 • ∑ e ∈ s.sym2 with ¬ e.IsDiag, f e := sum_sum_ite_eq_two_nsmul_sum_sym2 s f

/-- **The square of a sum by unordered pairs:** the square of `∑ i ∈ s, f i` is the sum of the
squares `f i ^ 2` plus twice the sum of the products `f i * f j` over the unordered pairs `s(i, j)`
of distinct elements of `s`. -/
theorem sq_sum_eq_sum_sq_add_two_mul_sum_sym2 {R : Type*} [CommSemiring R] (s : Finset α)
    (f : α → R) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, f i ^ 2 + 2 * ∑ e ∈ s.sym2 with ¬ e.IsDiag, (e.map f).mul := by
  have h : ∑ p ∈ s.offDiag, f p.1 * f p.2 = 2 * ∑ e ∈ s.sym2 with ¬ e.IsDiag, (e.map f).mul := by
    simpa [two_nsmul, two_mul] using sum_offDiag_eq_two_nsmul_sum_sym2 s fun e ↦ (e.map f).mul
  rw [sq_sum_eq_sum_sq_add_sum_offDiag, h]

end Finset
