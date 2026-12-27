/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Path
public import TauCeti.GroupTheory.Coxeter.KazhdanLusztig.RtPolynomial

/-!
# Increasing Bruhat paths in inversion order

Fix a reduced expression for `v`. Read its right inversion sequence backwards, starting
with the last simple reflection of the expression. The directed paths from `u` to `v`
whose labels form a sublist of this sequence enumerate the tilde-R polynomial. Thus the
enumerator is independent of the chosen reduced expression.

This gives the increasing-path formula for orders beginning with that sequence. Only the
initial segment matters because the final edge into `v` is labelled by a right inversion
of `v`. No order on the remaining reflections is needed.

The path interpretation is that of A. Björner and F. Brenti, *Combinatorics of Coxeter
Groups* (2005), Theorem 5.3.4, and M. J. Dyer, *Hecke algebras and shellings of Bruhat
intervals* (1993), Corollary 3.4, here for the indicated choice of initial segment.
-/

public section

open Polynomial

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  {t : W} {l : List W}

private theorem finsum_sublistBruhatPaths_cons (u v : W) (ht : t ∉ l)
    [Decidable (cs.BruhatStep u (u * t))] :
    (∑ᶠ p ∈ cs.sublistBruhatPaths u v (t :: l), (X : ℕ[X]) ^ p.length) =
      (∑ᶠ p ∈ cs.sublistBruhatPaths u v l, X ^ p.length) +
        if cs.BruhatStep u (u * t) then
          X * ∑ᶠ p ∈ cs.sublistBruhatPaths (u * t) v l, X ^ p.length else 0 := by
  rw [sublistBruhatPaths_cons]
  split
  · have hd : Disjoint (cs.sublistBruhatPaths u v l)
        (List.cons t '' cs.sublistBruhatPaths (u * t) v l) := by
      rw [Set.disjoint_left]
      rintro _ hp ⟨p, _, rfl⟩
      exact ht ((cs.mem_sublistBruhatPaths.mp hp).2.subset List.mem_cons_self)
    rw [finsum_mem_union hd (cs.finite_sublistBruhatPaths ..)
      ((cs.finite_sublistBruhatPaths ..).image _), finsum_mem_image List.cons_injective.injOn,
      mul_finsum_mem]
    simp [pow_succ']
  · simp

private theorem finsum_sublistBruhatPaths_map_conj (u v : W) {i : B} (hi : cs.simple i ∉ l) :
    (∑ᶠ p ∈ cs.sublistBruhatPaths u (v * cs.simple i) (l.map (MulAut.conj (cs.simple i))),
      (X : ℕ[X]) ^ p.length) =
      ∑ᶠ p ∈ cs.sublistBruhatPaths (u * cs.simple i) v l, X ^ p.length := by
  have hb := cs.bijOn_map_conj_sublistBruhatPaths (u * cs.simple i) v hi
  rw [cs.simple_mul_simple_cancel_right] at hb
  exact (finsum_mem_eq_of_bijOn _ hb (fun _ _ ↦ by rw [List.length_map])).symm

/-- For any reduced expression, the paths whose labels occur in reverse right inversion
order enumerate the tilde-R polynomial, with one factor of `X` per edge. -/
theorem rtPolynomial_eq_finsum_sublistBruhatPaths (u : W) {ω : List B} (hω : cs.IsReduced ω) :
    cs.rtPolynomial u (cs.wordProd ω) =
      ∑ᶠ p ∈ cs.sublistBruhatPaths u (cs.wordProd ω) (cs.rightInvSeq ω).reverse, X ^ p.length := by
  classical
  induction ω using List.reverseRecOn generalizing u with
  | nil => by_cases hu : u = 1 <;> simp [hu]
  | append_singleton ω i ih =>
    have hd := hω.isRightDescent_wordProd_concat
    have hω' : cs.IsReduced ω := by simpa using hω.take ω.length
    have hi : cs.simple i ∉ (cs.rightInvSeq ω).reverse := by
      rw [List.mem_reverse, mem_rightInvSeq_iff_isRightInversion _ hω',
        isRightInversion_simple_iff_isRightDescent]
      simpa [wordProd_append] using cs.isRightDescent_iff_not_isRightDescent_mul.mp hd
    have hr : (cs.rightInvSeq (ω ++ [i])).reverse =
        cs.simple i :: (cs.rightInvSeq ω).reverse.map (MulAut.conj (cs.simple i)) := by
      rw [← List.concat_eq_append, cs.rightInvSeq_concat]
      simp [List.concat_eq_append]
    have hn := List.nodup_reverse.mpr (IsReduced.nodup_rightInvSeq cs hω)
    rw [hr, List.nodup_cons] at hn
    -- After removing the first label, both branches use the same conjugation bijection.
    rw [hr, cs.finsum_sublistBruhatPaths_cons _ _ hn.1]
    rw [wordProd_append, wordProd_singleton] at hd ⊢
    simp only [cs.finsum_sublistBruhatPaths_map_conj _ _ hi, bruhatStep_mul_simple_iff,
      cs.simple_mul_simple_cancel_right, ← ih _ hω']
    by_cases hu : cs.IsRightDescent u i
    · simpa [hu] using cs.rtPolynomial_eq_of_isRightDescent hd hu
    · simpa [hu] using cs.rtPolynomial_eq_of_not_isRightDescent hd hu

variable {r : W → W → Prop}

/-- Increasing-path formula for any order with an initial segment given by a reversed
right inversion sequence of the upper endpoint. The sum is independent of the choice
of order and reduced word subject to this condition. -/
theorem rtPolynomial_eq_finsum_of_pairwise_reverse_rightInvSeq [Std.Asymm r] (u : W) {ω : List B}
    (hω : cs.IsReduced ω) (hr : (cs.rightInvSeq ω).reverse.Pairwise r)
    (hl : ∀ {a b}, cs.IsReflection a → cs.IsRightInversion (cs.wordProd ω) b → r a b →
      cs.IsRightInversion (cs.wordProd ω) a) :
    cs.rtPolynomial u (cs.wordProd ω) =
      ∑ᶠ p ∈ {p | cs.IsBruhatPath u (cs.wordProd ω) p ∧ p.Pairwise r}, X ^ p.length := by
  rw [cs.rtPolynomial_eq_finsum_sublistBruhatPaths u hω,
    cs.sublistBruhatPaths_eq_setOf_pairwise u hω hr hl]

end CoxeterSystem
