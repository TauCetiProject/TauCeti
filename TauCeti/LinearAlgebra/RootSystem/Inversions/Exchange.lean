/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Inversions.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Orthogonal

/-!
# The root-level exchange step

Right multiplication by a simple reflection changes the number of positive roots sent to
negative roots by exactly one. By `TauCeti.ncard_inversions_mul_inv` the inversions of `w s` are as
many as the elements of the symmetric difference of the inversions of `w` and those of `s`, and the
defining simple root is the only inversion of `s`.

This is the exchange step that underlies the Coxeter presentation of a Weyl group and the later
identification of Coxeter length with the number of inversions.

## Main results

* `TauCeti.mem_inversions_mul_ofIdx_iff_not_mem` shows that the reflecting root toggles
  membership in the inversion set. It needs only that the root is positive, so it covers the
  reflection in an arbitrary positive root and not just a simple one.
* `TauCeti.ncard_inversions_mul_ofIdx_of_notMem` and `TauCeti.ncard_inversions_mul_ofIdx_of_mem`
  say in which direction the count moves: it goes up exactly when the defining simple root is not
  already an inversion.
* `TauCeti.ncard_inversions_mul_ofIdx` proves that the inversion count changes by one.
* `TauCeti.ncard_inversions_mul_orthogonalProd`: right multiplication by the product of pairwise
  orthogonal simple reflections, all of whose simple roots are inversions, lowers the count by the
  number of factors.

## References

The mathematical convention follows Bourbaki, *Lie Groups and Lie Algebras*, Chapters 4--6.
-/

public section

namespace TauCeti

open Set

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) (w : P.weylGroup)

variable [CharZero R] (b : P.Base)

variable [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced]

omit [Finite ι] [IsDomain R] [P.IsCrystallographic] [P.IsReduced] in
/-- Right multiplication by the reflection in a positive root toggles whether that root is an
inversion. -/
lemma mem_inversions_mul_ofIdx_iff_not_mem {i : ι} (hi : b.IsPos i) :
    i ∈ inversions P b (w * RootPairing.weylGroup.ofIdx P i) ↔
      i ∉ inversions P b w := by
  classical
  let := P.indexNeg
  simp only [mem_inversions, hi, true_and,
    RootPairing.weylGroupToPerm_mul_ofIdx_apply, ← RootPairing.indexNeg_neg,
    RootPairing.weylGroupToPerm_neg, RootPairing.Base.IsPos.neg_iff_not]

/-- Right multiplication by a simple reflection whose simple root is **not** yet an inversion
raises the number of inversions by one. -/
theorem ncard_inversions_mul_ofIdx_of_notMem {i : ι} (hi : i ∈ b.support)
    (hiw : i ∉ inversions P b w) :
    (inversions P b (w * RootPairing.weylGroup.ofIdx P i)).ncard =
      (inversions P b w).ncard + 1 := by
  rw [← RootPairing.weylGroup.ofIdx_inv_eq P i, ncard_inversions_mul_inv, inversions_ofIdx P b hi,
    (disjoint_singleton_right.mpr hiw).symmDiff_eq_sup, union_singleton,
    ncard_insert_of_notMem hiw]

/-- Right multiplication by a simple reflection whose simple root is already an inversion lowers
the number of inversions by one. -/
theorem ncard_inversions_mul_ofIdx_of_mem {i : ι} (hi : i ∈ b.support)
    (hiw : i ∈ inversions P b w) :
    (inversions P b (w * RootPairing.weylGroup.ofIdx P i)).ncard + 1 =
      (inversions P b w).ncard := by
  rw [← RootPairing.weylGroup.ofIdx_inv_eq P i, ncard_inversions_mul_inv, inversions_ofIdx P b hi,
    symmDiff_of_ge (singleton_subset_iff.mpr hiw), ncard_sdiff_singleton_add_one hiw]

/-- Right multiplication by a simple reflection changes the number of inversions by exactly
one. -/
theorem ncard_inversions_mul_ofIdx {i : ι} (hi : i ∈ b.support) :
    (inversions P b (w * RootPairing.weylGroup.ofIdx P i)).ncard =
        (inversions P b w).ncard + 1 ∨
      (inversions P b (w * RootPairing.weylGroup.ofIdx P i)).ncard + 1 =
        (inversions P b w).ncard := by
  classical
  by_cases hiw : i ∈ inversions P b w
  · exact Or.inr (ncard_inversions_mul_ofIdx_of_mem P w b hi hiw)
  · exact Or.inl (ncard_inversions_mul_ofIdx_of_notMem P w b hi hiw)

/-- Right multiplication by the product of the reflections in a set `s` of pairwise orthogonal
simple roots, each of them an inversion, lowers the number of inversions by the size of `s`. Each
factor fixes the other simple roots of `s`, so they stay inversions after each step. -/
theorem ncard_inversions_mul_orthogonalProd {s : Finset ι}
    (hs : (s : Set ι).Pairwise P.IsOrthogonal) (hsub : s ⊆ b.support)
    (hsw : ∀ j ∈ s, j ∈ inversions P b w) :
    (inversions P b (w * P.orthogonalProd s hs)).ncard + s.card = (inversions P b w).ncard := by
  induction s using Finset.cons_induction generalizing w with
  | empty => simp
  | cons a s ha ih =>
    have hs' : (s : Set ι).Pairwise P.IsOrthogonal :=
      hs.mono fun _ h ↦ Finset.mem_cons.mpr (Or.inr h)
    have hsw' (j : ι) (hj : j ∈ s) :
        j ∈ inversions P b (w * RootPairing.weylGroup.ofIdx P a) := by
      have hja : P.reflectionPerm a j = j := P.reflectionPerm_eq_of_pairing_eq_zero
        (hs (Finset.mem_cons_of_mem hj) (Finset.mem_cons_self a s) fun h ↦ ha (h ▸ hj)).1
      have hj' := hsw j (Finset.mem_cons_of_mem hj)
      rw [mem_inversions] at hj' ⊢
      rwa [RootPairing.weylGroupToPerm_mul_ofIdx_apply, hja]
    have h₁ := ncard_inversions_mul_ofIdx_of_mem P w b (hsub (Finset.mem_cons_self a s))
      (hsw a (Finset.mem_cons_self a s))
    have h₂ := ih (w := w * RootPairing.weylGroup.ofIdx P a) hs'
      (fun _ h ↦ hsub (Finset.mem_cons_of_mem h)) hsw'
    rw [RootPairing.orthogonalProd_cons, ← mul_assoc, Finset.card_cons]
    omega

end TauCeti
