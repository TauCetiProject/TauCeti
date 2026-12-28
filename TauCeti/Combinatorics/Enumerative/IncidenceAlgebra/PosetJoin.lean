/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.EulerianPoset
public import TauCeti.Order.PosetJoin.Basic
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.SignTwist

/-!
# The join of two Eulerian posets is Eulerian

A graded poset with grade `ρ` is *Eulerian* when its Möbius function is
`μ(s, t) = (-1)^(ρ t - ρ s)` for all `s ≤ t`. We prove that the join `P * Q` of two Eulerian posets
is Eulerian. Joins are used to build Eulerian posets with prescribed flag vectors out of small
ones, such as the boolean algebra of rank `2` and the face lattices of polygons.

## Main results

* `TauCeti.PosetJoin.mu_eq_neg_one_pow`: the Möbius function of the join of two Eulerian posets,
  with coefficients in any ring.
* `TauCeti.PosetJoin.isEulerian`: the join of two Eulerian posets is Eulerian.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.17, (3.86), and
  Exercise 3.191.
* Ported from the formalization `AxiomMath/EnumerativeCombinatorics` (Apache-2.0, author Colin
  Defant), file `EnumerativeCombinatorics/Poset/Eulerian/FlagHSpan.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

namespace TauCeti

namespace PosetJoin

open Finset IncidenceAlgebra

variable {R P Q : Type*} [Ring R] [PartialOrder P] [PartialOrder Q] [LocallyFiniteOrder P]
  [LocallyFiniteOrder Q] [DecidableEq P] [DecidableEq Q]
  [OrderTop P] [OrderBot Q] [GradeOrder ℕ P] [GradeMinOrder ℕ Q]

/-- **The join of two Eulerian posets is Eulerian.** If the Möbius functions of `P` and `Q` are
`μ(s, t) = (-1)^(ρ t - ρ s)` for all `s ≤ t`, where `ρ` is the grade, then so is the Möbius
function of the join `P * Q`. -/
theorem mu_eq_neg_one_pow
    (hP : ∀ s t : P, s ≤ t → mu R s t = (-1) ^ (grade ℕ t - grade ℕ s))
    (hQ : ∀ s t : Q, s ≤ t → mu R s t = (-1) ^ (grade ℕ t - grade ℕ s))
    {s t : PosetJoin P Q} (hst : s ≤ t) :
    mu R s t = (-1) ^ (grade ℕ t - grade ℕ s) := by
  rw [forall_mu_eq_neg_one_pow_iff grade_mono] at hP hQ
  refine (forall_mu_eq_neg_one_pow_iff grade_mono).2 (fun s t hst => ?_) s t hst
  cases s with
  | inl a =>
    cases t with
    | inl a' =>
      rw [Icc_inl_inl, sum_image inl_injective.injOn, ← hP a a' (inl_lt_inl.1 hst),
        ← map_subtype_embedding_Icc _ a a' fun _ _ _ _ hxb _ hb => ne_top_of_le_ne_top hb hxb,
        sum_map]
      simp
    | inr b =>
      have h0 : grade ℕ (⊥ : Q) = 0 := grade_bot
      have hp := grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.2 a.property)
      rw [Icc_inl_inr, sum_union, sum_image inl_injective.injOn, sum_image inr_injective.injOn]
      · simp only [grade_inl, grade_inr, pow_add, ← mul_sum]
        rw [eq_neg_of_add_eq_zero_left ((sum_Ici_ne_top_add (fun x => (-1 : R) ^ grade ℕ x) a).trans
            (Icc_top (a := (a : P)) ▸ hP a ⊤ a.property.lt_top)),
          eq_neg_of_add_eq_zero_left ((sum_Iic_ne_bot_add (fun y => (-1 : R) ^ grade ℕ y) b).trans
            (Icc_bot (a := (b : Q)) ▸ hQ ⊥ b b.property.bot_lt)), h0,
          ← Nat.sub_add_cancel (Nat.one_le_of_lt hp)]
        simp [pow_succ]
      · simp [disjoint_left]
  | inr b =>
    cases t with
    | inl a => exact absurd hst (not_inr_lt_inl _ _)
    | inr b' =>
      rw [Icc_inr_inr, sum_image inr_injective.injOn]
      simp only [grade_inr, pow_add, ← mul_sum]
      rw [← mul_zero ((-1 : R) ^ (grade ℕ (⊤ : P) - 1)), ← hQ b b' (inr_lt_inr.1 hst),
        ← map_subtype_embedding_Icc _ b b' fun _ _ _ hax _ ha _ => ne_bot_of_le_ne_bot ha hax,
        sum_map]
      simp

/-- The join of two Eulerian posets is Eulerian. This is `TauCeti.PosetJoin.mu_eq_neg_one_pow` in
terms of `TauCeti.IsEulerian`. -/
theorem isEulerian (hP : IsEulerian P) (hQ : IsEulerian Q) : IsEulerian (PosetJoin P Q) :=
  isEulerian_def.2 fun _ _ hst =>
    mu_eq_neg_one_pow (fun _ _ h => hP.mu_eq ℤ h) (fun _ _ h => hQ.mu_eq ℤ h) hst

end PosetJoin

end TauCeti
