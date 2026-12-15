/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Parabolic.Induction

import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.Fin.PrefixCount

/-!
# The Möbius inverse of the constant function and the Steinberg alternating sum

In Green's Hall algebra `TauCeti.HallAlgebra k` over a finite field `k`, the restriction
`moebius.toClassFunction (Fin (n + 1))` of the Möbius inverse `μ = constOne⁻¹` to
`GL (Fin (n + 1)) k` equals the alternating sum
`∑ s : Finset (Fin n), (-1) ^ (s.card + 1) • P_s.indClassFunction 1`, where
`P_s := blockTriangularGroup k (fun i ↦ (s.filter (·.castSucc < i)).card)` is the standard
parabolic (block-triangular) subgroup determined by the cut set `s`. Classically, this alternating
sum of parabolic permutation characters is `(-1) ^ (n + 1)` times the Steinberg character of
`GL (Fin (n + 1)) k`.

The proof proceeds by strong induction from `μ * 𝟙 = 1` and the graded convolution formula
(`TauCeti.HallAlgebra.rankPart_mul`), expanding `rankPart (n + 1) μ` over cut sets
`s : Finset (Fin n)` and translating each term via parabolic induction.

## Main results

* `TauCeti.HallAlgebra.rankPart_moebius_succ_eq_neg_sub_sum`: graded recurrence for
  `rankPart (n + 1) μ` from `μ * 𝟙 = 1`.
* `TauCeti.HallAlgebra.rankPart_moebius_succ`: alternating-sum expansion of `rankPart (n + 1) μ`.
* `TauCeti.HallAlgebra.toClassFunction_moebius_eq_sum_indClassFunction`: bundled alternating-sum
  identity for `moebius.toClassFunction (Fin (n + 1))` in `ClassFunction ℂ (GL (Fin (n + 1)) k)`.

## References

* R. W. Carter, *Finite groups of Lie type: conjugacy classes and complex characters*, Wiley (1985).
* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* Builds on `TauCeti.HallAlgebra.moebius` and `TauCeti.HallAlgebra.constOne` (adapted from
  `src/Lib/LocalGL/Green/HallAlgebra.lean` and `src/Lib/LocalGL/Green/CuspidalFunctions.lean` in
  grh-lean, https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Matrix
open scoped BigOperators

namespace TauCeti

/-- Cutting between all consecutive indices gives the ordinary upper-triangular subgroup. -/
-- Rewrite the subgroup before `Fin.card_filter_castSucc_lt` simplifies its ranking.
@[simp↓]
theorem blockTriangularGroup_fullCuts (R : Type*) [CommRing R] (n : ℕ) :
    blockTriangularGroup R
        (fun i : Fin (n + 1) ↦ ((Finset.univ : Finset (Fin n)).filter (·.castSucc < i)).card) =
      upperTriangularGroup (Fin (n + 1)) R := by
  simp only [Fin.card_filter_castSucc_lt]
  exact blockTriangularGroup_eq_upperTriangularGroup_of_strictMono Fin.val_strictMono

end TauCeti

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k]

/-- Graded recurrence for `rankPart (n + 1) moebius` from `moebius * constOne = 1`. -/
theorem rankPart_moebius_succ_eq_neg_sub_sum (n : ℕ) :
    rankPart (n + 1) (moebius : HallAlgebra k) = -rankPart (n + 1) constOne -
      ∑ j : Fin n, rankPart (j.val + 1) moebius * rankPart (n - j.val) constOne := by
  have hzero : rankPart (n + 1) ((moebius : HallAlgebra k) * constOne) = 0 := by
    rw [moebius_mul_constOne, one_eq_rankPart, rankPart_rankPart_of_ne (Nat.succ_ne_zero n)]
  have hsplit : rankPart (n + 1) ((moebius : HallAlgebra k) * constOne) =
      (∑ j : Fin n, rankPart (j.val + 1) moebius * rankPart (n - j.val) constOne) +
        rankPart (n + 1) constOne + rankPart (n + 1) moebius := by
    rw [rankPart_mul, Finset.sum_range_succ, Finset.sum_range_succ',
      Fin.sum_univ_eq_sum_range (fun x ↦ rankPart (x + 1) moebius * rankPart (n - x) constOne)]
    simp [← one_eq_rankPart]
  rw [eq_neg_of_add_eq_zero_right (hsplit.symm.trans hzero)]
  abel

/-- Alternating-sum expansion of `rankPart (n + 1) moebius` over cut sets `s : Finset (Fin n)`. -/
theorem rankPart_moebius_succ (n : ℕ) :
    rankPart (n + 1) (moebius : HallAlgebra k) =
      ∑ s : Finset (Fin n), (-1 : ℂ) ^ (s.card + 1) •
        ∏ a ∈ Finset.range (s.card + 1),
          rankPart (Fintype.card {i : Fin (n + 1) // (s.filter (·.castSucc < i)).card = a})
            constOne := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [rankPart_moebius_succ_eq_neg_sub_sum, Fin.sum_univ_finset_eq_add_sum_insert_max]
    have hempty : (-1 : ℂ) ^ ((∅ : Finset (Fin n)).card + 1) •
        ∏ a ∈ Finset.range ((∅ : Finset (Fin n)).card + 1),
          rankPart (Fintype.card {i : Fin (n + 1) //
            ((∅ : Finset (Fin n)).filter (·.castSucc < i)).card = a})
            (constOne : HallAlgebra k) = -rankPart (n + 1) constOne := by simp
    rw [hempty, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih j.val j.isLt, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_mul_assoc, ← neg_smul,
      j.prod_card_filter_castSucc_lt_insert_max t (fun d ↦ rankPart d constOne),
      j.card_insert_map_castLEEmb]
    congr 1
    ring

/-- **Steinberg alternating sum for `moebius` on `GL (Fin (n + 1)) k`.** As an element of
`ClassFunction ℂ (GL (Fin (n + 1)) k)`, the restriction of `μ = constOne⁻¹` to
`GL (Fin (n + 1)) k` is the alternating sum over all cut sets `s : Finset (Fin n)` of
`(-1) ^ (s.card + 1)` times the parabolic permutation character induced from
`blockTriangularGroup k (fun i ↦ (s.filter (·.castSucc < i)).card)`. -/
theorem toClassFunction_moebius_eq_sum_indClassFunction (n : ℕ) :
    moebius.toClassFunction (Fin (n + 1)) =
      ∑ s : Finset (Fin n), (-1 : ℂ) ^ (s.card + 1) •
        (blockTriangularGroup k
          (fun i : Fin (n + 1) ↦ (s.filter (·.castSucc < i)).card)).indClassFunction
            ⟨1, ClassFunction.mem_iff.mpr fun _ _ ↦ rfl⟩ := by
  let _ := Fintype.ofFinite k
  ext g
  rw [← toClassFunction_rankPart]
  simp only [Fintype.card_fin]
  rw [rankPart_moebius_succ]
  simp only [toClassFunction_apply, finset_sum_apply, Submodule.coe_sum, Finset.sum_apply,
    smul_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, Subgroup.indClassFunction_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← toClassFunction_apply (∏ a ∈ Finset.range (s.card + 1), _)]
  have hmem : ∀ i : Fin (n + 1), (s.filter (·.castSucc < i)).card ∈ Finset.range (s.card + 1) :=
    fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  rw [toClassFunction_prod_rankPart_eq_indClassFun
    (fun i : Fin (n + 1) ↦ (s.filter (·.castSucc < i)).card) (fun _ ↦ constOne) hmem]
  congr 2; funext p; simp [toClassFunction_apply, constOne_apply]

end TauCeti.HallAlgebra
