/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Interval
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Inversion

/-!
# Sums of characteristic polynomials of contractions

Let `F` be a flat of corank `d` in a finite matroid `M`. Summing the characteristic polynomials
of the contractions `M ／ G` over all flats `G ≥ F` gives `X ^ d`. Omitting the ground set and
using reduced characteristic polynomials gives the geometric sum of length `d`. Both formulas
allow loops in `M` since every flat contains all the loops.

For a loopless matroid of rank `r`, taking `F` to be the bottom flat gives a recurrence for the
reduced characteristic polynomial. Summing instead over the closures of singletons weights each
proper flat by its cardinality and gives the geometric sum of length `r - 1` times the size of
the ground set. At `X = 1` these two identities give the sums needed to compute the value and
first derivative of the topological zeta function at zero.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, Proposition 2.2 and Corollaries 2.3–2.4.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α : Type*} {M : Matroid α} [M.Finite]

/-- The characteristic polynomials of the contractions by all flats above or equal to `F`
sum to `X` raised to the corank of `F`. -/
theorem sum_Icc_characteristicPolynomial_contract (F : M.Flat) :
    ∑ G ∈ Icc F ⊤, (M ／ (G : Set α)).characteristicPolynomial =
      X ^ (M.eRank.toNat - (M.eRk F).toNat) := by
  classical
  rw [← Ici_eq_Icc]
  refine ((IncidenceAlgebra.sum_Ici_eq_iff
    (fun G : M.Flat ↦ (M ／ (G : Set α)).characteristicPolynomial)
    (fun H ↦ X ^ (M.eRank.toNat - (M.eRk H).toNat))).2 ?_ F).symm
  intro G
  simpa only [Flat.coe_top, restrict_ground_eq_self, eRk_ground, Ici_eq_Icc,
    IncidenceAlgebra.map_mu C C_1] using
    characteristicPolynomial_restrict_contract_eq_sum (le_top : G ≤ ⊤)

/-- The sum of the reduced characteristic polynomials of the contractions by proper flats
containing `F` is the geometric sum of length the corank of `F`. -/
theorem sum_Ico_reducedCharacteristicPolynomial_contract (F : M.Flat) :
    ∑ G ∈ Ico F ⊤, (M ／ (G : Set α)).reducedCharacteristicPolynomial =
      ∑ i ∈ range (M.eRank.toNat - (M.eRk F).toNat), X ^ i := by
  have h := sum_Icc_characteristicPolynomial_contract F
  have htop : M ／ M.E = emptyOn α := ground_eq_empty_iff.1 (by simp)
  rw [Icc_eq_cons_Ico le_top, sum_cons] at h
  simp only [Flat.coe_top, htop, characteristicPolynomial_emptyOn] at h
  apply mul_left_cancel₀ (show (X - 1 : ℤ[X]) ≠ 0 by simpa using X_sub_C_ne_zero (1 : ℤ))
  rw [mul_geom_sum, ← h, add_sub_cancel_left, mul_sum]
  refine sum_congr rfl fun G hG ↦ X_sub_one_mul_reducedCharacteristicPolynomial _ ?_
  rw [contract_ground, Set.sdiff_nonempty, ← Flat.coe_top, SetLike.coe_subset_coe]
  exact (mem_Ico.1 hG).2.not_ge

variable (M) [M.Loopless]

/-- The reduced characteristic polynomial of a loopless matroid is the geometric sum of length
its rank minus the contributions of the contractions by nonempty proper flats. -/
theorem reducedCharacteristicPolynomial_eq_geom_sum_sub_sum_contract :
    M.reducedCharacteristicPolynomial = (∑ i ∈ range M.eRank.toNat, X ^ i) -
      ∑ F ∈ Ioo (⊥ : M.Flat) ⊤, (M ／ (F : Set α)).reducedCharacteristicPolynomial := by
  have h := sum_Ico_reducedCharacteristicPolynomial_contract (⊥ : M.Flat)
  by_cases hbt : (⊥ : M.Flat) = ⊤
  · have hE : M.E = ∅ := by simpa using congrArg SetLike.coe hbt.symm
    simp [hbt, ground_eq_empty_iff.1 hE]
  rw [Ico_eq_cons_Ioo (lt_of_le_of_ne bot_le hbt), sum_cons] at h
  simpa using eq_sub_of_add_eq h

/-- Weighting each nonempty proper flat by its size counts it once for each ground element
whose rank-one closure it contains. The resulting sum of reduced characteristic polynomials
is the size of the ground set times the geometric sum of length one less than the rank. -/
theorem sum_ncard_mul_reducedCharacteristicPolynomial_contract :
    ∑ F ∈ Ioo (⊥ : M.Flat) ⊤,
      (F : Set α).ncard * (M ／ (F : Set α)).reducedCharacteristicPolynomial =
      M.E.ncard * ∑ i ∈ range (M.eRank.toNat - 1), (X : ℤ[X]) ^ i := by
  let p (F : M.Flat) := (M ／ (F : Set α)).reducedCharacteristicPolynomial
  calc
    _ = ∑ F ∈ Ioo (⊥ : M.Flat) ⊤, ∑ _e ∈ (M.ground_finite.subset F.coe_subset_ground).toFinset,
          p F := by
      refine sum_congr rfl fun F _ ↦ ?_
      rw [sum_const, nsmul_eq_mul,
        Set.ncard_eq_toFinset_card _ (M.ground_finite.subset F.coe_subset_ground)]
    _ = ∑ e ∈ M.ground_finite.toFinset, ∑ F ∈ Ico (Flat.closure M {e}) ⊤, p F := by
      refine sum_comm' fun F e ↦ ?_
      simp only [mem_Ioo, mem_Ico, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨_, hF⟩, he⟩
        exact ⟨⟨Flat.closure_le_of_subset (Set.singleton_subset_iff.2 he), hF⟩,
          F.coe_subset_ground he⟩
      · rintro ⟨⟨hF, htop⟩, he⟩
        have heF := Set.singleton_subset_iff.1 ((Flat.closure_le_iff
          (Set.singleton_subset_iff.2 he)).1 hF)
        exact ⟨⟨bot_lt_iff_ne_bot.2 (by rintro rfl; simp at heF), htop⟩, heF⟩
    _ = _ := by
      rw [Set.ncard_eq_toFinset_card _ M.ground_finite, ← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun e he ↦ ?_
      have heE := M.ground_finite.mem_toFinset.1 he
      simpa only [Flat.coe_closure, eRk_closure_eq, M.eRk_singleton_eq heE, ENat.toNat_one] using
        sum_Ico_reducedCharacteristicPolynomial_contract (Flat.closure M {e})

/-- At `1`, the reduced characteristic polynomials of a loopless matroid and of its contractions
by nonempty proper flats sum to its rank. -/
theorem eval_one_reducedCharacteristicPolynomial_add_sum_contract :
    M.reducedCharacteristicPolynomial.eval 1 +
      ∑ F ∈ Ioo (⊥ : M.Flat) ⊤, (M ／ (F : Set α)).reducedCharacteristicPolynomial.eval 1 =
        (M.eRank.toNat : ℤ) := by
  have h := congrArg (eval (1 : ℤ)) M.reducedCharacteristicPolynomial_eq_geom_sum_sub_sum_contract
  simp only [eval_sub, eval_finsetSum, eval_pow, eval_X, one_pow, sum_const, card_range,
    nsmul_eq_mul, mul_one] at h
  rw [h, sub_add_cancel]

/-- At `1`, the reduced characteristic polynomials of the contractions by nonempty proper flats,
each weighted by the size of its flat, sum to the size of the ground set times one less than
the rank. -/
theorem sum_ncard_mul_eval_one_reducedCharacteristicPolynomial_contract :
    ∑ F ∈ Ioo (⊥ : M.Flat) ⊤,
      ((F : Set α).ncard : ℤ) * (M ／ (F : Set α)).reducedCharacteristicPolynomial.eval 1 =
        (M.E.ncard : ℤ) * ((M.eRank.toNat - 1 : ℕ) : ℤ) := by
  simpa only [eval_finsetSum, eval_mul, eval_natCast, eval_pow, eval_X, one_pow, sum_const,
    card_range, nsmul_eq_mul, mul_one] using
    congrArg (eval (1 : ℤ)) (sum_ncard_mul_reducedCharacteristicPolynomial_contract (M := M))

end Matroid
