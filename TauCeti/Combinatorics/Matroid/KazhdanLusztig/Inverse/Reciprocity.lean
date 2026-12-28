/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Inverse.Basic
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Units
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Flats
import Mathlib.Tactic.LinearCombination

/-!
# Reciprocity characterizes the inverse Kazhdan–Lusztig polynomials of matroids

Let `Q_M` be the inverse Kazhdan–Lusztig polynomial of a finite loopless matroid `M`
(`Matroid.inverseKazhdanLusztigPolynomial`), and `χ_M` its characteristic polynomial. This file
proves the reciprocity

`(-t) ^ r(M) Q_M(t⁻¹) = ∑ F, (-1) ^ r(F) Q_{M ↾ F}(t) t ^ (r(M) - r(F)) χ_{M ／ F}(t⁻¹)`

and shows that, together with `Q_M = 1` in rank zero and `deg Q_M < r(M) / 2` in positive rank, it
determines the family `Q`. The three conditions are `TauCeti.IsInvKL`.

## Main results

* `Matroid.reflect_inverseKazhdanLusztigIncidence`: reciprocity in the incidence algebra of the
  lattice of flats.
* `TauCeti.isInvKL_inverseKazhdanLusztigPolynomial`: the inverse Kazhdan–Lusztig polynomials satisfy
  the three conditions, so such a family exists (`TauCeti.exists_isInvKL`).
* `TauCeti.isInvKL_unique`: two families satisfying the conditions agree at every finite loopless
  matroid; `TauCeti.IsInvKL.eq_of_orderIso` is the version for two matroids, possibly on different
  types, with isomorphic lattices of flats.

## References

* T. Braden, J. Huh, J. P. Matherne, N. Proudfoot and B. Wang, *Singular Hodge theory for
  combinatorial geometries*, arXiv:2010.06088v2, p. 5 and Remark 1.16, for the characterization.
* A. L. L. Gao and M. H. Y. Xie, *The inverse Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:2007.15349.
-/

public section

open Finset Polynomial IncidenceAlgebra

namespace Matroid

open TauCeti

variable {α : Type*} {M : Matroid α} [M.Finite]

/-- **Reciprocity in the incidence algebra.** The reversal of the inverse Kazhdan–Lusztig function
of the lattice of flats is its convolution with the sign twist of the reversed characteristic
function. -/
theorem reflect_inverseKazhdanLusztigIncidence :
    reflect (grade ℕ) M.inverseKazhdanLusztigIncidence =
      M.inverseKazhdanLusztigIncidence *
        incidenceSignTwist (grade ℕ) (reflect (grade ℕ) M.characteristicIncidence) := by
  classical
  let ε : IncidenceAlgebra ℤ[X] M.Flat ≃+* IncidenceAlgebra ℤ[X] M.Flat :=
    incidenceSignTwist (grade ℕ)
  let f := M.kazhdanLusztigIncidence
  let κ := M.characteristicIncidence
  let Q := M.inverseKazhdanLusztigIncidence
  have hdeg (F G : M.Flat) (h : F ≤ G) : (ε f F G).natDegree ≤ grade ℕ G - grade ℕ F := by
    have := natDegree_kazhdanLusztigIncidence_le h
    rw [incidenceSignTwist_apply]
    obtain hs | hs := neg_one_pow_eq_or ℤ[X] (grade ℕ F + grade ℕ G) <;>
      simpa only [hs, one_mul, neg_mul, natDegree_neg] using this
  -- Reversing `Q * ε f = 1` gives a left inverse `reflect Q * ε κ` of `ε f`, which must be `Q`.
  have h₁ : reflect (grade ℕ) Q * ε κ = Q := by
    refine left_inv_eq_right_inv (a := ε f) ?_ signTwist_kazhdanLusztigIncidence_mul_inverse
    rw [mul_assoc, ← map_mul, ← reflect_kazhdanLusztigIncidence, ← reflect_incidenceSignTwist,
      ← IncidenceAlgebra.reflect_mul grade_mono
        (fun _ _ ↦ natDegree_inverseKazhdanLusztigIncidence_le) hdeg,
      inverse_mul_signTwist_kazhdanLusztigIncidence, IncidenceAlgebra.reflect_one]
  -- The reversal of `ε κ` is the inverse of `ε κ`.
  have h₂ : ε κ * ε (reflect (grade ℕ) κ) = 1 := by
    rw [← map_mul, mul_eq_one_comm.1 reflect_characteristicIncidence_mul_characteristicIncidence,
      map_one]
  calc reflect (grade ℕ) Q = reflect (grade ℕ) Q * ε κ * ε (reflect (grade ℕ) κ) := by
        rw [mul_assoc, h₂, mul_one]
    _ = Q * ε (reflect (grade ℕ) κ) := by rw [h₁]

/-- **Reciprocity.** For a finite matroid `M` of rank `r`,
`(-t) ^ r Q_M(t⁻¹) = ∑ F, (-1) ^ r(F) Q_{M ↾ F}(t) t ^ (r - r(F)) χ_{M ／ F}(t⁻¹)`, the sum being
over the flats of `M`. -/
theorem neg_one_pow_mul_reflect_inverseKazhdanLusztigPolynomial (M : Matroid α) [M.Finite] :
    (-1) ^ M.eRank.toNat * M.inverseKazhdanLusztigPolynomial.reflect M.eRank.toNat =
      ∑ F ∈ Icc (⊥ : M.Flat) ⊤, (-1) ^ (M.eRk F).toNat *
        (M ↾ (F : Set α)).inverseKazhdanLusztigPolynomial *
          (M ／ (F : Set α)).characteristicPolynomial.reflect
            (M.eRank.toNat - (M.eRk F).toNat) := by
  have h := congrArg (fun g : IncidenceAlgebra ℤ[X] M.Flat ↦ g ⊥ ⊤)
    (reflect_inverseKazhdanLusztigIncidence (M := M))
  simp only [reflect_apply, IncidenceAlgebra.mul_apply,
    inverseKazhdanLusztigIncidence_bot, incidenceSignTwist_apply, characteristicIncidence_top,
    Flat.grade_eq_toNat_eRk, Flat.coe_top, eRk_ground, restrict_ground_eq_self,
    Flat.eRk_eq_zero_iff.2, ENat.toNat_zero, Nat.sub_zero] at h
  rw [h, mul_sum]
  refine sum_congr rfl fun F _ ↦ ?_
  have hs : (-1 : ℤ[X]) ^ M.eRank.toNat * (-1) ^ M.eRank.toNat = 1 := neg_one_pow_mul_neg_one_pow _
  rw [pow_add]
  linear_combination ((-1) ^ (M.eRk F).toNat *
    (M ↾ (F : Set α)).inverseKazhdanLusztigPolynomial *
      (M ／ (F : Set α)).characteristicPolynomial.reflect
        (M.eRank.toNat - (M.eRk F).toNat)) * hs

end Matroid

namespace TauCeti

open Matroid

variable {α : Type*}

/-- The conditions characterizing the inverse Kazhdan–Lusztig polynomials of finite loopless
matroids. At rank zero the value is one. At positive rank the degree is strictly less than half the
rank. Reciprocity holds at every rank. -/
structure IsInvKL (Q : Matroid α → ℤ[X]) : Prop where
  /-- The normalization at rank zero, when looplessness forces the ground set to be empty. -/
  eq_one_of_eRank_eq_zero : ∀ {M : Matroid α}, M.Loopless → M.eRank = 0 → Q M = 1
  /-- The strict half-degree bound at positive rank. -/
  two_mul_natDegree_lt : ∀ {M : Matroid α} [M.Finite], M.Loopless → 0 < M.eRank →
    2 * (Q M).natDegree < M.eRank.toNat
  /-- The reciprocity expressing the reflection in the rank as a sum over all flats. -/
  neg_one_pow_mul_reflect_eq_sum : ∀ {M : Matroid α} [M.Finite], M.Loopless →
    (-1) ^ M.eRank.toNat * (Q M).reflect M.eRank.toNat =
      ∑ F ∈ Finset.Icc (⊥ : M.Flat) ⊤, (-1) ^ (M.eRk F).toNat * Q (M ↾ F) *
        (M ／ (F : Set α)).characteristicPolynomial.reflect (M.eRank.toNat - (M.eRk F).toNat)

variable {Q Q' : Matroid α → ℤ[X]}

/-- On a finite loopless matroid the difference between the reflection and the family value is a
signed sum over the proper flats. -/
theorem IsInvKL.reflect_sub_self_eq_sum (h : IsInvKL Q) {M : Matroid α} [M.Finite]
    (hM : M.Loopless) :
    (Q M).reflect M.eRank.toNat - Q M =
      (-1) ^ M.eRank.toNat *
        ∑ F ∈ Finset.Ico (⊥ : M.Flat) ⊤, (-1) ^ (M.eRk F).toNat * Q (M ↾ F) *
          (M ／ (F : Set α)).characteristicPolynomial.reflect
            (M.eRank.toNat - (M.eRk F).toNat) := by
  have hrec := h.neg_one_pow_mul_reflect_eq_sum hM
  have htop : M ／ M.E = emptyOn α := by rw [← ground_eq_empty_iff, contract_ground, sdiff_self]; rfl
  -- the term of the whole ground set is `(-1) ^ r(M) Q_M`
  have hone : (M ／ ((⊤ : M.Flat) : Set α)).characteristicPolynomial.reflect
      (M.eRank.toNat - (M.eRk (⊤ : M.Flat)).toNat) = 1 := by
    simp [htop]
  rw [← Finset.sum_Ico_add_eq_sum_Icc bot_le, hone, mul_one] at hrec
  simp only [Flat.coe_top, eRk_ground, restrict_ground_eq_self] at hrec
  have hs : (-1 : ℤ[X]) ^ M.eRank.toNat * (-1) ^ M.eRank.toNat = 1 := neg_one_pow_mul_neg_one_pow _
  linear_combination (-1) ^ M.eRank.toNat * hrec - ((Q M).reflect M.eRank.toNat - Q M) * hs

/-- The value of a family satisfying the inverse Kazhdan–Lusztig conditions at a finite loopless
matroid depends only on the lattice of flats: two families, possibly on different ambient types,
agree at matroids with isomorphic lattices of flats. -/
theorem IsInvKL.eq_of_orderIso {β : Type*} {R : Matroid β → ℤ[X]} (h : IsInvKL Q) (h' : IsInvKL R)
    {M : Matroid α} {N : Matroid β} [hfin : M.Finite] [hfin' : N.Finite] (hM : M.Loopless)
    (hN : N.Loopless) (e : M.Flat ≃o N.Flat) : Q M = R N := by
  induction M using (measure fun N : Matroid α ↦ N.E.ncard).wf.induction
    generalizing N hfin hfin' with
  | h M ih =>
    have hMN : M.eRank = N.eRank := Flat.eRank_eq_of_orderIso e
    obtain hr | hr := eq_zero_or_pos M.eRank
    · rw [h.eq_one_of_eRank_eq_zero hM hr, h'.eq_one_of_eRank_eq_zero hN (hMN ▸ hr)]
    apply Polynomial.eq_of_reflect_sub_self_eq (h.two_mul_natDegree_lt hM hr)
      (hMN ▸ h'.two_mul_natDegree_lt hN (hMN ▸ hr))
    rw [h.reflect_sub_self_eq_sum hM, hMN, h'.reflect_sub_self_eq_sum hN]
    congr 1
    refine Finset.sum_equiv e.toEquiv (by simp [lt_top_iff_ne_top]) fun F hF ↦ ?_
    have hlt : (F : Set α) ⊂ M.E := SetLike.coe_ssubset_coe.2 (Finset.mem_Ico.1 hF).2
    have := F.isFlat.contract_loopless
    have := (e F).isFlat.contract_loopless
    rw [RelIso.coe_fn_toEquiv, characteristicPolynomial_eq_of_orderIso
      ((Flat.iciOrderIso F).symm.trans ((e.Ici F).trans (Flat.iciOrderIso (e F)))),
      ih (M ↾ F) (Set.ncard_lt_ncard hlt M.ground_finite)
      (M.restrict_isRestriction F F.coe_subset_ground).loopless
      (N.restrict_isRestriction (e F) (e F).coe_subset_ground).loopless
      ((Flat.iicOrderIso F).symm.trans ((e.Iic F).trans (Flat.iicOrderIso (e F)))),
      Flat.eRk_orderIso_apply]

/-- **Uniqueness of the inverse Kazhdan–Lusztig polynomials.** Two families satisfying the inverse
Kazhdan–Lusztig conditions on the same ambient type agree at every finite loopless matroid. -/
theorem isInvKL_unique (h : IsInvKL Q) (h' : IsInvKL Q') (M : Matroid α) [M.Finite]
    (hM : M.Loopless) : Q M = Q' M :=
  h.eq_of_orderIso h' hM hM (.refl _)

/-- The inverse Kazhdan–Lusztig polynomials of matroids satisfy the inverse Kazhdan–Lusztig
conditions. -/
theorem isInvKL_inverseKazhdanLusztigPolynomial :
    IsInvKL (inverseKazhdanLusztigPolynomial : Matroid α → ℤ[X]) where
  eq_one_of_eRank_eq_zero {M} hM hr := by
    rw [eRank_eq_zero_iff, eq_loopyOn_iff_loops, loops_eq_empty] at hr
    obtain rfl := ground_eq_empty_iff.mp hr.1.symm
    exact inverseKazhdanLusztigPolynomial_emptyOn
  two_mul_natDegree_lt _ hr := two_mul_natDegree_inverseKazhdanLusztigPolynomial_lt hr
  neg_one_pow_mul_reflect_eq_sum _ := neg_one_pow_mul_reflect_inverseKazhdanLusztigPolynomial _

/-- There is a family of integer polynomials satisfying the inverse Kazhdan–Lusztig conditions on
the matroids on any given type. -/
theorem exists_isInvKL : ∃ Q : Matroid α → ℤ[X], IsInvKL Q :=
  ⟨_, isInvKL_inverseKazhdanLusztigPolynomial⟩

/-- Every family satisfying the inverse Kazhdan–Lusztig conditions takes the inverse Kazhdan–Lusztig
polynomials as its values at finite loopless matroids. -/
theorem IsInvKL.eq_inverseKazhdanLusztigPolynomial (h : IsInvKL Q) (M : Matroid α) [M.Finite]
    [hM : M.Loopless] : Q M = M.inverseKazhdanLusztigPolynomial :=
  isInvKL_unique h isInvKL_inverseKazhdanLusztigPolynomial M hM

end TauCeti
