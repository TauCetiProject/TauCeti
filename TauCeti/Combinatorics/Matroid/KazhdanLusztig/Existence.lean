/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.Flat.Map
public import TauCeti.Combinatorics.Matroid.Flat.Simplification
public import TauCeti.Combinatorics.Matroid.KazhdanLusztig.Uniqueness
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Algebra.Polynomial.Reverse.Truncation
import TauCeti.Combinatorics.Matroid.CharacteristicPolynomial.Interval
import TauCeti.Combinatorics.Matroid.Minor.Rank

/-!
# The Kazhdan–Lusztig polynomial of a matroid

`Matroid.kazhdanLusztigPolynomial` is the Kazhdan–Lusztig polynomial of a finite loopless matroid,
an integer polynomial built by recursion over the contractions by nonempty flats. The recursive
sum `R = ∑ F ≠ ∅, χ_{M ↾ F} P_{M ／ F}` satisfies `t ^ r(M) R(t⁻¹) = -R(t)`, because reversed
characteristic polynomials of restrictions are inverse to characteristic polynomials of
contractions. Hence the negative of the part of `R` in degrees below half the rank is a polynomial
`P` with `t ^ r(M) P(t⁻¹) - P(t) = R(t)`.

## Main results

* `TauCeti.isKL_kazhdanLusztigPolynomial`: these polynomials satisfy the Kazhdan–Lusztig
  conditions `TauCeti.IsKL`, so such a family exists (`TauCeti.exists_isKL`).
* `Matroid.coeff_kazhdanLusztigPolynomial_of_two_mul_lt`: the recursion for the coefficients in
  degrees below half the rank.
* `TauCeti.IsKL.eq_kazhdanLusztigPolynomial`: they are the values of any family satisfying the
  conditions.
* `Matroid.two_mul_natDegree_kazhdanLusztigPolynomial_le`: the degree of the polynomial is at most
  half the rank.
* `Matroid.kazhdanLusztigPolynomial_eq_of_orderIso`: the polynomial depends only on the lattice of
  flats. In particular it is invariant under relabelling
  (`Matroid.kazhdanLusztigPolynomial_map`) and under passing to representatives of the parallel
  classes, that is, to a simplification
  (`Matroid.kazhdanLusztigPolynomial_restrict_of_representatives`).

## References

* B. Elias, N. Proudfoot and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*,
  arXiv:1412.7408v2, Theorem 2.2.
* The truncation argument follows `CoxeterSystem.pPolynomial`, the analogous construction for
  Coxeter groups.
-/

public section

open Finset Polynomial

namespace Matroid

variable {α : Type*} {M : Matroid α}

open scoped Classical in
/-- The **Kazhdan–Lusztig polynomial** of a finite loopless matroid. It is `1` in rank zero, and in
positive rank the negative of the part in degrees below half the rank of
`∑ F ≠ ⊥, χ_{M ↾ F} P_{M ／ F}`. It is characterized by `TauCeti.isKL_kazhdanLusztigPolynomial` and
`TauCeti.IsKL.eq_kazhdanLusztigPolynomial`. Its values at matroids that are infinite or have loops
have no significance. -/
noncomputable def kazhdanLusztigPolynomial (M : Matroid α) : ℤ[X] :=
  if _ : M.Finite then
    if M.eRank = 0 then 1 else
      -((∑ F ∈ (Ioc (⊥ : M.Flat) ⊤).attach, (M ↾ (F.val : Set α)).characteristicPolynomial *
          kazhdanLusztigPolynomial (M ／ (F.val : Set α))) %ₘ X ^ ((M.eRank.toNat + 1) / 2))
  else 0
termination_by M.E.ncard
decreasing_by exact Flat.ncard_ground_contract_lt (mem_Ioc.1 F.property).1

/-- The defining recursion in positive rank: the Kazhdan–Lusztig polynomial is the negative of the
part in degrees below half the rank of `∑ F ≠ ⊥, χ_{M ↾ F} P_{M ／ F}`. -/
lemma kazhdanLusztigPolynomial_eq_neg_modByMonic [M.Finite] (hM : M.eRank ≠ 0) :
    M.kazhdanLusztigPolynomial =
      -((∑ F ∈ Ioc (⊥ : M.Flat) ⊤, (M ↾ (F : Set α)).characteristicPolynomial *
          (M ／ (F : Set α)).kazhdanLusztigPolynomial) %ₘ X ^ ((M.eRank.toNat + 1) / 2)) := by
  rw [kazhdanLusztigPolynomial, dite_eq_left ‹M.Finite›, ite_eq_right hM,
    sum_attach (Ioc (⊥ : M.Flat) ⊤) fun F ↦ (M ↾ (F : Set α)).characteristicPolynomial *
      (M ／ (F : Set α)).kazhdanLusztigPolynomial]

/-- The coefficient recursion: below half the rank, the coefficients of the Kazhdan–Lusztig
polynomial are the negatives of those of `∑ F ≠ ⊥, χ_{M ↾ F} P_{M ／ F}`. If `M` is loopless of
positive rank, the coefficients in all other degrees vanish, by
`TauCeti.IsKL.two_mul_natDegree_lt`. -/
lemma coeff_kazhdanLusztigPolynomial_of_two_mul_lt [M.Finite] {i : ℕ}
    (hi : 2 * i < M.eRank.toNat) :
    M.kazhdanLusztigPolynomial.coeff i =
      -∑ F ∈ Ioc (⊥ : M.Flat) ⊤, ((M ↾ (F : Set α)).characteristicPolynomial *
        (M ／ (F : Set α)).kazhdanLusztigPolynomial).coeff i := by
  have hM : M.eRank ≠ 0 := by
    rintro h
    simp [h] at hi
  rw [kazhdanLusztigPolynomial_eq_neg_modByMonic hM, coeff_neg, coeff_modByMonic_X_pow_half,
    ite_eq_left hi, finsetSum_coeff]

/-- A sum over the flats of the contraction `M ／ F`, of characteristic polynomials of restrictions
times values at contractions, is a sum over the flats of `M` containing `F`. -/
private lemma sum_flat_contract [M.Finite] (P : Matroid α → ℤ[X]) (F : M.Flat) :
    ∑ H ∈ Icc (⊥ : (M ／ (F : Set α)).Flat) ⊤,
        (M ／ (F : Set α) ↾ (H : Set α)).characteristicPolynomial *
          P (M ／ (F : Set α) ／ (H : Set α)) =
      ∑ G ∈ Icc F ⊤,
        ((M ↾ (G : Set α)) ／ (F : Set α)).characteristicPolynomial * P (M ／ (G : Set α)) := by
  symm
  refine sum_bij' (fun G hG ↦ Flat.iciOrderIso F ⟨G, (mem_Icc.1 hG).1⟩)
    (fun H _ ↦ ((Flat.iciOrderIso F).symm H : M.Flat)) (by simp)
    (fun H _ ↦ mem_Icc.2 ⟨((Flat.iciOrderIso F).symm H).property, le_top⟩) (by simp) (by simp)
    fun G hG ↦ ?_
  have hFG : (F : Set α) ⊆ G := (mem_Icc.1 hG).1
  simp only [Flat.coe_iciOrderIso, contract_contract, Set.union_sdiff_cancel hFG,
    restrict_contract_eq_contract_restrict M hFG]

/-- The recursive sum is anti-reciprocal in the rank, provided that the values at contractions by
nonempty flats satisfy the degree bound and the reflection identity. -/
private lemma reflect_sum_eq_neg [M.Finite] [M.Loopless] (P : Matroid α → ℤ[X])
    (hdeg : ∀ F : M.Flat, ⊥ < F →
      (P (M ／ (F : Set α))).natDegree ≤ (M ／ (F : Set α)).eRank.toNat)
    (hrec : ∀ F : M.Flat, ⊥ < F →
      (P (M ／ (F : Set α))).reflect (M ／ (F : Set α)).eRank.toNat =
        ∑ H ∈ Icc (⊥ : (M ／ (F : Set α)).Flat) ⊤,
          (M ／ (F : Set α) ↾ (H : Set α)).characteristicPolynomial *
            P (M ／ (F : Set α) ／ (H : Set α))) :
    (∑ F ∈ Ioc (⊥ : M.Flat) ⊤,
        (M ↾ (F : Set α)).characteristicPolynomial * P (M ／ (F : Set α))).reflect M.eRank.toNat =
      -∑ F ∈ Ioc (⊥ : M.Flat) ⊤,
        (M ↾ (F : Set α)).characteristicPolynomial * P (M ／ (F : Set α)) := by
  classical
  let χ (F G : M.Flat) : ℤ[X] := ((M ↾ (G : Set α)) ／ (F : Set α)).characteristicPolynomial
  let ρ (F : M.Flat) : ℤ[X] := (χ ⊥ F).reflect (M.eRk F).toNat
  have hχ (F : M.Flat) : χ ⊥ F = (M ↾ (F : Set α)).characteristicPolynomial := by
    simp [χ]
  calc
    _ = ∑ F ∈ Ioc (⊥ : M.Flat) ⊤, ∑ G ∈ Icc F ⊤, ρ F * χ F G * P (M ／ (G : Set α)) := by
      rw [reflect_sum]
      refine sum_congr rfl fun F hF ↦ ?_
      have hF' := (mem_Ioc.1 hF).1
      have hrk : M.eRank.toNat = (M.eRk F).toNat + (M ／ (F : Set α)).eRank.toNat := by
        rw [← eRank_contract_add_eRk M F, ENat.toNat_add ((eRank_ne_top_iff _).2 inferInstance)
          (eRk_ne_top_iff.2 (M.isRkFinite_set _)), add_comm]
      have hd : (χ ⊥ F).natDegree ≤ (M.eRk F).toNat := by
        rw [hχ, ← eRank_restrict]
        exact natDegree_characteristicPolynomial_le _
      rw [← hχ, hrk, reflect_mul _ _ hd (hdeg F hF'), hrec F hF',
        sum_flat_contract, mul_sum]
      simp only [ρ, χ, mul_assoc]
    _ = ∑ G ∈ Ioc (⊥ : M.Flat) ⊤, ∑ F ∈ Ioc ⊥ G, ρ F * χ F G * P (M ／ (G : Set α)) := by
      refine sum_comm' fun F G ↦ ?_
      simp only [mem_Ioc, mem_Icc, le_top, and_true]
      exact ⟨fun h ↦ ⟨h, h.1.trans_le h.2⟩, fun h ↦ h.1⟩
    _ = _ := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun G hG ↦ ?_
      have h := sum_reflect_characteristicPolynomial_mul (⊥ : M.Flat) G
      -- The term of the empty flat is the characteristic polynomial of `M ↾ G`.
      rw [ite_eq_right (mem_Ioc.1 hG).1.ne, ← sum_Ioc_add_eq_sum_Icc bot_le] at h
      rw [← sum_mul, ← neg_mul, ← hχ]
      congr 1
      refine eq_neg_of_add_eq_zero_left ?_
      simpa [ρ, χ, Flat.eRk_eq_zero_iff.2] using h

end Matroid

namespace TauCeti

open Matroid

variable {α : Type*}

/-- The Kazhdan–Lusztig polynomials of matroids satisfy the Kazhdan–Lusztig conditions. -/
theorem isKL_kazhdanLusztigPolynomial :
    IsKL (kazhdanLusztigPolynomial : Matroid α → ℤ[X]) := by
  refine isKL_iff.2 fun M hfin hM ↦ ?_
  induction M using (measure fun N : Matroid α ↦ N.E.ncard).wf.induction with
  | h M ih =>
    have ih' (F : M.Flat) (hF : ⊥ < F) := ih (M ／ (F : Set α)) (Flat.ncard_ground_contract_lt hF)
      inferInstance F.isFlat.contract_loopless
    rw [← sum_Ioc_add_eq_sum_Icc bot_le]
    simp only [Flat.coe_bot, M.loops_eq_empty, restrict_empty, characteristicPolynomial_emptyOn,
      contract_empty, one_mul]
    obtain hr | hr := eq_zero_or_pos M.eRank
    · have hone : M.kazhdanLusztigPolynomial = 1 := by
        rw [kazhdanLusztigPolynomial, dite_eq_left hfin, ite_eq_left hr]
      have htop : (⊤ : M.Flat) = ⊥ := by rw [← Flat.eRk_eq_zero_iff, Flat.coe_top, eRk_ground, hr]
      exact ⟨fun _ ↦ hone, fun h ↦ absurd hr h.ne', by simp [hone, htop, hr]⟩
    · have hd : 0 < M.eRank.toNat :=
        ENat.toNat_pos hr.ne' ((eRank_ne_top_iff _).2 inferInstance)
      refine ⟨fun h ↦ absurd h hr.ne', fun _ ↦ ?_, ?_⟩
      · rw [kazhdanLusztigPolynomial_eq_neg_modByMonic hr.ne', natDegree_neg]
        exact two_mul_natDegree_modByMonic_X_pow_half_lt _ hd
      · rw [← sub_eq_iff_eq_add, kazhdanLusztigPolynomial_eq_neg_modByMonic hr.ne']
        refine reflect_neg_modByMonic_X_pow_half_sub_of_isAddTorsionFree
          (reflect_sum_eq_neg _ (fun F hF ↦ ?_) fun F hF ↦ (ih' F hF).2.2)
        obtain hF₀ | hF₀ := eq_zero_or_pos (M ／ (F : Set α)).eRank
        · simp [(ih' F hF).1 hF₀]
        · have := (ih' F hF).2.1 hF₀
          omega

/-- There is a family of integer polynomials satisfying the Kazhdan–Lusztig conditions on the
matroids on any given type. -/
theorem exists_isKL : ∃ P : Matroid α → ℤ[X], IsKL P :=
  ⟨_, isKL_kazhdanLusztigPolynomial⟩

/-- Every family satisfying the Kazhdan–Lusztig conditions takes the Kazhdan–Lusztig polynomials
as its values at finite loopless matroids. -/
theorem IsKL.eq_kazhdanLusztigPolynomial {P : Matroid α → ℤ[X]} (h : IsKL P) (M : Matroid α)
    [M.Finite] [hM : M.Loopless] : P M = M.kazhdanLusztigPolynomial :=
  isKL_unique h isKL_kazhdanLusztigPolynomial M hM

end TauCeti

namespace Matroid

open TauCeti

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- The Kazhdan–Lusztig polynomial of the empty matroid is `1`. -/
@[simp] theorem kazhdanLusztigPolynomial_emptyOn :
    (emptyOn α).kazhdanLusztigPolynomial = 1 :=
  isKL_kazhdanLusztigPolynomial.eq_one_of_eRank_eq_zero ⟨by simp [loops]⟩ (eRank_emptyOn α)

/-- Twice the degree of the Kazhdan–Lusztig polynomial of a finite loopless matroid is at most the
rank. In positive rank the inequality is strict (`TauCeti.IsKL.two_mul_natDegree_lt`). -/
theorem two_mul_natDegree_kazhdanLusztigPolynomial_le (M : Matroid α) [M.Finite] [M.Loopless] :
    2 * M.kazhdanLusztigPolynomial.natDegree ≤ M.eRank.toNat := by
  obtain h | h := eq_zero_or_pos M.eRank
  · simp [isKL_kazhdanLusztigPolynomial.eq_one_of_eRank_eq_zero ‹_› h]
  · exact (isKL_kazhdanLusztigPolynomial.two_mul_natDegree_lt ‹_› h).le

/-- The Kazhdan–Lusztig polynomial of a finite loopless matroid depends only on its lattice of
flats. -/
theorem kazhdanLusztigPolynomial_eq_of_orderIso [M.Finite] [N.Finite] [hM : M.Loopless]
    [hN : N.Loopless] (e : M.Flat ≃o N.Flat) :
    M.kazhdanLusztigPolynomial = N.kazhdanLusztigPolynomial :=
  isKL_kazhdanLusztigPolynomial.eq_of_orderIso isKL_kazhdanLusztigPolynomial hM hN e

/-- Relabelling the ground set does not change the Kazhdan–Lusztig polynomial. -/
@[simp] theorem kazhdanLusztigPolynomial_map [M.Finite] [M.Loopless] {f : α → β}
    (hf : Set.InjOn f M.E) :
    (M.map f hf).kazhdanLusztigPolynomial = M.kazhdanLusztigPolynomial :=
  (kazhdanLusztigPolynomial_eq_of_orderIso (Flat.mapOrderIso hf)).symm

/-- Restricting a finite loopless matroid to a set of elements that meets every parallel class
does not change its Kazhdan–Lusztig polynomial. In particular a matroid and its simplification have
the same Kazhdan–Lusztig polynomial. -/
theorem kazhdanLusztigPolynomial_restrict_of_representatives [M.Finite] [M.Loopless] {R : Set α}
    (hR : R ⊆ M.E) (h : ∀ e ∈ M.E, ∃ r ∈ R, e ∈ M.closure {r}) :
    (M ↾ R).kazhdanLusztigPolynomial = M.kazhdanLusztigPolynomial :=
  have := (M.restrict_isRestriction R hR).finite
  have := (M.restrict_isRestriction R hR).loopless
  (kazhdanLusztigPolynomial_eq_of_orderIso
    (Flat.restrictOrderIsoOfRepresentatives hR fun e he ↦ h e he.1)).symm

end Matroid
