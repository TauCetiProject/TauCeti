/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Basic
public import TauCeti.RingTheory.StableRange
public import Mathlib.RingTheory.DedekindDomain.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection.FinTwo
import TauCeti.RingTheory.Ideal.Quotient.DedekindDomain
import TauCeti.RingTheory.StableRange.Commutative

/-!
# Descent of principal congruence subgroups of `SL₂` to a deeper level

Let `I` and `J` be ideals of a commutative ring `A` such that `A ⧸ J` has stable range one. Every
matrix of the principal congruence subgroup `Γ₂(I)` is the product of a matrix of Serre's relative
elementary subgroup `Eˢ(A, I)` and a matrix of `Γ₂(J)`. When `J ≤ I` this says that the transition
map `Γ₂(J) / Eˢ(A, J) → Γ₂(I) / Eˢ(A, I)` is surjective.

The stable range hypothesis holds for every nonzero ideal `J` of a commutative ring in which nonzero
prime ideals are maximal, so in particular for every nonzero ideal of a Dedekind domain.

## Main results

* `Ideal.ker_map_quotientMk_le_serreElementarySubgroup_sup`: `Γ₂(I) ≤ Eˢ(A, I) Γ₂(J)` when `A ⧸ J`
  has stable range one.
* `Ideal.serreElementarySubgroup_sup_ker_map_quotientMk`: `Eˢ(A, I) Γ₂(J) = Γ₂(I)` for
  `0 ≠ J ≤ I` in a commutative ring in which nonzero prime ideals are maximal.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527.
* H. Bass, J. Milnor and J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS 33 (1967), 59–137.
-/

public section

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup TauCeti

namespace Ideal

variable {A : Type*} [CommRing A] {I J : Ideal A}

/-- A matrix of `Γ₂(I)` whose first row is congruent to `(1, 0)` modulo `J` is a product of a
lower transvection with parameter in `I` and a matrix of `Γ₂(J)`. -/
private theorem mem_sup_of_row_zero {x : SpecialLinearGroup (Fin 2) A}
    (hx : x ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker)
    (h₀ : x 0 0 - 1 ∈ J) (h₁ : x 0 1 ∈ J) :
    x ∈ I.serreElementarySubgroup ⊔ (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker := by
  set e := transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (-x 1 0) with he
  have heI : e ∈ I.serreElementarySubgroup := transvection_one_zero_mem_serreElementarySubgroup
    (I.neg_mem (apply_mem_of_mem_ker_map_quotientMk hx one_ne_zero))
  have hex : e * x ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker := by
    rw [mem_ker_map_quotientMk_iff]
    have hdet := x.fin_two_mul_sub_mul_eq_one
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [he, Matrix.mul_apply, Fin.sum_univ_two] using h₀
    · simpa [he, Matrix.mul_apply, Fin.sum_univ_two] using h₁
    · convert J.mul_mem_left (-(x 1 0)) h₀ using 1
      simp [he, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · convert J.mul_mem_left (-(x 1 1)) h₀ using 1
      simp [he, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination hdet
  rw [← inv_mul_cancel_left e x]
  exact Subgroup.mul_mem_sup (Subgroup.inv_mem _ heI) hex

/-- **Descent to a deeper level.** If `A ⧸ J` has stable range one, then every matrix of the
principal congruence subgroup of level `I` is a product of a matrix of Serre's relative elementary
subgroup at level `I` and a matrix congruent to `1` modulo `J`. -/
theorem ker_map_quotientMk_le_serreElementarySubgroup_sup (hJ : HasStableRangeLE (A ⧸ J) 1) :
    (SpecialLinearGroup.map (n := Fin 2) (Ideal.Quotient.mk I)).ker ≤
      I.serreElementarySubgroup ⊔ (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker := by
  intro x hx
  have hb : x 0 1 ∈ I := apply_mem_of_mem_ker_map_quotientMk hx zero_ne_one
  have ha : x 0 0 - 1 ∈ I := apply_self_sub_one_mem_of_mem_ker_map_quotientMk hx 0
  -- the row `(a, b²)` is unimodular, so `a₁ = a + b² s` is invertible modulo `J` for some `s`
  have hcop : IsCoprime (x 0 0) (x 0 1 ^ 2) := (x.isCoprime_row 0).pow_right
  obtain ⟨p, q, hpq⟩ := hcop.map (Ideal.Quotient.mk J)
  obtain ⟨s', hs'⟩ := hasStableRangeLE_one_iff.1 hJ (Ideal.Quotient.mk J (x 0 0))
    (Ideal.Quotient.mk J (x 0 1 ^ 2)) p q (by rwa [mul_comm _ p, mul_comm _ q])
  obtain ⟨w', hw'⟩ := hs'.exists_right_inv
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s'
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w'
  set a₁ := x 0 0 + x 0 1 ^ 2 * s with ha₁
  have hw : a₁ * w - 1 ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, ← hw']
    simp [ha₁]
  have ha₁I : 1 - a₁ ∈ I := by
    have : 1 - a₁ = -(x 0 0 - 1) - x 0 1 * s * x 0 1 := by rw [ha₁]; ring
    rw [this]
    exact I.sub_mem (I.neg_mem ha) (I.mul_mem_left _ hb)
  -- column operations of level `I` make the first row congruent to `(a₁, 1 - a₁)` modulo `J`,
  -- which is the first row of a conjugate of a transvection of level `I`
  set e₁ := transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (x 0 1 * s) with he₁
  set e₂ := transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (w * (1 - a₁ - x 0 1)) with he₂
  set c := transvection (one_ne_zero : (1 : Fin 2) ≠ 0) (1 : A) with hc
  set z := c * transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (1 - a₁) * c⁻¹ with hz
  have he₁I : e₁ ∈ I.serreElementarySubgroup :=
    transvection_one_zero_mem_serreElementarySubgroup (I.mul_mem_right _ hb)
  have he₂I : e₂ ∈ I.serreElementarySubgroup :=
    transvection_zero_one_mem_serreElementarySubgroup (I.mul_mem_left _ (I.sub_mem ha₁I hb))
  have hzI : z ∈ I.serreElementarySubgroup :=
    I.normal_serreElementarySubgroup.conj_mem _
      (transvection_zero_one_mem_serreElementarySubgroup ha₁I) c
  have heI : e₁ * e₂ * z⁻¹ ∈ I.serreElementarySubgroup :=
    mul_mem (mul_mem he₁I he₂I) (inv_mem hzI)
  have hy : x * (e₁ * e₂ * z⁻¹) ∈
      I.serreElementarySubgroup ⊔ (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker := by
    refine mem_sup_of_row_zero (mul_mem hx (serreElementarySubgroup_le_ker_map heI)) ?_ ?_
    · convert J.mul_mem_left ((1 - a₁) * (1 - a₁ - x 0 1)) hw using 1
      simp [he₁, he₂, hz, hc, Matrix.mul_apply, Fin.sum_univ_two, transvection_inv, ha₁]
      ring
    · convert J.mul_mem_left (a₁ * (1 - a₁ - x 0 1)) hw using 1
      simp [he₁, he₂, hz, hc, Matrix.mul_apply, Fin.sum_univ_two, transvection_inv, ha₁]
      ring
  rw [← mul_inv_cancel_right x (e₁ * e₂ * z⁻¹)]
  exact mul_mem hy (inv_mem (Subgroup.mem_sup_left heI))

/-- **Surjectivity of the transition maps.** For nonzero ideals `J ≤ I` of a commutative ring
in which nonzero prime ideals are maximal, Serre's relative elementary subgroup at level `I` and the
principal congruence subgroup of level `J` generate the principal congruence subgroup of
level `I`. -/
theorem serreElementarySubgroup_sup_ker_map_quotientMk [Ring.DimensionLEOne A] (hJ : J ≠ ⊥)
    (hJI : J ≤ I) :
    I.serreElementarySubgroup ⊔ (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker =
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker := by
  have := J.krullDimLE_zero_quotient_of_ne_bot hJ
  exact le_antisymm (sup_le serreElementarySubgroup_le_ker_map (ker_map_quotientMk_mono hJI))
    (ker_map_quotientMk_le_serreElementarySubgroup_sup (hasStableRangeLE_one_of_krullDimLE_zero _))

end Ideal
