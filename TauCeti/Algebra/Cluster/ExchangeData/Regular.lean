/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.CoefficientSystem.Normalized
public import TauCeti.Algebra.Cluster.ExchangeData.Numerator

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import TauCeti.Algebra.Cluster.ExchangePolynomial.Polynomial
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.Algebra.MonoidAlgebra.CosetBasis
import TauCeti.Algebra.Polynomial.Laurent.Regular

/-!
# Regular exchange numerators

For a nonzero exchange column, the polynomial in the divided-column monomial is regular
over any commutative ring, including rings with zero divisors. For a zero column the only
condition is regularity of the polynomial's scalar value at one. Over the group ring `ℤ[P]`
of a coefficient semifield, every exchange numerator is regular.
-/

public section

namespace TauCeti.ExchangeData

open _root_.AddMonoidAlgebra

section General

variable {𝕂 R I K : Type*} [CommMonoidWithZero 𝕂] [CommSemiring R] [Finite I]
  {row : K ↪ I} (c : CoefficientSystem 𝕂 R) (d : ExchangeData 𝕂 row)

private theorem exchangeNumerator_eq_monomial_mul_map_toLaurent (k : K) :
    d.exchangeNumerator c k =
      single ((d.polynomial k).degree • d.negExponent k) 1 *
        mapDomainRingHom R ((smulAddHom ℤ _).flip (d.posExponent k - d.negExponent k))
          ((d.polynomial k).map c.toScalar).toPolynomial.toLaurent := by
  let H := (d.polynomial k).map c.toScalar
  have hdeg : H.toPolynomial.natDegree < (d.polynomial k).degree + 1 :=
    H.natDegree_toPolynomial_le.trans_lt (by simp [H])
  rw [exchangeNumerator_eq_sum_single,
    Polynomial.as_sum_range' _ _ hdeg, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' : l ≤ (d.polynomial k).degree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
    mapDomainRingHom_apply, mapDomain_single, ExchangePolynomial.coeff_toPolynomial,
    H, ExchangePolynomial.coeff_map, single_mul_single, one_mul, AddMonoidHom.flip_apply,
    smulAddHom_apply, zsmul_sub, natCast_zsmul]
  congr 1
  rw [sub_nsmul _ hl']
  abel

/-- Every nonzero exchange column has a regular numerator over a commutative ring. -/
theorem isRegular_exchangeNumerator_of_matrix_ne_zero {S : Type*} [CommRing S]
    (c : CoefficientSystem 𝕂 S) {k : K} {i : I} (hi : d.exchange.matrix i k ≠ 0) :
    IsRegular (d.exchangeNumerator c k) := by
  have hi' : i ≠ row k := fun he ↦ hi (he ▸ d.exchange.matrix_row_self k)
  have hβ : d.posExponent k - d.negExponent k ≠ 0 := by
    intro hz
    have h := DFunLike.congr_fun hz (⟨i, hi'⟩ : {j : I // j ≠ row k})
    apply hi
    apply (d.dividedColumn_eq_zero_iff k i).mp
    simpa [posPart_sub_negPart] using h
  have hinj : Function.Injective ((smulAddHom ℤ _).flip
      (d.posExponent k - d.negExponent k)) := by
    intro m n hm
    apply sub_eq_zero.mp
    apply (smul_eq_zero_iff_left hβ).mp
    rw [sub_smul]
    exact sub_eq_zero.mpr hm
  rw [exchangeNumerator_eq_monomial_mul_map_toLaurent]
  apply IsRegular.mul
  · apply IsUnit.isRegular
    exact ⟨(of S _).toHomUnits (Multiplicative.ofAdd
      ((d.polynomial k).degree • d.negExponent k)), rfl⟩
  · apply (_root_.AddMonoidAlgebra.isRegular_mapDomainRingHom_iff _ hinj).mpr
    apply LaurentPolynomial.isRegular_toLaurent_of_isUnit_leadingCoeff
    rw [ExchangePolynomial.leadingCoeff_toPolynomial]
    exact ((d.polynomial k).map c.toScalar).isUnit_coeff_degree

/-- On a zero exchange column, numerator regularity is the regularity of the scalar value. -/
theorem isRegular_exchangeNumerator_iff_of_column_eq_zero {k : K}
    (h0 : ∀ i, d.exchange.matrix i k = 0) :
    IsRegular (d.exchangeNumerator c k) ↔ IsRegular (d.valueAtOne c k) := by
  rw [exchangeNumerator_of_column_eq_zero c d h0]
  exact TauCeti.AddMonoidAlgebra.isRegular_single_zero_iff

end General

section CoefficientSemifield

variable {P I K : Type*} [CoefficientSemifield P] [Finite I] {row : K ↪ I}

/-- Over the group ring `ℤ[P]` of a coefficient semifield `P`, every exchange numerator is
regular. -/
theorem isRegular_exchangeNumerator_ofCoefficientSemifield
    (d : ExchangeData (WithZero P) row) (k : K) :
    IsRegular (d.exchangeNumerator
      (CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits) k) := by
  let c := CoefficientSystem.ofCoefficientSemifield (MonoidAlgebra.of ℤ P).toHomUnits
  by_cases h0 : ∀ i, d.exchange.matrix i k = 0
  · rw [d.isRegular_exchangeNumerator_iff_of_column_eq_zero c h0, isRegular_iff_ne_zero]
    intro hval
    let ε : MonoidAlgebra ℤ P →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ P (1 : P →* ℤ)
    have hnonneg : ∀ x : WithZero P, 0 ≤ ε (c.toScalar x) := by
      intro x
      induction x using WithZero.recZeroCoe with
      | zero => simp
      | coe p => simp [c, CoefficientSystem.ofCoefficientSemifield, ε]
    obtain ⟨p₀, hp₀⟩ := WithZero.ne_zero_iff_exists.mp (d.polynomial k).isUnit_coeff_zero.ne_zero
    have hpos : (1 : ℤ) ≤ ε (d.valueAtOne c k) := by
      rw [d.valueAtOne_def, map_sum]
      have h0_mem : 0 ∈ Finset.range ((d.polynomial k).degree + 1) :=
        Finset.mem_range.mpr (Nat.succ_pos _)
      calc
        (1 : ℤ) = ε (c.toScalar ((d.polynomial k).coeff 0)) := by
          simp [← hp₀, c, CoefficientSystem.ofCoefficientSemifield, ε]
        _ ≤ ∑ l ∈ Finset.range ((d.polynomial k).degree + 1),
            ε (c.toScalar ((d.polynomial k).coeff l)) :=
          Finset.single_le_sum (fun l _ ↦ hnonneg _) h0_mem
    rw [hval, map_zero] at hpos
    omega
  · obtain ⟨i, hi⟩ := not_forall.mp h0
    exact d.isRegular_exchangeNumerator_of_matrix_ne_zero c hi

end CoefficientSemifield

end TauCeti.ExchangeData
