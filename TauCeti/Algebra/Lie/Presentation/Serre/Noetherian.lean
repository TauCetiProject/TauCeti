/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.Algebra.Lie.Sl2.WeightString

/-!
# The Serre relations in a Noetherian Lie algebra

Let `C` be an integer matrix with diagonal entries `2`, and let `Hᵢ`, `Eᵢ`, `Fᵢ` be elements of a
torsion-free Noetherian Lie algebra over a domain of characteristic zero with `[Hᵢ, Hⱼ] = 0`,
`[Eᵢ, Fⱼ] = δᵢⱼ Hᵢ`, `[Hᵢ, Eⱼ] = Cᵢⱼ Eⱼ` and `[Hᵢ, Fⱼ] = -Cᵢⱼ Fⱼ`. Then the higher Serre relations
`(ad Eᵢ)^(1 - Cᵢⱼ) Eⱼ = 0` and `(ad Fᵢ)^(1 - Cᵢⱼ) Fⱼ = 0`, `i ≠ j`, hold. Indeed, `Eⱼ` is a
lowest-weight vector of weight `Cᵢⱼ` for the adjoint action of the `sl₂` spanned by `Eᵢ`, `Hᵢ` and
`Fᵢ`.

This applies to operators on a finite-dimensional vector space, where the higher relations are the
hard ones to check.

## Main results

* `TauCeti.IsSerreSystem.of_isNoetherian`: the higher relations follow from the others.

## References

* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Springer, 1972, §18.1.
-/

public section

namespace TauCeti

variable {ι K L : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [Module.IsTorsionFree K L] [IsNoetherian K L] {C : Matrix ι ι ℤ} {H E F : ι → L}

include K in
omit [IsNoetherian K L] in
/-- The elements `Hᵢ`, `Eᵢ`, `Fᵢ` form an `sl₂`-triple unless `Eᵢ = Fᵢ = 0`. -/
private theorem isSl2Triple_or_eq_zero (hC : ∀ i, C i i = 2) (hEF : ∀ i, ⁅E i, F i⁆ = H i)
    (hHE : ∀ i j, ⁅H i, E j⁆ = C i j • E j) (hHF : ∀ i j, ⁅H i, F j⁆ = -(C i j • F j)) (i : ι) :
    IsSl2Triple (H i) (E i) (F i) ∨ E i = 0 ∧ F i = 0 := by
  have hE := hHE i i
  have hF := hHF i i
  rw [hC, ofNat_zsmul] at hE hF
  by_cases h : H i = 0
  · have := Module.IsTorsionFree.trans_faithfulSMul ℕ K L
    rw [h, zero_lie] at hE hF
    exact .inr ⟨(smul_eq_zero.1 hE.symm).resolve_left two_ne_zero,
      (smul_eq_zero.1 (neg_eq_zero.1 hF.symm)).resolve_left two_ne_zero⟩
  · exact .inl ⟨h, hEF i, hE, hF⟩

/-- **In a finite-dimensional Lie algebra over a field of characteristic zero the higher Serre
relations follow from the other ones.** More generally, the Lie algebra may be torsion-free and
Noetherian over a domain of characteristic zero. -/
theorem IsSerreSystem.of_isNoetherian (hC : ∀ i, C i i = 2) (hHH : ∀ i j, ⁅H i, H j⁆ = 0)
    (hEF : ∀ i, ⁅E i, F i⁆ = H i) (hEF' : ∀ i j, i ≠ j → ⁅E i, F j⁆ = 0)
    (hHE : ∀ i j, ⁅H i, E j⁆ = C i j • E j) (hHF : ∀ i j, ⁅H i, F j⁆ = -(C i j • F j)) :
    IsSerreSystem K C H E F where
  lie_H_H := hHH
  lie_E_F_self := hEF
  lie_E_F_of_ne := hEF'
  lie_H_E := hHE
  lie_H_F := hHF
  ad_pow_lie_E_E i j := by
    obtain rfl | hij := eq_or_ne i j
    · rw [lie_self, map_zero]
    obtain h | h := isSl2Triple_or_eq_zero (K := K) hC hEF hHE hHF i
    · refine ad_pow_lie_eq_zero_of_isSl2Triple_of_lie_h_eq_smul_of_lie_f_eq_zero h ?_ ?_
      · rw [hHE, Int.cast_smul_eq_zsmul]
      · rw [← lie_skew, hEF' j i hij.symm, neg_zero]
    · rw [h.1, zero_lie, map_zero]
  ad_pow_lie_F_F i j := by
    obtain rfl | hij := eq_or_ne i j
    · rw [lie_self, map_zero]
    obtain h | h := isSl2Triple_or_eq_zero (K := K) hC hEF hHE hHF i
    · refine ad_pow_lie_eq_zero_of_isSl2Triple_of_lie_h_eq_smul_of_lie_f_eq_zero h.symm ?_
        (hEF' i j hij)
      rw [neg_lie, hHF, neg_neg, Int.cast_smul_eq_zsmul]
    · rw [h.2, zero_lie, map_zero]

end TauCeti
