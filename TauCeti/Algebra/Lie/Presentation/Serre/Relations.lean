/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import TauCeti.Algebra.Lie.Basic

import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.Sl2.WeightString

/-!
# Serre commutator relations for generalized Cartan matrices

For a generalized Cartan matrix `A` and families `C`, `E`, `F` in a Lie algebra `L` over an
arbitrary commutative ring `K` satisfying `⁅C i, E j⁆ = Aᵢⱼ • E j`, `⁅E i, F i⁆ = C i`, and
`⁅E i, F j⁆ = 0` for `i ≠ j`, every `F k` commutes with each raising Serre element
`(ad (E i)) ^ (-Aᵢⱼ) ⁅E i, E j⁆` (`Matrix.IsGeneralizedCartan.lie_ad_pow_lie_eq_zero`). Neither
`⁅C i, F j⁆`, Serre's relations, nor `⁅C i, C j⁆ = 0` is assumed.

## References

* V. G. Kac, *Infinite-dimensional Lie algebras*, third edition, Cambridge University Press, 1990,
  §3.3.
-/

public section

open LieAlgebra TauCeti

namespace Matrix.IsGeneralizedCartan

/-- For a generalized Cartan matrix, every `F k` commutes with each raising Serre element
`(ad (E i)) ^ (-Aᵢⱼ) ⁅E i, E j⁆`, whenever `C`, `E`, and `F` satisfy `⁅C i, E j⁆ = Aᵢⱼ • E j`,
`⁅E i, F i⁆ = C i`, and `⁅E i, F j⁆ = 0` for `i ≠ j` over a commutative ring `K` (Kac, §3.3).
Neither `⁅C i, F j⁆`, Serre's relations, nor `⁅C i, C j⁆ = 0` is used. -/
theorem lie_ad_pow_lie_eq_zero {I K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    {A : Matrix I I ℤ} (hA : A.IsGeneralizedCartan) {C E F : I → L}
    (hCE : ∀ i j, ⁅C i, E j⁆ = A i j • E j)
    (hself : ∀ i, ⁅E i, F i⁆ = C i)
    (hne : ∀ i j, i ≠ j → ⁅E i, F j⁆ = 0) (i j k : I) :
    ⁅F k, (ad K L (E i) ^ (-A i j).toNat) ⁅E i, E j⁆⁆ = 0 := by
  obtain rfl | hij := eq_or_ne i j
  · simp
  have hFE (a b : I) (hab : a ≠ b) : ⁅F b, E a⁆ = 0 := by
    rw [← lie_skew, hne a b hab, neg_zero]
  rw [← ad_pow_succ_apply]
  obtain rfl | hki := eq_or_ne k i
  · have hF_pow := TauCeti.lie_f_pow_succ_toEnd_e (R := K) (M := L)
      (hself k) (by simpa [hA.diag k, two_smul] using hCE k k)
      (by simpa [← Int.cast_smul_eq_zsmul K] using hCE k j) (hFE j k hij.symm) (-A k j).toNat
    simp only [← ad_eq_toEnd] at hF_pow
    have hnat : ((-A k j).toNat : ℤ) = -A k j :=
      Int.toNat_of_nonneg (Int.neg_nonneg.mpr (hA.offDiag_nonpos k j hij))
    rw [hF_pow, ← Int.cast_natCast (R := K), hnat, Int.cast_neg, sub_self, mul_zero, zero_smul]
  rw [TauCeti.LieAlgebra.lie_ad_pow_of_lie_eq_zero (hFE i k hki.symm)]
  obtain rfl | hkj := eq_or_ne k j
  · rw [← lie_skew, hself, pow_succ, mul_apply_eq_comp, map_neg, ad_apply,
      lie_skew, hCE]
    rcases h_neg : (-A i k).toNat with _ | n
    · have hik : A i k = 0 := le_antisymm (hA.offDiag_nonpos i k hij) (by omega)
      simp [(hA.zero_comm i k).mp hik]
    · rw [map_zsmul, pow_succ, mul_apply_eq_comp, ad_apply, lie_self, map_zero, zsmul_zero]
  · rw [hFE j k hkj.symm, map_zero]

end Matrix.IsGeneralizedCartan
