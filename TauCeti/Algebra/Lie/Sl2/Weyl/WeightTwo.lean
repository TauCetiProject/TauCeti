/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.Algebra.Lie.Sl2.Weyl.ExtremeVector

/-!
# Weyl reflection on a three-element root string

For an `sl₂` triple, the pinned Weyl automorphism carries a lowest-weight vector of weight
minus two to its second raising bracket divided by two. A highest-weight vector of weight
two is sent to its second lowering bracket divided by two. This fixes the normalization of
both signs of the reflected root vector at a double bond, rather than only identifying its
weight space. The associative forms express these actions as conjugation by the pinned Weyl unit.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, §3.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §7.

The formulas are the cases `n = 2` of `IsSl2Triple.weylAut_apply_of_weight_neg_nat` and
`IsSl2Triple.weylAut_apply_of_weight_nat`, in the pinned Weyl convention of
`TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism`.
-/

public section

namespace IsSl2Triple

open TauCeti LieAlgebra

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]
  {h e f y : L}

/-- On a lowest-weight vector of weight minus two, the pinned Weyl automorphism is the divided
second raising bracket. -/
theorem weylAut_apply_of_lie_eq_neg_two_smul (t : IsSl2Triple h e f)
    (he : IsNilpotent (ad K L e)) (hf : IsNilpotent (ad K L f))
    (hhy : ⁅h, y⁆ = (-2 : ℚ) • y) (hfy : ⁅f, y⁆ = 0) :
    weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero y =
      (2⁻¹ : ℚ) • ⁅e, ⁅e, y⁆⁆ := by
  rw [t.weylAut_apply_of_weight_neg_nat (n := 2) _ _
    (by rw [hhy, neg_smul, ofNat_smul_eq_nsmul ℚ 2 y]) hfy]
  simp [pow_succ', mul_apply_eq_comp]

/-- On a highest-weight vector of weight two, the pinned Weyl automorphism is the
second lowering bracket divided by two. -/
theorem weylAut_apply_of_lie_eq_two_smul (t : IsSl2Triple h e f)
    (he : IsNilpotent (ad K L e)) (hf : IsNilpotent (ad K L f))
    (hhy : ⁅h, y⁆ = (2 : ℚ) • y) (hey : ⁅e, y⁆ = 0) :
    weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero y =
      (2⁻¹ : ℚ) • ⁅f, ⁅f, y⁆⁆ := by
  rw [t.weylAut_apply_of_weight_nat (n := 2) _ _
    (by rw [hhy, ofNat_smul_eq_nsmul ℚ 2 y]) hey]
  simp [pow_succ', mul_apply_eq_comp]

section Associative

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℚ A] {H E F Y : A}

/-- The pinned Weyl unit conjugates a lowest-weight vector of weight minus two to its
divided second raising bracket. -/
theorem weylUnit_conj_of_lie_eq_neg_two_smul (t : IsSl2Triple H E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (hHY : ⁅H, Y⁆ = (-2 : ℚ) • Y) (hFY : ⁅F, Y⁆ = 0) :
    (weylUnit hE hF : A) * Y * ↑(weylUnit hE hF)⁻¹ =
      (2⁻¹ : ℚ) • ⁅E, ⁅E, Y⁆⁆ := by
  rw [← weylAut_apply_eq_weylUnit_conj (K := ℚ) t hE hF]
  exact t.weylAut_apply_of_lie_eq_neg_two_smul (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hE)
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hF) hHY hFY

/-- The pinned Weyl unit conjugates a highest-weight vector of weight two to its
second lowering bracket divided by two. -/
theorem weylUnit_conj_of_lie_eq_two_smul (t : IsSl2Triple H E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (hHY : ⁅H, Y⁆ = (2 : ℚ) • Y) (hEY : ⁅E, Y⁆ = 0) :
    (weylUnit hE hF : A) * Y * ↑(weylUnit hE hF)⁻¹ =
      (2⁻¹ : ℚ) • ⁅F, ⁅F, Y⁆⁆ := by
  rw [← weylAut_apply_eq_weylUnit_conj (K := ℚ) t hE hF]
  exact t.weylAut_apply_of_lie_eq_two_smul (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hE)
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hF) hHY hEY

end Associative

end IsSl2Triple
