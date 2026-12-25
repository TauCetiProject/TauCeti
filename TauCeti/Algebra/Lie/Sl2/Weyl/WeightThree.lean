/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.Algebra.Lie.Sl2.Weyl.ExtremeVector

/-!
# Weyl normalization on a four-element root string

For a lowest-weight vector of weight minus three, the pinned Weyl automorphism sends it to
one sixth of its third raising bracket. A highest-weight vector of weight three is sent to
minus one sixth of its third lowering bracket. This fixes the parameter normalizations of
both root signs at a triple bond, rather than merely identifying the reflected weights.
The corresponding conjugation identities apply to nilpotent operators in any rational
associative algebra.

These are the cases `n = 3` of `IsSl2Triple.weylAut_apply_of_weight_neg_nat` and
`IsSl2Triple.weylAut_apply_of_weight_nat`. The four string vectors need not be independent or
nonzero.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, §3.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§7 and 25.2.
-/

public section

open LieAlgebra

namespace IsSl2Triple

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]
  {h e f : L}

/-- On a lowest-weight vector of weight minus three, the pinned Weyl automorphism is one sixth
of the third raising bracket. -/
theorem weylAut_apply_of_weight_neg_three (t : IsSl2Triple h e f)
    (he : IsNilpotent (ad K L e)) (hf : IsNilpotent (ad K L f)) {y : L}
    (hyh : ⁅h, y⁆ = (-3 : ℚ) • y) (hyf : ⁅f, y⁆ = 0) :
    TauCeti.weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero y =
      (6⁻¹ : ℚ) • ⁅e, ⁅e, ⁅e, y⁆⁆⁆ := by
  rw [t.weylAut_apply_of_weight_neg_nat (n := 3) _ _
    (by rw [hyh, neg_smul, ofNat_smul_eq_nsmul ℚ 3 y]) hyf]
  simp [pow_succ', mul_apply_eq_comp, Nat.factorial]

/-- On a highest-weight vector of weight three, the pinned Weyl automorphism is minus
one sixth of its third lowering bracket. The sign is opposite to the lowest-weight formula. -/
theorem weylAut_apply_of_weight_three (t : IsSl2Triple h e f)
    (he : IsNilpotent (ad K L e)) (hf : IsNilpotent (ad K L f)) {y : L}
    (hyh : ⁅h, y⁆ = (3 : ℚ) • y) (hye : ⁅e, y⁆ = 0) :
    TauCeti.weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero y =
      -(6⁻¹ : ℚ) • ⁅f, ⁅f, ⁅f, y⁆⁆⁆ := by
  rw [t.weylAut_apply_of_weight_nat (n := 3) _ _
    (by rw [hyh, ofNat_smul_eq_nsmul ℚ 3 y]) hye]
  simp [pow_succ', mul_apply_eq_comp, Nat.factorial]

section Associative

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℚ A] {H E F : A}

/-- Conjugation by the pinned Weyl unit sends a lowest-weight minus-three operator to one sixth
of its third raising bracket. The division takes place in the rational algebra. -/
theorem weylUnit_conj_of_weight_neg_three (t : IsSl2Triple H E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F) {y : A}
    (hyh : ⁅H, y⁆ = (-3 : ℚ) • y) (hyf : ⁅F, y⁆ = 0) :
    ((TauCeti.weylUnit hE hF : Aˣ) : A) * y *
        (((TauCeti.weylUnit hE hF)⁻¹ : Aˣ) : A) =
      (6⁻¹ : ℚ) • ⁅E, ⁅E, ⁅E, y⁆⁆⁆ := by
  rw [← TauCeti.weylAut_apply_eq_weylUnit_conj (K := ℚ) t hE hF]
  exact t.weylAut_apply_of_weight_neg_three (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hE)
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hF) hyh hyf

/-- Conjugation by the pinned Weyl unit sends a highest-weight three operator to minus
one sixth of its third lowering bracket. Division takes place only in the rational algebra. -/
theorem weylUnit_conj_of_weight_three (t : IsSl2Triple H E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F) {y : A}
    (hyh : ⁅H, y⁆ = (3 : ℚ) • y) (hye : ⁅E, y⁆ = 0) :
    ((TauCeti.weylUnit hE hF : Aˣ) : A) * y *
        (((TauCeti.weylUnit hE hF)⁻¹ : Aˣ) : A) =
      -(6⁻¹ : ℚ) • ⁅F, ⁅F, ⁅F, y⁆⁆⁆ := by
  rw [← TauCeti.weylAut_apply_eq_weylUnit_conj (K := ℚ) t hE hF]
  exact t.weylAut_apply_of_weight_three (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hE)
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hF) hyh hye

end Associative

end IsSl2Triple
