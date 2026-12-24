/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism
import TauCeti.Algebra.Lie.Sl2.Weyl.ExtremeVector

/-!
# The Weyl automorphism on a two-dimensional root string

For an `sl₂` triple, a lowest-weight vector of weight minus one is sent to its raising bracket by
the pinned Weyl automorphism. Dually, conjugation by the Weyl unit sends a highest-weight element of
weight one to its negated lowering bracket. These are the cases `n = 1` of
`IsSl2Triple.weylAut_apply_of_weight_neg_nat` and `IsSl2Triple.weylAut_apply_of_weight_nat`.
These formulas determine parameter signs when transporting root subgroups across a single bond.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, §3.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §7.
-/

public section

namespace IsSl2Triple

open TauCeti LieAlgebra

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]
  {h e f : L}

/-- The pinned Weyl automorphism sends a lowest-weight vector of weight minus one to its
raising bracket. -/
theorem weylAut_apply_of_lie_h_eq_neg (t : IsSl2Triple h e f)
    (he : IsNilpotent (ad K L e)) (hf : IsNilpotent (ad K L f)) {y : L}
    (hhy : ⁅h, y⁆ = -y) (hfy : ⁅f, y⁆ = 0) :
    weylAut t he.exists_pow_apply_eq_zero hf.exists_pow_apply_eq_zero y = ⁅e, y⁆ := by
  rw [t.weylAut_apply_of_weight_neg_nat (n := 1) _ _ (by rw [hhy, one_smul]) hfy]
  simp

section Associative

variable {A : Type*} [Ring A] [Algebra ℚ A] {H E F Y : A}

-- Conjugation and the Lie bracket use the same associative algebra structure.
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Conjugation by the pinned Weyl unit sends a lowest-weight element of weight minus one
to its raising commutator. -/
theorem weylUnit_conj_of_lie_h_eq_neg (t : IsSl2Triple H E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (hHY : ⁅H, Y⁆ = -Y) (hFY : ⁅F, Y⁆ = 0) :
    (weylUnit hE hF : A) * Y * (((weylUnit hE hF)⁻¹ : Aˣ) : A) = ⁅E, Y⁆ := by
  rw [← weylAut_apply_eq_weylUnit_conj (K := ℚ) t hE hF]
  exact t.weylAut_apply_of_lie_h_eq_neg (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hE)
    (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℚ) hF) hHY hFY

/-- Conjugation by the pinned Weyl unit sends a highest-weight element of weight one to
the negative of its lowering commutator. -/
theorem _root_.IsSl2Triple.weylUnit_conj_of_lie_h_eq_self (t : IsSl2Triple H E F)
    (hE : IsNilpotent E) (hF : IsNilpotent F)
    (hHY : ⁅H, Y⁆ = Y) (hEY : ⁅E, Y⁆ = 0) :
    (weylUnit hE hF : A) * Y * (((weylUnit hE hF)⁻¹ : Aˣ) : A) = -⁅F, Y⁆ := by
  rw [← weylAut_apply_eq_weylUnit_conj (K := ℚ) t hE hF,
    t.weylAut_apply_of_weight_nat (n := 1) _ _ (by rw [hHY, one_smul]) hEY]
  simp

end Associative

end IsSl2Triple
