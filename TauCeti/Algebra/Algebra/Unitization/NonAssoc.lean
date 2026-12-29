/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# Unitization without associativity

Unitization preserves commutativity and compatibility of the scalar action with left
and right multiplication. For formally real factors, a nonunital nonassociative semiring of
scalars and a scalar action with zero suffice for formal reality of the unitization.
Indeed, if a sum of squares vanishes, its scalar component forces each summand to
come from the original algebra.
-/

public section

namespace Unitization

variable {R A : Type*}

/-- Commutative multiplication stays commutative upon adjoining a unit. -/
instance instNonAssocCommSemiring [CommSemiring R] [NonUnitalNonAssocCommSemiring A]
    [Module R A] : NonAssocCommSemiring (Unitization R A) where
  mul_comm x y := by
    apply Unitization.ext
    · simp only [fst_mul, mul_comm]
    · simp only [snd_mul, add_comm (x.fst • y.snd), mul_comm x.snd]

/-- Adjoining a unit to a commutative nonassociative ring over a commutative ring. -/
instance instNonAssocCommRing [CommRing R] [NonUnitalNonAssocCommRing A] [Module R A] :
    NonAssocCommRing (Unitization R A) where

/-- A distributive action of a commutative semigroup that commutes with left multiplication
on the original algebra also commutes with left multiplication on the unitization. -/
instance instSMulCommClassMul [CommSemigroup R] [AddZeroClass A] [Mul A] [DistribSMul R A]
    [IsScalarTower R R A] [SMulCommClass R A A] :
    SMulCommClass R (Unitization R A) (Unitization R A) where
  smul_comm r x y := by
    simp only [smul_eq_mul]
    apply Unitization.ext
    · simp only [fst_smul, fst_mul, smul_eq_mul, mul_left_comm r]
    · simp only [snd_smul, snd_mul, fst_smul, smul_add, ← smul_assoc, smul_eq_mul,
        mul_smul_comm, mul_comm r x.fst]

/-- A distributive action of a commutative semigroup that commutes with right multiplication
on the original algebra also commutes with right multiplication on the unitization. -/
instance (priority := low) instIsScalarTowerMul [CommSemigroup R] [AddZeroClass A] [Mul A]
    [DistribSMul R A] [IsScalarTower R R A] [IsScalarTower R A A] :
    IsScalarTower R (Unitization R A) (Unitization R A) where
  smul_assoc r x y := by
    simp only [smul_eq_mul]
    apply Unitization.ext
    · simp only [fst_smul, fst_mul, smul_eq_mul, mul_assoc]
    · simp only [snd_smul, snd_mul, fst_smul, smul_add, ← smul_assoc, smul_eq_mul,
        smul_mul_assoc, mul_comm r y.fst]

/-- If both factors are formally real and the scalar action preserves zero in both
arguments, the unitization is formally real. No distributivity on `A` is required. -/
instance instIsFormallyReal [NonUnitalNonAssocSemiring R]
    [AddCommMonoid A] [Mul A] [SMulWithZero R A] [IsFormallyReal R] [IsFormallyReal A] :
    IsFormallyReal (Unitization R A) where
  not_isSumNonzeroSq_zero h := by
    have split_sq {x : Unitization R A} (hx : x ≠ 0) :
        IsSumNonzeroSq (x * x).fst ∨ (x * x).fst = 0 ∧ IsSumNonzeroSq (x * x).snd := by
      by_cases hf : x.fst = 0
      · have hs : x.snd ≠ 0 := fun hs ↦ hx (Unitization.ext
          (hf.trans fst_zero.symm) (hs.trans snd_zero.symm))
        right
        simp only [fst_mul, snd_mul, hf, zero_smul, zero_add, mul_zero, true_and]
        exact .sq hs
      · rw [fst_mul]
        exact .inl (.sq hf)
    suffices ∀ s : Unitization R A, IsSumNonzeroSq s →
        IsSumNonzeroSq s.fst ∨ s.fst = 0 ∧ IsSumNonzeroSq s.snd by
      have h0 := this 0 h
      rw [fst_zero, snd_zero] at h0
      rcases h0 with hf | ⟨-, hs⟩
      · exact IsFormallyReal.not_isSumNonzeroSq_zero hf
      · exact IsFormallyReal.not_isSumNonzeroSq_zero hs
    intro s hs
    induction hs with
    | sq hx => exact split_sq hx
    | sq_add hx _ ih =>
      rw [fst_add, snd_add]
      rcases split_sq hx with hf | ⟨hf, ha⟩ <;> rcases ih with hg | ⟨hg, hb⟩
      · exact .inl (hf.add hg)
      · exact .inl (by rwa [hg, add_zero])
      · exact .inl (by rwa [hf, zero_add])
      · exact .inr ⟨by rw [hf, hg, add_zero], ha.add hb⟩

end Unitization
