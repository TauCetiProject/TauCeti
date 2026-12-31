/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Adele.DivisorLattice

/-!
# Divisor lattices in the adeles of the projective line

Let `𝔸` be the adele ring of the rational function field `k(t)`. The lattice `A(-∞)` of integral
adeles vanishing at infinity satisfies `A(-∞) + k(t) = 𝔸`, while `A(-2∞) + k(t)` has codimension
one in `𝔸`, in accordance with `i(D) = ℓ(-2∞ - D)`. The last example shows that the index of
divisor lattices weights a place by its degree.
-/

public section

namespace TauCeti.DivisorLatticeExamples

open AlgebraicGeometry AdeleRing

/-- `dim_k (𝔸 / (A(n∞) + k(t))) = max 0 (-n - 1)`. -/
theorem finrank_quotient_divisorLattice_zsmul_ofPoint_infty_sup_principalAdeles
    (k : Type*) [Field k] (n : ℤ) :
    Module.finrank k (AdeleRing k (RatFunc k) ⧸
      (divisorLattice (n • WeilDivisor.ofPoint (Place.infty k)) ⊔
        principalAdeles (IsFunctionField.ratFunc k))) = (-n - 1).toNat := by
  have h := finrank_quotient_divisorLattice_sup_principalAdeles (IsFunctionField.ratFunc k)
    inferInstance (n • WeilDivisor.ofPoint (Place.infty k))
  simp only [Divisor.indexOfSpecialty_def, Divisor.dim_zsmul_ofPoint_infty, genus_ratFunc,
    Divisor.degree_zsmul, Divisor.degree_ofPoint, Place.degree_infty] at h
  omega

/-- `A(-∞) + k(t)` is the whole adele ring. -/
example (k : Type*) [Field k] :
    divisorLattice ((-1 : ℤ) • WeilDivisor.ofPoint (Place.infty k)) ⊔
      principalAdeles (IsFunctionField.ratFunc k) = ⊤ := by
  have := finiteDimensional_quotient_divisorLattice_sup_principalAdeles
    (IsFunctionField.ratFunc k) ((-1 : ℤ) • WeilDivisor.ofPoint (Place.infty k))
  refine Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff (R := k).mp ?_)
  simp [finrank_quotient_divisorLattice_zsmul_ofPoint_infty_sup_principalAdeles]

/-- `A(-2∞) + k(t)` has codimension one. -/
example (k : Type*) [Field k] :
    Module.finrank k (AdeleRing k (RatFunc k) ⧸
      (divisorLattice ((-2 : ℤ) • WeilDivisor.ofPoint (Place.infty k)) ⊔
        principalAdeles (IsFunctionField.ratFunc k))) = 1 := by
  simp [finrank_quotient_divisorLattice_zsmul_ofPoint_infty_sup_principalAdeles]

/-- At a place `P` of degree two of a function field over `k`, the index of `A(0)` in `A(P)` is
`|k| ^ 2`, not `|k|`. -/
example {k F : Type*} [Field k] [Field F] [Algebra k F] (hF : IsFunctionField k F) (P : Place k F)
    (hP : P.degree = 2) :
    (divisorLattice (0 : Divisor k F)).toAddSubgroup.relIndex
      (divisorLattice (WeilDivisor.ofPoint P)).toAddSubgroup = Nat.card k ^ 2 := by
  simp [relIndex_divisorLattice hF (WeilDivisor.ofPoint_nonneg P), hP]

end TauCeti.DivisorLatticeExamples
