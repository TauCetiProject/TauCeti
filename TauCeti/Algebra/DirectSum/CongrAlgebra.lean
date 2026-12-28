/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.Algebra.Equiv

/-!
# Algebra equivalences from isomorphisms in each degree

A family of linear equivalences between graded algebras that respects
products of homogeneous elements assembles to an algebra equivalence
on the direct sums. No hypothesis on the unit is necessary, since
the underlying linear map is bijective. This applies to comparison
isomorphisms on cohomology with a compatible cup product.
-/

public noncomputable section

open scoped DirectSum

namespace DirectSum

variable {ι R : Type*} [AddMonoid ι] [DecidableEq ι] [CommSemiring R]
  {A B : ι → Type*} [∀ i, AddCommMonoid (A i)] [∀ i, AddCommMonoid (B i)]
  [∀ i, Module R (A i)] [∀ i, Module R (B i)]
  [GSemiring A] [GSemiring B]
  (e : ∀ i, A i ≃ₗ[R] B i)
  (hm : ∀ i j (x : A i) (y : A j),
    e (i + j) (GradedMonoid.GMul.mul x y) = GradedMonoid.GMul.mul (e i x) (e j y))

include hm in
theorem congrLinearEquiv_mul (x y : ⨁ i, A i) :
    congrLinearEquiv e (x * y) = congrLinearEquiv e x * congrLinearEquiv e y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add b c hb hc => rw [mul_add, map_add, hb, hc, map_add, mul_add]
    | of j b =>
      simp only [of_mul_of, coe_congrLinearEquiv, lmap_of, LinearEquiv.coe_toLinearMap, hm]

/-- A degreewise multiplicative linear equivalence gives an algebra equivalence. -/
@[expose] def congrAlgEquiv : (⨁ i, A i) ≃ₐ[R] ⨁ i, B i :=
  AlgEquiv.ofLinearEquiv (congrLinearEquiv e) (congrLinearEquiv_mul e hm)

theorem congrAlgEquiv_toLinearEquiv :
    (congrAlgEquiv e hm).toLinearEquiv = congrLinearEquiv e := rfl

@[simp] theorem congrAlgEquiv_of (i : ι) (a : A i) :
    congrAlgEquiv e hm (of A i a) = of B i (e i a) :=
  lmap_of (fun j ↦ (e j).toLinearMap) i a

@[simp] theorem congrAlgEquiv_symm_of (i : ι) (b : B i) :
    (congrAlgEquiv e hm).symm (of B i b) = of A i ((e i).symm b) := by
  apply (congrAlgEquiv e hm).injective
  simp

include hm in
omit [DecidableEq ι] in
/-- Multiplicativity on homogeneous elements forces preservation of the unit. -/
theorem congrLinearEquiv_gOne :
    e 0 (GradedMonoid.GOne.one (A := A)) = GradedMonoid.GOne.one (A := B) := by
  classical
  apply of_injective (β := B) 0
  rw [← congrAlgEquiv_of e hm]
  exact map_one (congrAlgEquiv e hm)

end DirectSum
