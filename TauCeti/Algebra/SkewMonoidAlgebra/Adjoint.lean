/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingInvo
public import TauCeti.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Ring.Opposite

/-!
# Formal adjoint involution on skew monoid algebras

For a commutative semiring `R` with an action of a group `G`, the formal adjoint is the
ring anti-automorphism of `SkewMonoidAlgebra R G` that fixes `R` and sends each group
generator `g` to `g⁻¹`. On monomials it sends `a g` to `(g⁻¹ • a) g⁻¹`, and on
coefficients it sends `P` to `g ↦ g • P.coeff g⁻¹`.

It is involutive, packaged as a `RingInvo`, and underlies the dual presentation of
cyclic difference modules and the adjoint descent used to prove presentation independence
of Newton polygons.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §2.2.1.
-/

public noncomputable section

namespace SkewMonoidAlgebra

variable {G : Type*} [Group G]

private def adjointCoeffHom (R : Type*) [CommSemiring R] [MulSemiringAction G R] :
    R →+* (SkewMonoidAlgebra R G)ᵐᵒᵖ :=
  (singleOneRingHom (k := R) (G := G)).op.comp (RingEquiv.toOpposite R).toRingHom

private def adjointGroupHom (R : Type*) [CommSemiring R] [MulSemiringAction G R] :
    G →* (SkewMonoidAlgebra R G)ᵐᵒᵖ where
  toFun x := MulOpposite.op (single x⁻¹ 1)
  map_one' := by rw [inv_one, ← one_def, MulOpposite.op_one]
  map_mul' x y := by
    rw [← MulOpposite.op_mul, single_mul_single, mul_inv_rev, smul_one, mul_one]

private theorem adjoint_comm (R : Type*) [CommSemiring R] [MulSemiringAction G R]
    {x : R} {y : G} :
    adjointCoeffHom R (y • x) * adjointGroupHom R y =
      adjointGroupHom R y * adjointCoeffHom R x := by
  apply MulOpposite.unop_injective
  have hf : ∀ r : R, (adjointCoeffHom R r).unop = single (1 : G) r := fun _ ↦ rfl
  rw [MulOpposite.unop_mul, MulOpposite.unop_mul, hf, hf]
  simp [adjointGroupHom, single_mul_single]

/-- The formal adjoint anti-homomorphism of `SkewMonoidAlgebra R G`, fixing `R` and sending
each `g ∈ G` to `g⁻¹`. -/
private def adjointHom (R : Type*) [CommSemiring R] [MulSemiringAction G R] :
    SkewMonoidAlgebra R G →+* (SkewMonoidAlgebra R G)ᵐᵒᵖ :=
  liftNCRingHom (adjointCoeffHom R) (adjointGroupHom R) (adjoint_comm R)

private theorem adjointHom_single (R : Type*) [CommSemiring R] [MulSemiringAction G R]
    (h : G) (a : R) :
    (adjointHom R (single h a)).unop = single h⁻¹ (h⁻¹ • a) := by
  rw [adjointHom, liftNCRingHom_single]
  simp [adjointCoeffHom, adjointGroupHom, singleOneRingHom, single_mul_single]

/-- The formal adjoint involution on `SkewMonoidAlgebra R G`, fixing `R` and sending each
group element `g` to `g⁻¹`. -/
def adjoint (R : Type*) [CommSemiring R] [MulSemiringAction G R] :
    RingInvo (SkewMonoidAlgebra R G) :=
  RingInvo.mk' (adjointHom R) fun P ↦ by
    induction P using induction_on with
    | zero => simp
    | single h a =>
      simp [adjointHom_single]
    | add P Q hP hQ =>
      simp [hP, hQ]

/-- The formal adjoint sends a monomial `a * g` to `(g⁻¹ • a) * g⁻¹`. -/
@[simp]
theorem adjoint_single_unop (R : Type*) [CommSemiring R] [MulSemiringAction G R]
    (g : G) (a : R) :
    (adjoint R (single g a)).unop = single g⁻¹ (g⁻¹ • a) :=
  adjointHom_single R g a

/-- The `g`-coefficient of the formal adjoint is `g` applied to the `g⁻¹`-coefficient. -/
@[simp]
theorem coeff_adjoint_unop (R : Type*) [CommSemiring R] [MulSemiringAction G R]
    (P : SkewMonoidAlgebra R G) (g : G) :
    (adjoint R P).unop.coeff g = g • P.coeff g⁻¹ := by
  classical
  induction P using induction_on with
  | zero => simp
  | single h a =>
    rw [adjoint_single_unop, coeff_single_apply, coeff_single_apply]
    by_cases hgh : g = h⁻¹
    · subst hgh
      simp
    · have hgh' : g⁻¹ ≠ h := fun he ↦ hgh (by rw [← he, inv_inv])
      simp [hgh, hgh']
  | add P Q hP hQ =>
    simp [hP, hQ, smul_add]

/-- The formal adjoint sends zero to zero and nothing else. -/
theorem adjoint_unop_eq_zero_iff (R : Type*) [CommSemiring R] [MulSemiringAction G R]
    {P : SkewMonoidAlgebra R G} :
    (adjoint R P).unop = 0 ↔ P = 0 := by
  rw [← MulOpposite.op_inj, MulOpposite.op_unop, MulOpposite.op_zero, RingInvo.map_eq_zero_iff]

/-- The formal adjoint preserves and reflects units. -/
@[simp]
theorem isUnit_adjoint_unop_iff (R : Type*) [CommSemiring R] [MulSemiringAction G R]
    {P : SkewMonoidAlgebra R G} :
    IsUnit (adjoint R P).unop ↔ IsUnit P := by
  have mp : ∀ Q : SkewMonoidAlgebra R G, IsUnit Q → IsUnit (adjoint R Q).unop := fun Q hQ ↦ by
    obtain ⟨u, rfl⟩ := hQ
    exact isUnit_iff_exists.mpr ⟨(adjoint R ↑u⁻¹).unop, by
      rw [← MulOpposite.unop_mul, ← map_mul, Units.inv_mul, map_one, MulOpposite.unop_one], by
      rw [← MulOpposite.unop_mul, ← map_mul, Units.mul_inv, map_one, MulOpposite.unop_one]⟩
  refine ⟨fun h ↦ ?_, mp P⟩
  simpa only [RingInvo.involution] using mp (adjoint R P).unop h

end SkewMonoidAlgebra
