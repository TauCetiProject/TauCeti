/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The quadratic representation of a Jordan algebra

Write `L x` for left multiplication by `x`. The quadratic representation
`quadratic R x` is the operator `2 (L x)² - L (x * x)`, where the operator square
denotes composition. It is even and, when multiplication is bilinear, homogeneous
of degree two. In a unital algebra, `quadratic R 1` is the identity and
`quadratic R x 1 = x * x`.

If a module-valued bilinear map satisfies `B (x * y) z = B y (x * z)`
for all `x`, `y` and `z`, then `L x` and `quadratic R x` are self-adjoint for that map
(`isSelfAdjoint_mulLeft` and `isSelfAdjoint_quadratic`). This applies in particular to
the trace form of a finite-dimensional real Jordan algebra. Multiplicative additive maps
intertwine `quadratic` (`map_quadratic`), and multiplicative linear equivalences conjugate
it (`LinearEquiv.quadratic_map_equiv`).

See Faraut and Korányi, *Analysis on Symmetric Cones*, §II.3 for the quadratic
representation and §III.1 for the Euclidean setting.
-/

public section

namespace TauCeti.Jordan

variable (R : Type*) {J : Type*} [CommSemiring R]

variable {R} [NonUnitalNonAssocSemiring J] [Module R J] [SMulCommClass R J J]
  {M : Type*} [AddCommMonoid M] [Module R M] {B : J →ₗ[R] J →ₗ[R] M} in
/-- Left multiplication is self-adjoint for a module-valued bilinear map `B` with
`B (x * y) z = B y (x * z)` for all `x`, `y` and `z`. When the product is commutative,
this is associativity of `B`. -/
theorem isSelfAdjoint_mulLeft (hB : ∀ x y z, B (x * y) z = B y (x * z)) (x : J) :
    B.IsSelfAdjoint (LinearMap.mulLeft R x) := by
  intro y z
  simpa only [LinearMap.mulLeft_apply] using hB x y z

section NonUnital

variable [NonUnitalNonAssocRing J] [Module R J] [SMulCommClass R J J]

/-- The quadratic representation of a Jordan algebra, defined even without the Jordan identity. -/
def quadratic (x : J) : Module.End R J :=
  (2 : R) • (LinearMap.mulLeft R x ^ 2) - LinearMap.mulLeft R (x * x)

/-- The quadratic representation in terms of left multiplication operators. -/
theorem quadratic_def (x : J) :
    quadratic R x = (2 : R) • (LinearMap.mulLeft R x ^ 2) - LinearMap.mulLeft R (x * x) := (rfl)

/-- The action of the quadratic representation on a vector. -/
theorem quadratic_apply (x y : J) :
    quadratic R x y = (2 : R) • (x * (x * y)) - x * x * y := by
  simp only [quadratic_def, LinearMap.sub_apply, LinearMap.smul_apply, pow_two,
    mul_apply_eq_comp, LinearMap.mulLeft_apply]

/-- The quadratic representation sends zero to the zero operator. -/
@[simp]
theorem quadratic_zero : quadratic R (0 : J) = 0 := by
  simp [quadratic_def]

/-- Negating the argument leaves the quadratic representation unchanged. -/
@[simp]
theorem quadratic_neg (x : J) : quadratic R (-x) = quadratic R x := by
  ext y
  simp [quadratic_apply]

/-- The quadratic representation is homogeneous of degree two. -/
@[simp]
theorem quadratic_smul [IsScalarTower R J J] (r : R) (x : J) :
    quadratic R (r • x) = r ^ 2 • quadratic R x := by
  ext y
  simp [quadratic_apply, smul_mul_assoc, mul_smul_comm, smul_sub, pow_two, mul_smul,
    smul_comm (2 : R) r]

variable {R} {M : Type*} [AddCommMonoid M] [Module R M] {B : J →ₗ[R] J →ₗ[R] M}

/-- The quadratic representation is self-adjoint for a module-valued bilinear map `B` with
`B (x * y) z = B y (x * z)` for all `x`, `y` and `z`. When the product is commutative,
this is associativity of `B`. -/
theorem isSelfAdjoint_quadratic (hB : ∀ x y z, B (x * y) z = B y (x * z)) (x : J) :
    B.IsSelfAdjoint (quadratic R x) := by
  intro y z
  -- Absorb the minus sign into the multiplier since the base semiring need not have negation.
  simp only [quadratic_apply, sub_eq_add_neg, ← neg_mul, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, hB]

end NonUnital

section Unital

variable [NonAssocRing J] [Module R J] [SMulCommClass R J J]

/-- The quadratic representation sends the unit to the identity operator. -/
@[simp]
theorem quadratic_one : quadratic R (1 : J) = 1 := by
  ext y
  simp [quadratic_apply, two_smul]

/-- Applying the quadratic representation of `x` to the unit gives the square of `x`. -/
@[simp]
theorem quadratic_apply_one (x : J) : quadratic R x 1 = x * x := by
  simp [quadratic_apply, two_smul]

end Unital

section Maps

/-- A multiplicative additive map intertwines the quadratic representations. -/
theorem map_quadratic {R J J' F : Type*} [CommSemiring R] [NonUnitalNonAssocRing J] [Module R J]
    [SMulCommClass R J J] [NonUnitalNonAssocRing J'] [Module R J'] [SMulCommClass R J' J']
    [FunLike F J J'] [NonUnitalRingHomClass F J J'] (f : F) (x y : J) :
    f (quadratic R x y) = quadratic R (f x) (f y) := by
  simp [quadratic_apply, two_smul]

/-- For a multiplicative linear equivalence `e`, `P(e x) = e ∘ P(x) ∘ e⁻¹`. -/
theorem _root_.LinearEquiv.quadratic_map_equiv {R J J' : Type*} [CommSemiring R]
    [NonUnitalNonAssocRing J] [Module R J] [SMulCommClass R J J] [NonUnitalNonAssocRing J']
    [Module R J'] [SMulCommClass R J' J'] (e : J ≃ₗ[R] J')
    (hmul : ∀ a b : J, e (a * b) = e a * e b) (x : J) :
    quadratic R (e x) = e.toLinearMap ∘ₗ quadratic R x ∘ₗ e.symm.toLinearMap := by
  ext z
  simp [quadratic_apply, hmul]

end Maps

end TauCeti.Jordan
