/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Algebra.Opposite

/-!
# The dual bimodule of an algebra

Let `A` be an algebra over a commutative semiring `R` and `N` an `R`-module. The linear maps
`A →ₗ[R] N` form an `A`-bimodule under `(x • f) y = f (y * x)` and `(op x • f) y = f (x * y)`.
For `N = R` this is the algebraic dual `A*` with `(x φ x') y = φ (x' y x)`. Whenever `N` is
itself an `A`-module, `A →ₗ[R] N` also carries the pointwise action `(x • f) y = x • f y`, so
the dual actions are scoped instances in `TauCeti.DualBimodule`, as for Mathlib's
`TensorProduct.RightActions`.

These actions give the coefficients for Hochschild cochains and the square-zero
summand of the trivial extension by the dual.

## References

* J.-L. Loday, *Cyclic Homology*, §§1.5, 2.1.
-/

public section

open MulOpposite

namespace TauCeti

namespace DualBimodule

variable {R A N : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid N]
  [Module R N]

/-- The left action `(x • f) y = f (y * x)` of `A` on linear maps out of `A`. -/
scoped instance instSMul : SMul A (A →ₗ[R] N) :=
  ⟨fun x f ↦ f ∘ₗ LinearMap.mulRight R x⟩

/-- The right action `(op x • f) y = f (x * y)` of `A` on linear maps out of `A`. -/
scoped instance instSMulOp : SMul Aᵐᵒᵖ (A →ₗ[R] N) :=
  ⟨fun x f ↦ f ∘ₗ LinearMap.mulLeft R x.unop⟩

/-- The left action of the dual bimodule precomposes with right multiplication. -/
@[simp]
theorem smul_linearMap_apply (x : A) (f : A →ₗ[R] N) (y : A) : (x • f) y = f (y * x) :=
  rfl

/-- The right action of the dual bimodule precomposes with left multiplication. -/
@[simp]
theorem op_smul_linearMap_apply (x : Aᵐᵒᵖ) (f : A →ₗ[R] N) (y : A) :
    (x • f) y = f (x.unop * y) :=
  rfl

/-- Linear maps out of `A` form a left `A`-module under `(x • f) y = f (y * x)`. -/
scoped instance instModule : Module A (A →ₗ[R] N) where
  one_smul f := LinearMap.ext fun y ↦ by simp
  mul_smul x x' f := LinearMap.ext fun y ↦ by simp [mul_assoc]
  smul_zero x := rfl
  smul_add x f g := rfl
  add_smul x x' f := LinearMap.ext fun y ↦ by simp [mul_add]
  zero_smul f := LinearMap.ext fun y ↦ by simp

/-- Linear maps out of `A` form a left `Aᵐᵒᵖ`-module under `(op x • f) y = f (x * y)`. -/
scoped instance instModuleOp : Module Aᵐᵒᵖ (A →ₗ[R] N) where
  one_smul f := LinearMap.ext fun y ↦ by simp
  mul_smul x x' f := LinearMap.ext fun y ↦ by simp [mul_assoc]
  smul_zero x := rfl
  smul_add x f g := rfl
  add_smul x x' f := LinearMap.ext fun y ↦ by simp [add_mul]
  zero_smul f := LinearMap.ext fun y ↦ by simp

/-- The two actions of the dual bimodule commute. -/
scoped instance instSMulCommClass : SMulCommClass A Aᵐᵒᵖ (A →ₗ[R] N) :=
  ⟨fun x x' f ↦ LinearMap.ext fun y ↦ by simp [mul_assoc]⟩

/-- The left action of the dual bimodule is `R`-linear. -/
scoped instance instIsScalarTower : IsScalarTower R A (A →ₗ[R] N) :=
  ⟨fun r x f ↦ LinearMap.ext fun y ↦ by simp⟩

/-- The right action of the dual bimodule is `R`-linear. -/
scoped instance instIsScalarTowerOp : IsScalarTower R Aᵐᵒᵖ (A →ₗ[R] N) :=
  ⟨fun r x f ↦ LinearMap.ext fun y ↦ by simp⟩

end DualBimodule

end TauCeti
