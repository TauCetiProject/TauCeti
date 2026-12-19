/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Inverse images of submodules under linear automorphisms

The linear automorphisms of a module `M` form the group `M ≃ₗ[R] M`, whose product is composition.
Pulling a submodule back along a product `x * y` therefore pulls it back along `x`, then along `y`
(`Submodule.comap_coe_mul`). This is Mathlib's `Submodule.comap_comp` for the underlying linear
maps, stated for the product in the group so that it rewrites inverse images along products of
automorphisms directly, as for the points `p n b` of a Bruhat cell in
`TauCeti/Algebra/AlgebraicGroup/Symplectic/DiagonalTorus/Siegel/RelativePosition.lean`.

## Main results

* `Submodule.comap_coe_mul`: the inverse image along `x * y` is the inverse image along `x`, then
  along `y`.
-/

public section

namespace Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **Inverse images along a product of linear automorphisms**: pulling a submodule `S` back along
`x * y` is pulling it back along `x`, then along `y`. -/
theorem comap_coe_mul (S : Submodule R M) (x y : M ≃ₗ[R] M) :
    S.comap ((x * y : M ≃ₗ[R] M) : M →ₗ[R] M) =
      (S.comap (x : M →ₗ[R] M)).comap (y : M →ₗ[R] M) :=
  rfl

end Submodule
