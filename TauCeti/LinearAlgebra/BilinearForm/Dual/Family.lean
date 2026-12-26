/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Coordinates against a dual family

Let `B : M → N → R` be a pairing of modules over a commutative semiring, linear in the first
variable and linear or semilinear in the second, `b` a basis of `M` and `v` a family in `N` with the
same index set, dual to `b` in the sense that `B (b i) (v j)` is `1` for `i = j` and `0` otherwise.
Then `v` reads off the coordinates in `b`: the coordinate of `x` at `b j` is `B x (v j)`. The basis
may be infinite, the pairing may be degenerate, and `v` need not span `N`, so this applies to
pairings such as the Hall inner product on the ring of symmetric functions. For a nondegenerate form
on a finite-dimensional vector space and Mathlib's `LinearMap.BilinForm.dualBasis`, see
`TauCeti.LinearAlgebra.BilinearForm.Dual.Basis`.

## Main results

* `Module.Basis.repr_apply_eq_apply_of_dual`: coordinates in a basis are pairings against a family
  dual to it.
-/

public section

namespace Module.Basis

variable {R M N ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [DecidableEq ι] {σ : R →+* R}

/-- **Coordinates are pairings against a dual family**: if `B (b i) (v j)` is `1` for `i = j` and
`0` otherwise, then the coordinate of `x` at the basis vector `b j` is `B x (v j)`. The pairing `B`
is linear in the first variable and may be semilinear in the second. -/
theorem repr_apply_eq_apply_of_dual (b : Basis ι R M) {B : M →ₗ[R] N →ₛₗ[σ] R} {v : ι → N}
    (h : ∀ i j, B (b i) (v j) = if i = j then 1 else 0) (x : M) (j : ι) :
    b.repr x j = B x (v j) := by
  have hcoord : b.coord j = B.flip (v j) := b.ext fun i ↦ by
    simp [h, Finsupp.single_apply, eq_comm (a := j)]
  exact LinearMap.congr_fun hcoord x

end Module.Basis
