/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Orthogonal sums of sesquilinear maps

The orthogonal sum `B ⊥ C` of two sesquilinear maps `B` on `M` and `C` on `N` is the map on
`M × N` given by `(B ⊥ C) ((x, z), (x', z')) = B x x' + C z z'`: each factor keeps its own map and
the two factors pair to zero with each other. It is the sesquilinear counterpart of
`LinearMap.BilinForm.prod`, and the orthogonal sum of two Hermitian forms is Hermitian.

## Main declarations

* `LinearMap.sesqProd`: the orthogonal sum of two sesquilinear maps.
* `LinearMap.IsSymm.sesqProd`: the orthogonal sum of two `σ`-Hermitian forms is `σ`-Hermitian.
-/

public section

namespace LinearMap

variable {R S M N P : Type*} [CommSemiring R] [CommSemiring S] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module S P] {I₁ I₂ : R →+* S}

/-- The orthogonal sum of two sesquilinear maps `B` on `M` and `C` on `N`: the sesquilinear map on
`M × N` sending `((x, z), (x', z'))` to `B x x' + C z z'`. -/
def sesqProd (B : M →ₛₗ[I₁] M →ₛₗ[I₂] P) (C : N →ₛₗ[I₁] N →ₛₗ[I₂] P) :
    M × N →ₛₗ[I₁] M × N →ₛₗ[I₂] P :=
  (B.comp (fst R M N)).compl₂ (fst R M N) + (C.comp (snd R M N)).compl₂ (snd R M N)

@[simp]
theorem sesqProd_apply (B : M →ₛₗ[I₁] M →ₛₗ[I₂] P) (C : N →ₛₗ[I₁] N →ₛₗ[I₂] P) (x y : M × N) :
    B.sesqProd C x y = B x.1 y.1 + C x.2 y.2 :=
  (rfl)

/-- The orthogonal sum of two `σ`-Hermitian forms is `σ`-Hermitian. -/
theorem IsSymm.sesqProd {I : R →+* R} {B : M →ₛₗ[I] M →ₗ[R] R} {C : N →ₛₗ[I] N →ₗ[R] R}
    (hB : B.IsSymm) (hC : C.IsSymm) : (B.sesqProd C).IsSymm :=
  isSymm_def.mpr fun x y ↦ by simp [hB.eq, hC.eq]

end LinearMap
