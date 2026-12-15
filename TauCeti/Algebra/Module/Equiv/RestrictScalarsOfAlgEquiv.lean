/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv

/-!
# Semilinear equivalences along algebra equivalences are linear

Let `φ : A ≃ₐ[R] B` be an equivalence of `R`-algebras, `M` an `A`-module and `N` a `B`-module, both
`R`-modules through the algebras (`IsScalarTower R A M`, `IsScalarTower R B N`). An equivalence
`f : M ≃ₛₗ[φ] N`, semilinear along the underlying ring equivalence of `φ`, is `R`-linear, since
`φ` fixes the scalars of `R`. Mathlib's `LinearEquiv.restrictScalars` covers only the linear case
`A = B`, `φ = AlgEquiv.refl`. A typical use is an equivalence semilinear along the renaming
`MvPolynomial.renameEquiv R e` of polynomial variables.

## Main definitions

* `LinearEquiv.restrictScalarsOfAlgEquiv`: the `R`-linear equivalence underlying an equivalence
  semilinear along an `R`-algebra equivalence.
-/

@[expose] public section

namespace LinearEquiv

variable {R A B M N : Type*} [CommSemiring R] [Semiring A] [Semiring B] [Algebra R A]
  [Algebra R B] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module A M]
  [IsScalarTower R A M] [Module R N] [Module B N] [IsScalarTower R B N]
  {φ : A ≃ₐ[R] B} {σ' : B →+* A} [RingHomInvPair (φ.toRingEquiv : A →+* B) σ']
  [RingHomInvPair σ' (φ.toRingEquiv : A →+* B)]

/-- An equivalence `f : M ≃ₛₗ[φ] N`, semilinear along (the ring equivalence underlying) an
`R`-algebra equivalence `φ`, is `R`-linear, with the same underlying function. -/
def restrictScalarsOfAlgEquiv (f : M ≃ₛₗ[(φ.toRingEquiv : A →+* B)] N) : M ≃ₗ[R] N :=
  { f.toAddEquiv with
    map_smul' := fun r x ↦ by
      have h := f.map_smulₛₗ (algebraMap R A r) x
      have hr : (φ.toRingEquiv : A →+* B) (algebraMap R A r) = algebraMap R B r := φ.commutes r
      rw [hr, algebraMap_smul, algebraMap_smul] at h
      exact h }

/-- The `R`-linear equivalence `f.restrictScalarsOfAlgEquiv` has the underlying function of
`f`. -/
@[simp]
theorem coe_restrictScalarsOfAlgEquiv (f : M ≃ₛₗ[(φ.toRingEquiv : A →+* B)] N) :
    ⇑f.restrictScalarsOfAlgEquiv = f :=
  rfl

end LinearEquiv
