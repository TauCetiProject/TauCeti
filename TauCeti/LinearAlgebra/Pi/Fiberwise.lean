/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-!
# Linear equivalences of function spaces acting in the fibres of the index types

Let the index types `X` and `Y` be split into fibres over a common type `K`, by equivalences
`X ≃ Σ k, α k` and `Y ≃ Σ k, β k`. A family of linear equivalences `(α k → M) ≃ₗ[R] (β k → M')`
then gives a linear equivalence `(X → M) ≃ₗ[R] (Y → M')`, which acts on the coordinates in the
fibre over `k` by the `k`-th member of the family. In coordinates it is a block diagonal matrix,
up to reindexing.

## Main definitions

* `LinearEquiv.funCongrFiberwise`: the linear equivalence above.
-/

public section

namespace LinearEquiv

variable {R M M' K X Y : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid M'] [Module R M'] {α β : K → Type*}

/-- The linear equivalence `(X → M) ≃ₗ[R] (Y → M')` that applies a family of linear equivalences in
each fibre, after splitting the index types `X` and `Y` into fibres over `K`. -/
def funCongrFiberwise (eX : X ≃ Σ k, α k) (eY : Y ≃ Σ k, β k)
    (e : ∀ k, (α k → M) ≃ₗ[R] (β k → M')) : (X → M) ≃ₗ[R] (Y → M') :=
  funCongrLeft R M eX.symm ≪≫ₗ piCurry R (fun _ _ ↦ M) ≪≫ₗ piCongrRight e ≪≫ₗ
    (piCurry R fun _ _ ↦ M').symm ≪≫ₗ funCongrLeft R M' eY

@[simp]
theorem funCongrFiberwise_apply (eX : X ≃ Σ k, α k) (eY : Y ≃ Σ k, β k)
    (e : ∀ k, (α k → M) ≃ₗ[R] (β k → M')) (x : X → M) (y : Y) :
    funCongrFiberwise eX eY e x y =
      e (eY y).1 (fun a ↦ x (eX.symm ⟨(eY y).1, a⟩)) (eY y).2 :=
  (rfl)

/-- The inverse applies the inverses of the family in each fibre. -/
@[simp]
theorem funCongrFiberwise_symm (eX : X ≃ Σ k, α k) (eY : Y ≃ Σ k, β k)
    (e : ∀ k, (α k → M) ≃ₗ[R] (β k → M')) :
    (funCongrFiberwise eX eY e).symm = funCongrFiberwise eY eX fun k ↦ (e k).symm :=
  (rfl)

end LinearEquiv
