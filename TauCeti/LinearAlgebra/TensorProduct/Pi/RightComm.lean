/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension

/-!
# Coordinates on `N ⊗ ∏ Mᵢ`

For a finite family of modules, Mathlib's `TensorProduct.piRight` identifies `N ⊗[R] ∏ i, M i` with
`∏ i, N ⊗[R] M i`. This file gives the version with the factors of the result exchanged, with values
in `∏ i, M i ⊗[R] N`. For an algebra `B` in place of all the `M i`, it gives a vector of `N ⊗[R] Bᶥ`
coordinates in the `B`-module `B ⊗[R] N`. When `N` is an algebra, these are the coordinates in which
matrices over `B ⊗[R] N` act.

## Main declarations

* `TensorProduct.piRightComm`: the isomorphism `N ⊗[R] ∏ i, M i ≃ ∏ i, M i ⊗[R] N`.
* `TensorProduct.piRightComm_cancelBaseChangeLeft`: for powers of an algebra `B`, it is
  `TensorProduct.piScalarRight` over `B`.
-/

public section

open scoped TensorProduct

namespace TensorProduct

section Pi

variable (R N : Type*) {ι : Type*} (M : ι → Type*) [CommSemiring R] [AddCommMonoid N] [Module R N]
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [Fintype ι] [DecidableEq ι]

/-- The isomorphism of `N ⊗[R] ∏ i, M i` with `∏ i, M i ⊗[R] N` that sends `n ⊗ m` to the family
`m i ⊗ n`: Mathlib's `TensorProduct.piRight`, with the tensor factors of the result exchanged. -/
def piRightComm : N ⊗[R] (∀ i, M i) ≃ₗ[R] ∀ i, M i ⊗[R] N :=
  piRight R R N M ≪≫ₗ .piCongrRight fun i ↦ TensorProduct.comm R N (M i)

variable {R N M}

/-- `piRightComm` sends `n ⊗ m` to the family `m i ⊗ n`. -/
@[simp]
theorem piRightComm_tmul (n : N) (m : ∀ i, M i) (i : ι) :
    piRightComm R N M (n ⊗ₜ m) i = m i ⊗ₜ n := by
  simp [piRightComm]

/-- The inverse of `piRightComm` sends the family `m i ⊗ n` to `n ⊗ m`. -/
@[simp]
theorem piRightComm_symm_tmul (n : N) (m : ∀ i, M i) :
    (piRightComm R N M).symm (fun i ↦ m i ⊗ₜ n) = n ⊗ₜ m :=
  (LinearEquiv.symm_apply_eq _).2 (funext (piRightComm_tmul n m)).symm

end Pi

/-- For powers of an `R`-algebra `B`, the isomorphism `N ⊗[R] Bᶥ ≃ (B ⊗[R] N)ᶥ` is
`TensorProduct.piScalarRight` over `B`, after writing `N ⊗[R] Bᶥ` as `(B ⊗[R] N) ⊗[B] Bᶥ`. -/
theorem piRightComm_cancelBaseChangeLeft {R B N ι : Type*} [CommSemiring R] [CommSemiring B]
    [Algebra R B] [AddCommMonoid N] [Module R N] [Fintype ι] [DecidableEq ι] (S : Type*)
    [CommSemiring S] [Algebra B S] [Module S (B ⊗[R] N)] [IsScalarTower B S (B ⊗[R] N)]
    (z : (B ⊗[R] N) ⊗[B] (ι → B)) :
    piRightComm R N (fun _ : ι ↦ B) (cancelBaseChangeLeft R B N (ι → B) z) =
      piScalarRight B S (B ⊗[R] N) ι z := by
  obtain ⟨y, rfl⟩ := (cancelBaseChangeLeft R B N (ι → B)).symm.surjective z
  rw [LinearEquiv.apply_symm_apply]
  induction y with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | tmul n b => ext i; simp [smul_tmul']

end TensorProduct
