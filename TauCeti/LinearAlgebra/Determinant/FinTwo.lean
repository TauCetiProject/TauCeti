/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Basic
public import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# Determinant bilinear form of a rank-two basis

For a `Fin 2`-basis `b` of a module `V` over a commutative ring `R`, `(x, y) ↦ b.det ![x, y]` is an
alternating bilinear form `Module.Basis.detBilinForm b` (`Module.Basis.isAlt_detBilinForm`) which
induces a perfect pairing `Module.Basis.isPerfPair_detBilinForm` and hence an isomorphism
`b.detBilinForm.toPerfPair : V ≃ₗ[R] Module.Dual R V` with explicit inverse
`φ ↦ φ (b 1) • b 0 - φ (b 0) • b 1` (`Module.Basis.toPerfPair_detBilinForm_symm_apply`).

## Main definitions and results

* `Module.Basis.detBilinForm`: the alternating bilinear form `(x, y) ↦ b.det ![x, y]` of a
  `Fin 2`-basis `b`.
* `Module.Basis.isAlt_detBilinForm` and `Module.Basis.isPerfPair_detBilinForm`: alternating and
  perfect-pairing properties of `b.detBilinForm`.
* `Module.Basis.toPerfPair_detBilinForm_symm_apply`: explicit inverse formula for
  `b.detBilinForm.toPerfPair.symm`.
-/

public section

namespace Module.Basis

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (b : Basis (Fin 2) R V)

/-- The alternating bilinear form `(x, y) ↦ b.det ![x, y]` attached to a two-element basis `b`. -/
noncomputable def detBilinForm : LinearMap.BilinForm R V := b.det.toMultilinearMap.toBilinMap

/-- Evaluating `b.detBilinForm` on `(x, y)` gives `b.det ![x, y]`. -/
@[simp]
theorem detBilinForm_apply (x y : V) : b.detBilinForm x y = b.det ![x, y] :=
  MultilinearMap.toBilinMap_apply b.det.toMultilinearMap x y

/-- In coordinates with respect to `b`, `b.detBilinForm x y` is `x₀ y₁ - y₀ x₁`. -/
theorem detBilinForm_eq_repr (x y : V) :
    b.detBilinForm x y = b.repr x 0 * b.repr y 1 - b.repr y 0 * b.repr x 1 := by
  rw [detBilinForm_apply, b.det_apply, Matrix.det_fin_two]; simp [Basis.toMatrix_apply]

/-- The determinant bilinear form of a `Fin 2`-basis is alternating. -/
theorem isAlt_detBilinForm : b.detBilinForm.IsAlt := b.det.isAlt_toBilinMap

/-- Pairing against `b 1` on the right reads off the `0`-th coordinate in `b`. -/
@[simp high]
theorem detBilinForm_apply_basis_one (x : V) : b.detBilinForm x (b 1) = b.repr x 0 := by
  rw [detBilinForm_eq_repr]; simp

/-- Pairing against `b 0` on the right reads off minus the `1`-st coordinate in `b`. -/
@[simp high]
theorem detBilinForm_apply_basis_zero (x : V) : b.detBilinForm x (b 0) = -b.repr x 1 := by
  rw [detBilinForm_eq_repr]; simp

/-- Evaluating `b.detBilinForm` on `(b 0, b 1)` yields `1`. -/
theorem detBilinForm_basis_zero_one : b.detBilinForm (b 0) (b 1) = 1 := by simp

/-- Evaluating `b.detBilinForm` on `(b 1, b 0)` yields `-1`. -/
theorem detBilinForm_basis_one_zero : b.detBilinForm (b 1) (b 0) = -1 := by simp

private theorem detBilinForm_sub_smul (φ : Module.Dual R V) :
    b.detBilinForm (φ (b 1) • b 0 - φ (b 0) • b 1) = φ := by
  refine b.ext <| Fin.forall_fin_two.2 ⟨by simp, by simp⟩

/-- The determinant bilinear form of a `Fin 2`-basis is a perfect pairing over any commutative
ring. -/
instance isPerfPair_detBilinForm : b.detBilinForm.IsPerfPair := by
  refine b.isPerfPair_of_isUnit_det b b.detBilinForm ?_
  rw [Matrix.det_fin_two]; simp [LinearMap.toMatrix₂_apply]

/-- `b.detBilinForm.toPerfPair.symm` sends `φ` to `φ (b 1) • b 0 - φ (b 0) • b 1`. -/
@[simp]
theorem toPerfPair_detBilinForm_symm_apply (φ : Module.Dual R V) :
    b.detBilinForm.toPerfPair.symm φ = φ (b 1) • b 0 - φ (b 0) • b 1 :=
  b.detBilinForm.toPerfPair.injective
    ((b.detBilinForm.toPerfPair.apply_symm_apply φ).trans (b.detBilinForm_sub_smul φ).symm)

end Module.Basis
