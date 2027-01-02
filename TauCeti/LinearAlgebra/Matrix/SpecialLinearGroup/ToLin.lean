/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

/-!
# The action of the special linear group on vectors

Mathlib's `Matrix.SpecialLinearGroup.toLin'` lets `SL_n(R)` act on `n → R` by linear automorphisms.
Mathlib's `Matrix.SpecialLinearGroup.toLin'_equiv` identifies `SL_n(R)` with the special linear
group of the module `n → R`, and this file records that it is the same action by multiplication of
vectors. It also records how the action changes under a ring homomorphism `R → S`, and that on `R²`
the endomorphism `Matrix.SpecialLinearGroup.conjDiagonal d` of `SL₂(R)` becomes conjugation by the
linear automorphism `diag(1, d)`.

## Main definitions

* `TauCeti.scaleSnd`: the automorphism `diag(1, d)` of `R²`.

## Main results

* `Matrix.SpecialLinearGroup.smul_fin_two_apply`: the coordinates of `g • v` for `g ∈ SL(2, R)`.
* `Matrix.SpecialLinearGroup.map_smul_comp`, `Matrix.SpecialLinearGroup.toLin'_map_comp`: base
  change of matrices is compatible with the action on vectors.
* `Matrix.SpecialLinearGroup.generalLinearEquiv_toLin_toGL`: the action of `SL_n(R)` on vectors is
  that of its image in `GL_n(R)`.
* `Matrix.SpecialLinearGroup.toLin'_equiv_apply`: `toLin'_equiv A` is the map `v ↦ A *ᵥ v`.
* `Matrix.SpecialLinearGroup.toLin'_conjDiagonal`: `conjDiagonal d` is conjugation by `diag(1, d)`.
-/

public section

open TauCeti
open scoped MatrixGroups

namespace Matrix.SpecialLinearGroup

/-- The coordinates of `g • v`, for `g ∈ SL(2, R)` and a vector `v ∈ R²`. -/
theorem smul_fin_two_apply {R : Type*} [CommRing R] (g : SL(2, R)) (v : Fin 2 → R) (i : Fin 2) :
    (g • v) i = g i 0 * v 0 + g i 1 * v 1 := by
  rw [SpecialLinearGroup.smul_def, smul_eq_mulVec, mulVec_eq_sum]
  simp [Fin.sum_univ_two, mul_comm]

/-- The standard action of the special linear group on vectors is compatible with extension of
scalars. -/
@[simp]
theorem map_smul_comp {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R →+* S) (g : SpecialLinearGroup n R) (v : n → R) :
    map f g • (f ∘ v) = f ∘ (g • v) := by
  ext i
  simp only [SpecialLinearGroup.smul_def, smul_eq_mulVec, map_apply_coe, Function.comp_apply,
    f.map_mulVec]

/-- The matrix `map f g` acts on a vector with coordinates in the image of `f` through `g`. -/
theorem toLin'_map_comp {R S : Type*} [CommRing R] [CommRing S] {n : Type*} [Fintype n]
    [DecidableEq n] (f : R →+* S) (g : SpecialLinearGroup n R) (v : n → R) :
    toLin' (map f g) (f ∘ v) = f ∘ (g • v) :=
  (toLin'_apply _ _).trans (map_smul_comp f g v)

/-- The linear automorphism of `g ∈ SL_n(R)` is that of its image in `GL_n(R)`. -/
@[simp]
theorem generalLinearEquiv_toLin_toGL {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (g : SpecialLinearGroup n R) :
    LinearMap.GeneralLinearGroup.generalLinearEquiv R _ (GeneralLinearGroup.toLin (toGL g)) =
      toLin' g :=
  LinearEquiv.toLinearMap_injective <| by
    rw [toLin'_to_linearMap, LinearMap.GeneralLinearGroup.generalLinearEquiv_to_linearMap,
      GeneralLinearGroup.coe_toLin, coe_GL_coe_matrix]

/-- The isomorphism from `SL(n, R)` to the special linear group of `n → R` sends `A` to the map
`v ↦ A *ᵥ v`. -/
@[simp]
theorem toLin'_equiv_apply {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (A : SpecialLinearGroup n R) (v : n → R) : toLin'_equiv A v = A.val *ᵥ v :=
  toLin'_apply A v

end Matrix.SpecialLinearGroup

namespace TauCeti

open Matrix

variable {R : Type*} [CommRing R]

/-- The automorphism `diag(1, d)` of `R²`, which scales the second coordinate by `d`: the linear
equivalence of `Matrix.GeneralLinearGroup.diagonal ![1, d]`. -/
noncomputable def scaleSnd (d : Rˣ) : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv R _
    (GeneralLinearGroup.toLin (GeneralLinearGroup.diagonal ![1, d]))

/-- `scaleSnd d` is the linear automorphism of the diagonal matrix `diag(1, d)`. -/
theorem scaleSnd_def (d : Rˣ) :
    scaleSnd d = LinearMap.GeneralLinearGroup.generalLinearEquiv R _
      (GeneralLinearGroup.toLin (GeneralLinearGroup.diagonal ![1, d])) :=
  (rfl)

@[simp]
theorem scaleSnd_apply (d : Rˣ) (x : Fin 2 → R) : scaleSnd d x = ![x 0, d * x 1] := by
  rw [scaleSnd, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    GeneralLinearGroup.toLin_apply, mulVecLin_apply, diagGL_coe_fin_two]
  ext i
  fin_cases i <;> simp [mulVec_diagonal]

/-- The inverse of `diag(1, d)` scales the second coordinate by `d⁻¹`. -/
@[simp]
theorem scaleSnd_symm_apply (d : Rˣ) (x : Fin 2 → R) :
    (scaleSnd d).symm x = ![x 0, (d⁻¹ : Rˣ) * x 1] := by
  rw [LinearEquiv.symm_apply_eq, scaleSnd_apply]
  ext i
  fin_cases i <;> simp

end TauCeti

namespace Matrix.SpecialLinearGroup

variable {R : Type*} [CommRing R]

/-- The action of `SL₂(R)` on `R²` turns `Matrix.SpecialLinearGroup.conjDiagonal d` into
conjugation by `diag(1, d)`. -/
theorem toLin'_conjDiagonal (d : Rˣ) (g : SL(2, R)) :
    toLin' (conjDiagonal d g) = scaleSnd d * toLin' g * (scaleSnd d)⁻¹ := by
  rw [← generalLinearEquiv_toLin_toGL, ← generalLinearEquiv_toLin_toGL, toGL_conjDiagonal,
    scaleSnd]
  simp only [map_mul, map_inv]

end Matrix.SpecialLinearGroup
