/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.Group.Int.Units

/-!
# Three generators of `GL₂(ℤ)`

The matrices `W = [[0, 1], [1, 0]]`, `D = diag(-1, 1)` and `U = [[1, 0], [1, 1]]` generate
`GL₂(ℤ)` (`TauCeti.closure_swap_negOne_lowerUnipotent_GL_fin_two_int`). They are the images on the
abelianization `ℤ²` of the Nielsen generators of `Aut(F₂)`: the cyclic shift and the transposition
of the two basis elements both give `W`, the inversion of the first basis element gives `D`, and
the transvection `x₁ ↦ x₁ x₂` gives `U`. So this is the check that the map `Aut(F₂) → GL₂(ℤ)` is
surjective on these generators.

The proof writes Mathlib's generators of `SL₂(ℤ)` in terms of these: `S = D W` and `T = W U W`
(`ModularGroup.S`, `ModularGroup.T`, `SpecialLinearGroup.SL2Z_generators`), and `D` has
determinant `-1`.

## Main definitions

* `TauCeti.swapGLFinTwoInt`, `TauCeti.negOneGLFinTwoInt`, `TauCeti.lowerUnipotentGLFinTwoInt`: the
  matrices `W`, `D` and `U` in `GL₂(ℤ)`.

## Main results

* `TauCeti.closure_swap_negOne_lowerUnipotent_GL_fin_two_int`: `W`, `D` and `U` generate
  `GL₂(ℤ)`.
-/

public section

open Matrix MatrixGroups

namespace TauCeti

/-- The matrix `W = [[0, 1], [1, 0]]` exchanging the two coordinates, in `GL₂(ℤ)`. -/
def swapGLFinTwoInt : GL (Fin 2) ℤ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- The matrix `D = diag(-1, 1)` negating the first coordinate, in `GL₂(ℤ)`. -/
def negOneGLFinTwoInt : GL (Fin 2) ℤ :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- The matrix `U = [[1, 0], [1, 1]]`, in `GL₂(ℤ)`. -/
def lowerUnipotentGLFinTwoInt : GL (Fin 2) ℤ :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- `S = D W`. -/
theorem toGL_S : SpecialLinearGroup.toGL ModularGroup.S = negOneGLFinTwoInt * swapGLFinTwoInt := by
  ext : 1
  simp [negOneGLFinTwoInt, swapGLFinTwoInt, ModularGroup.coe_S]

/-- `T = W U W`. -/
theorem toGL_T :
    SpecialLinearGroup.toGL ModularGroup.T =
      swapGLFinTwoInt * lowerUnipotentGLFinTwoInt * swapGLFinTwoInt := by
  ext : 1
  simp [swapGLFinTwoInt, lowerUnipotentGLFinTwoInt, ModularGroup.coe_T]

/-- `D` has determinant `-1`. -/
theorem det_negOneGLFinTwoInt : GeneralLinearGroup.det negOneGLFinTwoInt = -1 := by
  ext
  simp [negOneGLFinTwoInt, GeneralLinearGroup.val_det_apply, det_fin_two_of]

/-- **`W`, `D` and `U` generate `GL₂(ℤ)`**: the images of the Nielsen generators of `Aut(F₂)` on
the abelianization generate `GL₂(ℤ)`. -/
theorem closure_swap_negOne_lowerUnipotent_GL_fin_two_int :
    Subgroup.closure {swapGLFinTwoInt, negOneGLFinTwoInt, lowerUnipotentGLFinTwoInt} = ⊤ := by
  set H := Subgroup.closure {swapGLFinTwoInt, negOneGLFinTwoInt, lowerUnipotentGLFinTwoInt}
  have hW : swapGLFinTwoInt ∈ H := Subgroup.subset_closure (by simp)
  have hD : negOneGLFinTwoInt ∈ H := Subgroup.subset_closure (by simp)
  have hU : lowerUnipotentGLFinTwoInt ∈ H := Subgroup.subset_closure (by simp)
  have hSL : (SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).range ≤ H := by
    rw [MonoidHom.range_eq_map, ← SpecialLinearGroup.SL2Z_generators, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨A, hA, rfl⟩
    rcases hA with rfl | rfl
    · rw [toGL_S]
      exact H.mul_mem hD hW
    · rw [toGL_T]
      exact H.mul_mem (H.mul_mem hW hU) hW
  rw [SpecialLinearGroup.range_toGL_eq_ker_det] at hSL
  refine eq_top_iff.mpr fun g _ ↦ ?_
  rcases Int.units_eq_one_or (GeneralLinearGroup.det g) with h | h
  · exact hSL (MonoidHom.mem_ker.mpr h)
  · have hDg : negOneGLFinTwoInt * g ∈ H :=
      hSL (MonoidHom.mem_ker.mpr (by rw [map_mul, det_negOneGLFinTwoInt, h]; rfl))
    simpa using H.mul_mem (H.inv_mem hD) hDg

end TauCeti
