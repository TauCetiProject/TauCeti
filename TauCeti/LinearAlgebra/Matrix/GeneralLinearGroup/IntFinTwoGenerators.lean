/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
-- `TauCeti.transvectionUnit`, `Matrix.GeneralLinearGroup.diagonal` and `TauCeti.permutationGL` give
-- the generators.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Three generators of `GL₂(ℤ)`

The matrices `W = [[0, 1], [1, 0]]`, `D = diag(-1, 1)` and `U = [[1, 0], [1, 1]]` generate
`GL₂(ℤ)` (`TauCeti.closure_permutationGL_swap_diagGL_transvectionUnit_eq_top`). They are the
images on the abelianization `ℤ²` of the Nielsen generators of `Aut(F₂)`: the cyclic shift and the
transposition of the two basis elements both give `W`, the inversion of the first basis element
gives `D`, and the transvection `x₁ ↦ x₁ x₂` gives `U`. So this is the check that the map
`Aut(F₂) → GL₂(ℤ)` is surjective on these generators.

The three matrices are written with the existing constructions: `W` is the permutation matrix
`TauCeti.permutationGL (Equiv.swap 0 1)`, `D` is the diagonal matrix
`GeneralLinearGroup.diagonal ![-1, 1]`, and
`U` is the transvection `TauCeti.transvectionUnit` adding the first coordinate to the second.

The proof writes Mathlib's generators of `SL₂(ℤ)` in terms of these: `S = D W` and `T = W U W`
(`ModularGroup.S`, `ModularGroup.T`, `SpecialLinearGroup.SL2Z_generators`), and `D` has
determinant `-1`.

## Main results

* `TauCeti.toGL_modularGroup_S_eq_diagGL_mul_permutationGL` and
  `TauCeti.toGL_modularGroup_T_eq_permutationGL_mul_transvectionUnit_mul_permutationGL`: `S = D W`
  and `T = W U W`.
* `TauCeti.closure_permutationGL_swap_diagGL_transvectionUnit_eq_top`: `W`, `D` and `U` generate
  `GL₂(ℤ)`.
-/

public section

open Matrix MatrixGroups

namespace TauCeti

/-- `S = D W`: Mathlib's generator `S = [[0, -1], [1, 0]]` of `SL₂(ℤ)` is `diag(-1, 1)` times
the swap matrix. -/
theorem toGL_modularGroup_S_eq_diagGL_mul_permutationGL :
    SpecialLinearGroup.toGL ModularGroup.S =
      GeneralLinearGroup.diagonal ![-1, 1] * permutationGL (Equiv.swap (0 : Fin 2) 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S]

/-- `T = W U W`: Mathlib's generator `T = [[1, 1], [0, 1]]` of `SL₂(ℤ)` is the lower unipotent
matrix `[[1, 0], [1, 1]]` conjugated by the swap matrix. -/
theorem toGL_modularGroup_T_eq_permutationGL_mul_transvectionUnit_mul_permutationGL :
    SpecialLinearGroup.toGL ModularGroup.T =
      permutationGL (Equiv.swap (0 : Fin 2) 1) *
        transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (1 : ℤ) *
          permutationGL (Equiv.swap (0 : Fin 2) 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_T, Matrix.mul_apply, transvection]

/-- **`W`, `D` and `U` generate `GL₂(ℤ)`**: the swap matrix, `diag(-1, 1)` and the lower
unipotent matrix `[[1, 0], [1, 1]]`, which are the images of the Nielsen generators of `Aut(F₂)`
on the abelianization, generate `GL₂(ℤ)`. -/
theorem closure_permutationGL_swap_diagGL_transvectionUnit_eq_top :
    Subgroup.closure {permutationGL (Equiv.swap (0 : Fin 2) 1),
        GeneralLinearGroup.diagonal ![-1, 1],
      transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (1 : ℤ)} = ⊤ := by
  set H := Subgroup.closure {permutationGL (Equiv.swap (0 : Fin 2) 1),
      GeneralLinearGroup.diagonal ![-1, 1],
    transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (1 : ℤ)}
  have hW : permutationGL (Equiv.swap (0 : Fin 2) 1) ∈ H := Subgroup.subset_closure (by simp)
  have hD : GeneralLinearGroup.diagonal ![-1, 1] ∈ H := Subgroup.subset_closure (by simp)
  have hU : transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (1 : ℤ) ∈ H :=
    Subgroup.subset_closure (by simp)
  have hSL : (SpecialLinearGroup.toGL : SL(2, ℤ) →* GL (Fin 2) ℤ).range ≤ H := by
    rw [MonoidHom.range_eq_map, ← SpecialLinearGroup.SL2Z_generators, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨A, hA, rfl⟩
    rcases hA with rfl | rfl
    · rw [toGL_modularGroup_S_eq_diagGL_mul_permutationGL]
      exact H.mul_mem hD hW
    · rw [toGL_modularGroup_T_eq_permutationGL_mul_transvectionUnit_mul_permutationGL]
      exact H.mul_mem (H.mul_mem hW hU) hW
  rw [SpecialLinearGroup.range_toGL_eq_ker_det] at hSL
  refine eq_top_iff.mpr fun g _ ↦ ?_
  rcases Int.units_eq_one_or (GeneralLinearGroup.det g) with h | h
  · exact hSL (MonoidHom.mem_ker.mpr h)
  · have hDg : GeneralLinearGroup.diagonal ![-1, 1] * g ∈ H :=
      hSL (MonoidHom.mem_ker.mpr (by simp [Fin.prod_univ_two, h]))
    simpa using H.mul_mem (H.inv_mem hD) hDg

end TauCeti
