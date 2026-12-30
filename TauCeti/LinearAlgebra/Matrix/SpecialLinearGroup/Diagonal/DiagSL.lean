/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Normalizer

/-!
# Diagonal matrices of determinant one with prescribed entries

A family of units `t` with `∏ᵢ tᵢ = 1` is the diagonal of an element `TauCeti.diagSL t` of the
special linear group. These elements are exactly those of the diagonal torus, and permuting the
entries gives a conjugate element of the special linear group, over every commutative ring.

## Main declarations

* `TauCeti.diagSL`: the diagonal element of `SL_n` with prescribed entries.
* `TauCeti.mem_diagonalTorus_iff_exists_diagSL`: these are the elements of the diagonal torus.
* `TauCeti.isConj_diagSL_comp_perm`: permuting the entries gives a conjugate element.

## References

* `TauCeti.diagSL` generalizes the definition `diagSL` over the complex numbers of
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/GLRepresentation/SpecialLinear/CharacterSL.lean`, by Colin Defant
  (Apache-2.0).
-/

public section

open Matrix

namespace TauCeti

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The diagonal element of `SL_n(R)` with entries `t`, for a family of units `t` whose product is
`1`. -/
def diagSL (t : Fin n → Rˣ) (ht : ∏ i, t i = 1) : SpecialLinearGroup (Fin n) R :=
  ⟨diagonal fun i => (t i : R), by rw [det_diagonal, ← Units.coe_prod, ht, Units.val_one]⟩

/-- The matrix of `diagSL t` is the diagonal matrix with entries `t`. -/
@[simp]
theorem coe_diagSL (t : Fin n → Rˣ) (ht : ∏ i, t i = 1) :
    (diagSL t ht : Matrix (Fin n) (Fin n) R) = diagonal fun i => (t i : R) :=
  (rfl)

/-- In the general linear group, `diagSL t` is the diagonal element with entries `t`. -/
@[simp]
theorem toGL_diagSL (t : Fin n → Rˣ) (ht : ∏ i, t i = 1) :
    SpecialLinearGroup.toGL (diagSL t ht) = GeneralLinearGroup.diagonal t :=
  Units.ext (by simp)

/-- The diagonal torus of `SL_n(R)` consists of the elements `diagSL t`. -/
theorem mem_diagonalTorus_iff_exists_diagSL {g : SpecialLinearGroup (Fin n) R} :
    g ∈ SpecialLinearGroup.diagonalTorus R n ↔
      ∃ (t : Fin n → Rˣ) (ht : ∏ i, t i = 1), diagSL t ht = g := by
  rw [SpecialLinearGroup.mem_diagonalTorus_iff_toGL_mem, mem_diagonalTorus_iff_exists_diagGL]
  refine ⟨fun ⟨t, h⟩ => ?_, fun ⟨t, ht, h⟩ => ⟨t, by rw [← h, toGL_diagSL]⟩⟩
  have hg : (g : Matrix (Fin n) (Fin n) R) = diagonal fun i => (t i : R) := by
    rw [← SpecialLinearGroup.coe_GL_coe_matrix, ← h, GeneralLinearGroup.coe_diagonal_apply]
  have ht : ∏ i, t i = 1 := Units.ext <| by
    rw [Units.coe_prod, ← det_diagonal, ← hg, g.det_coe, Units.val_one]
  exact ⟨t, ht, Subtype.ext (by rw [coe_diagSL, hg])⟩

/-- **Permuting the entries of a diagonal matrix of determinant one is a conjugation in
`SL_n(R)`**, over every commutative ring. -/
theorem isConj_diagSL_comp_perm (t : Fin n → Rˣ) (ht : ∏ i, t i = 1) (w : Equiv.Perm (Fin n)) :
    IsConj (diagSL t ht) (diagSL (t ∘ w) ((Equiv.prod_comp w t).trans ht)) := by
  obtain ⟨g, d, hg⟩ := SpecialLinearGroup.exists_toGL_eq_diagGL_mul_permutationGL (k := R) w
  have h : SpecialLinearGroup.toGL (diagSL t ht * g) =
      SpecialLinearGroup.toGL (g * diagSL (t ∘ w) ((Equiv.prod_comp w t).trans ht)) := by
    simp only [map_mul, toGL_diagSL, hg, mul_assoc, Function.comp_def, ← diagGL_mul_permutationGL]
    exact ((Commute.all t d).map GeneralLinearGroup.diagonal).left_comm _
  exact isConj_iff.mpr
    ⟨g⁻¹, by rw [inv_inv, mul_assoc, SpecialLinearGroup.toGL_injective h, inv_mul_cancel_left]⟩

end TauCeti
