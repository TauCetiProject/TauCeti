/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic

/-!
# Diagonal matrices of determinant one with prescribed entries

A family of units `t` with `∏ᵢ tᵢ = 1` is the diagonal of an element `TauCeti.diagSL t` of the
special linear group, for every finite index type `ι`. It is multiplicative in `t`, and for
`ι = Fin n` these elements are exactly those of the diagonal torus, over every commutative ring.
Permuting the entries gives a conjugate element: see `TauCeti.isConj_diagSL_comp_perm` in
`TauCeti/LinearAlgebra/Matrix/SpecialLinearGroup/Diagonal/Normalizer.lean`.

## Main declarations

* `TauCeti.diagSL`: the diagonal element of `SL_ι(R)` with prescribed entries.
* `TauCeti.diagSL_one`, `TauCeti.diagSL_mul_diagSL` and `TauCeti.inv_diagSL`: products and inverses
  are computed entrywise.
* `TauCeti.mem_diagonalTorus_iff_exists_diagSL`: these are the elements of the diagonal torus.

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

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The diagonal element of `SL_ι(R)` with entries `t`, for a family of units `t` whose product is
`1`. -/
def diagSL (t : ι → Rˣ) (ht : ∏ i, t i = 1) : SpecialLinearGroup ι R :=
  ⟨diagonal fun i => (t i : R), by rw [det_diagonal, ← Units.coe_prod, ht, Units.val_one]⟩

/-- The matrix of `diagSL t` is the diagonal matrix with entries `t`. -/
@[simp]
theorem coe_diagSL (t : ι → Rˣ) (ht : ∏ i, t i = 1) :
    (diagSL t ht : Matrix ι ι R) = diagonal fun i => (t i : R) :=
  (rfl)

/-- In the general linear group, `diagSL t` is the diagonal element with entries `t`. -/
@[simp]
theorem toGL_diagSL (t : ι → Rˣ) (ht : ∏ i, t i = 1) :
    SpecialLinearGroup.toGL (diagSL t ht) = GeneralLinearGroup.diagonal t :=
  Units.ext (by simp)

/-- The diagonal element with all entries `1` is the identity. -/
@[simp]
theorem diagSL_one : diagSL (1 : ι → Rˣ) Finset.prod_const_one = 1 :=
  SpecialLinearGroup.toGL_injective (by simp)

/-- Diagonal elements of `SL_ι(R)` are multiplied entrywise. -/
@[simp]
theorem diagSL_mul_diagSL (s t : ι → Rˣ) (hs : ∏ i, s i = 1) (ht : ∏ i, t i = 1) :
    diagSL s hs * diagSL t ht =
      diagSL (s * t) (by simp [Finset.prod_mul_distrib, hs, ht]) :=
  SpecialLinearGroup.toGL_injective (by simp)

/-- Diagonal elements of `SL_ι(R)` are inverted entrywise. -/
@[simp]
theorem inv_diagSL (t : ι → Rˣ) (ht : ∏ i, t i = 1) :
    (diagSL t ht)⁻¹ = diagSL t⁻¹ (by simp [ht]) :=
  SpecialLinearGroup.toGL_injective (by simp)

/-- The diagonal torus of `SL_n(R)` consists of the elements `diagSL t`. -/
theorem mem_diagonalTorus_iff_exists_diagSL {n : ℕ} {g : SpecialLinearGroup (Fin n) R} :
    g ∈ SpecialLinearGroup.diagonalTorus R n ↔
      ∃ (t : Fin n → Rˣ) (ht : ∏ i, t i = 1), diagSL t ht = g := by
  rw [SpecialLinearGroup.mem_diagonalTorus_iff_toGL_mem, mem_diagonalTorus_iff_exists_diagGL]
  refine ⟨fun ⟨t, h⟩ => ?_, fun ⟨t, ht, h⟩ => ⟨t, by rw [← h, toGL_diagSL]⟩⟩
  have ht : ∏ i, t i = 1 := by rw [← det_diagGL, h, SpecialLinearGroup.coeToGL_det]
  exact ⟨t, ht, SpecialLinearGroup.toGL_injective ((toGL_diagSL t ht).trans h)⟩

end TauCeti
