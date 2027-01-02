/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.SesquilinearForm.Star
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.SesquilinearForm.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Complex

/-!
# Nonnegative sesquilinear forms twisted by a positive semidefinite matrix

Let `H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ` be a sesquilinear form, conjugate-linear in its first argument, with
`0 ≤ H x x` for every `x` (`LinearMap.IsNonneg`, for the order of the `ComplexOrder` scope). A
square matrix `C` indexed by a finite type `P` and a family `y : P → M` give the Hermitian
expression `∑_{p, p'} conj (C p p') H (y p', y p)`, the form `H` tensored with the Hermitian
form of `C`. The Gram matrix `(H (y p, y p'))_{p, p'}` is positive semidefinite, so if `C - a 1`
is too, their entrywise pairing is nonnegative (`Matrix.PosSemidef.sum_sum_mul_nonneg`) and the
expression is at least `a ∑_p H (y p, y p)`. This is the
linear-algebra step of positivity arguments in the sense of Nakano for vector-bundle-valued forms.

## Main statements

* `LinearMap.IsNonneg.mul_sum_le_sum_sum_of_posSemidef`: if `C - a 1` is positive semidefinite
  and `H` is nonnegative, then `a ∑_p H (y p, y p) ≤ ∑_{p, p'} conj (C p p') H (y p', y p)`.
-/

public section

open scoped ComplexOrder

namespace LinearMap

variable {M : Type*} [AddCommMonoid M] [Module ℂ M]

/-- **A Hermitian matrix bounded below by `a` twists a nonnegative form into one bounded below by
`a`**: if `H` is a nonnegative sesquilinear form and `C - a 1` is positive semidefinite, then
`a ∑_p H (y p, y p) ≤ ∑_{p, p'} conj (C p p') H (y p', y p)` for every family `y`, in the order of
`ℂ`. -/
theorem IsNonneg.mul_sum_le_sum_sum_of_posSemidef {H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ} (hH : H.IsNonneg)
    {P : Type*} [Fintype P] [DecidableEq P] {C : Matrix P P ℂ} {a : ℝ}
    (hC : (C - (a : ℂ) • 1).PosSemidef) (y : P → M) :
    (a : ℂ) * ∑ p, H (y p) (y p) ≤ ∑ p, ∑ p', starRingEnd ℂ (C p p') * H (y p') (y p) := by
  -- The Gram matrix `(H (y p) (y p'))_{p, p'}` is the matrix of the pullback of `H` along
  -- `x ↦ ∑_p x_p y_p`, so it is positive semidefinite.
  have hG : (Matrix.of fun p p' ↦ H (y p) (y p')).PosSemidef := by
    let f := Fintype.linearCombination ℂ y
    convert (isPosSemidef_iff_posSemidef_toMatrix (Pi.basisFun ℂ P)).1
      ⟨hH.isSymm.comp_compl₂ f, hH.comp_compl₂ f⟩ using 1
    ext p p'
    simp [f, toMatrix₂_apply, Fintype.linearCombination_apply_single]
  -- Pair `C - a 1` with the Gram matrix; `conj (C p p') = (C - a 1) p' p + a δ_{p p'}`.
  have hCe (p p' : P) : starRingEnd ℂ (C p p') =
      (C - (a : ℂ) • 1) p' p + if p = p' then (a : ℂ) else 0 := by
    rw [← hC.isHermitian.apply p' p]
    simp [Matrix.one_apply]
  have h := hC.sum_sum_mul_nonneg hG
  rw [Finset.sum_comm] at h
  simp only [hCe, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, ← Finset.mul_sum]
  exact le_add_of_nonneg_left (by simpa only [Matrix.of_apply] using h)

end LinearMap
