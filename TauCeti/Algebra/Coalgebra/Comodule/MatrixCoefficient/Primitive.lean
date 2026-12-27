/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix.Basic

/-!
# Primitive entries of a coefficient matrix

Let `X` be the coefficient matrix of a finite basis of a comodule over a bialgebra `C`, and let
`π : C → B` be a bialgebra homomorphism. As `Δ Xᵢⱼ = ∑ₗ Xᵢₗ ⊗ Xₗⱼ`, the image `π Xᵢⱼ` is primitive
as soon as `π Xᵢᵢ = π Xⱼⱼ = 1` and every other term of the sum vanishes in `B ⊗ B`.

Contravariantly, `π` is a homomorphism of affine groups `N → G`, and the `(i, j)` entry of a
representation of `G` restricts to a homomorphism `N → 𝔾ₐ`. This applies to triangular
representations with trivial diagonal on `N`, to an entry as close to the diagonal as possible among
those that do not vanish on `N`.

## Main declarations

* `TauCeti.Comodule.isPrimitiveElem_map_coefficientMatrix`: the criterion.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti.Comodule

variable {R C B M ι : Type*} [CommSemiring R] [Semiring C] [Bialgebra R C] [Semiring B]
  [IsCancelAdd B] [Bialgebra R B] [AddCommMonoid M] [Module R M] [Comodule R C M] [Finite ι]

/-- Let `π` be a bialgebra homomorphism, and let `i ≠ j`. If `π` sends the `i`-th and `j`-th
diagonal entries of a coefficient matrix `X` to `1`, and for every other index `l` it kills `Xᵢₗ` or
`Xₗⱼ`, then `π Xᵢⱼ` is primitive. -/
theorem isPrimitiveElem_map_coefficientMatrix (b : Basis ι R M) (π : C →ₐc[R] B) {i j : ι}
    (hij : i ≠ j) (hi : π (coefficientMatrix (C := C) b i i) = 1)
    (hj : π (coefficientMatrix (C := C) b j j) = 1)
    (h : ∀ l, l ≠ i → l ≠ j →
      π (coefficientMatrix (C := C) b i l) = 0 ∨ π (coefficientMatrix (C := C) b l j) = 0) :
    Bialgebra.IsPrimitiveElem R (π (coefficientMatrix (C := C) b i j)) := by
  classical
  have := Fintype.ofFinite ι
  rw [Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul, ← CoalgHomClass.map_comp_comul_apply,
    comul_coefficientMatrix_eq_sum, map_sum,
    Finset.sum_eq_add i j hij (fun l _ hl ↦ ?_) (by simp) (by simp)]
  · simp only [TensorProduct.map_tmul, LinearMap.coe_ofClass, hi, hj]
  · rw [TensorProduct.map_tmul, LinearMap.coe_ofClass]
    rcases h l hl.1 hl.2 with h | h
    · rw [h, TensorProduct.zero_tmul]
    · rw [h, TensorProduct.tmul_zero]

end TauCeti.Comodule
