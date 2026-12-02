/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolic bases for the standard hermitian form

Let `R` be a commutative ring with involution `star` possessing elements `c` with `star c * c = -1`
and `τ` with `τ + star τ = 1`. In rank `2`, the explicit matrix
`C = !![1, star τ; c, -(τ * c)]` (`Matrix.hyperbolicBasisFinTwo c τ`) transforms the standard
hermitian form `1` into the hyperbolic plane `!![0, 1; 1, 0]`, i.e. `Cᴴ * C = !![0, 1; 1, 0]`,
and has unit determinant `-c`.

In any finite rank `≥ 2`, combining `C` on two coordinates with the identity on the remaining
coordinates produces a change-of-basis matrix `B` satisfying
`Bᴴ * B = Matrix.fromBlocks !![0, 1; 1, 0] 0 0 1` (`Matrix.conjTranspose_mul_hyperbolicBasis` and
`Matrix.exists_conjTranspose_mul_eq_fromBlocks_hyperbolic`). At a finite place of a CM field this
splits off a hyperbolic plane from the standard hermitian form, enabling disintegration of volume
along its quadrics.

## Main definitions and results

* `Matrix.hyperbolicBasisFinTwo`: the `2 × 2` change-of-basis matrix `!![1, star τ; c, -(τ * c)]`.
* `Matrix.conjTranspose_mul_hyperbolicBasisFinTwo`: `Cᴴ * C = !![0, 1; 1, 0]` whenever
  `star c * c = -1` and `τ + star τ = 1`.
* `Matrix.det_hyperbolicBasisFinTwo` and `Matrix.isUnit_det_hyperbolicBasisFinTwo`: `det C = -c`,
  which is a unit whenever `star c * c = -1`.
* `Matrix.hyperbolicBasis`: block-diagonal extension `(fromBlocks C 0 0 1).submatrix e id` along
  any equivalence `e : κ ≃ Fin 2 ⊕ α`.
* `Matrix.conjTranspose_mul_hyperbolicBasis`: `Bᴴ * B = fromBlocks !![0, 1; 1, 0] 0 0 1`.
* `Matrix.exists_conjTranspose_mul_eq_fromBlocks_hyperbolic`: existence of a hyperbolic basis
  `B : Matrix κ (Fin 2 ⊕ Fin (Fintype.card κ - 2)) R` whenever `2 ≤ Fintype.card κ`.
* `Matrix.conjTranspose_mul_mul_hyperbolicBasis`: precomposing an orthonormal basis `kᴴ * H * k = 1`
  with `hyperbolicBasis e c τ` transforms `H` to `fromBlocks !![0, 1; 1, 0] 0 0 1`.

## Provenance

Adapted and generalized (from `SemilocalField` / `IntegralPlace` to arbitrary `[CommRing R]`
`[StarRing R]`, adding the explicit `hyperbolicBasisFinTwo`, determinant/unit properties, and
equivalence-indexed `hyperbolicBasis`) from `New.Floors.IntegralPlace.exists_hyperbolic_basis` in
`grh/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped Matrix

namespace Matrix

/-- The `2 × 2` matrix `!![1, star τ; c, -(τ * c)]` sending the standard hermitian form `1` to the
hyperbolic plane `!![0, 1; 1, 0]` whenever `star c * c = -1` and `τ + star τ = 1`. -/
@[expose]
def hyperbolicBasisFinTwo {R : Type*} [Mul R] [One R] [Neg R] [Star R] (c τ : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![1, star τ; c, -(τ * c)]

/-- The block change-of-basis matrix placing `hyperbolicBasisFinTwo c τ` on the `Fin 2` block and
the identity on `α`, reindexed along `e : κ ≃ Fin 2 ⊕ α`. -/
@[expose]
def hyperbolicBasis {R κ α : Type*} [Zero R] [One R] [Mul R] [Neg R] [Star R] [DecidableEq α]
    (e : κ ≃ Fin 2 ⊕ α) (c τ : R) : Matrix κ (Fin 2 ⊕ α) R :=
  (fromBlocks (hyperbolicBasisFinTwo c τ) 0 0 1).submatrix e id

section Determinant

variable {R : Type*} [CommRing R] [Star R]

/-- The determinant of `hyperbolicBasisFinTwo c τ` is `-c` whenever `τ + star τ = 1`. -/
theorem det_hyperbolicBasisFinTwo {c τ : R} (hτ : τ + star τ = 1) :
    (hyperbolicBasisFinTwo c τ).det = -c := by
  rw [hyperbolicBasisFinTwo, det_fin_two_of]
  linear_combination -c * hτ

/-- The matrix `hyperbolicBasisFinTwo c τ` has unit determinant whenever `star c * c = -1` and
`τ + star τ = 1`. -/
theorem isUnit_det_hyperbolicBasisFinTwo {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    IsUnit (hyperbolicBasisFinTwo c τ).det := by
  rw [det_hyperbolicBasisFinTwo hτ]
  exact isUnit_iff_exists_inv.mpr ⟨star c, by linear_combination -hc⟩

end Determinant

section Congruence

variable {R : Type*} [CommRing R] [StarRing R]

/-- When `star c * c = -1` and `τ + star τ = 1`, `C = hyperbolicBasisFinTwo c τ` satisfies
`Cᴴ * C = !![0, 1; 1, 0]`. -/
theorem conjTranspose_mul_hyperbolicBasisFinTwo {c τ : R} (hc : star c * c = -1)
    (hτ : τ + star τ = 1) :
    (hyperbolicBasisFinTwo c τ)ᴴ * hyperbolicBasisFinTwo c τ = !![0, 1; 1, 0] := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [hyperbolicBasisFinTwo, conjTranspose_apply, of_apply, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one, cons_val_fin_one, star_one, star_star, star_neg, star_mul]
  · linear_combination hc
  · linear_combination hτ - τ * hc
  · linear_combination hτ - star τ * hc
  · linear_combination (τ * star τ) * hc

/-- Along any equivalence `e : κ ≃ Fin 2 ⊕ α`, the matrix `B = hyperbolicBasis e c τ` satisfies
`Bᴴ * B = fromBlocks !![0, 1; 1, 0] 0 0 1` whenever `star c * c = -1` and `τ + star τ = 1`. -/
theorem conjTranspose_mul_hyperbolicBasis {κ α : Type*} [Fintype κ] [DecidableEq α]
    (e : κ ≃ Fin 2 ⊕ α) {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    (hyperbolicBasis e c τ)ᴴ * hyperbolicBasis e c τ = fromBlocks !![0, 1; 1, 0] 0 0 1 := by
  have : Fintype α :=
    Fintype.ofInjective (e.symm ∘ Sum.inr) (e.symm.injective.comp Sum.inr_injective)
  rw [hyperbolicBasis, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, conjTranspose_zero, conjTranspose_one]
  simp [conjTranspose_mul_hyperbolicBasisFinTwo hc hτ]

/-- Any finite type `κ` with `2 ≤ Fintype.card κ` admits a change-of-basis matrix
`B : Matrix κ (Fin 2 ⊕ Fin (Fintype.card κ - 2)) R` with
`Bᴴ * B = fromBlocks !![0, 1; 1, 0] 0 0 1` whenever `star c * c = -1` and `τ + star τ = 1`. -/
theorem exists_conjTranspose_mul_eq_fromBlocks_hyperbolic {κ : Type*} [Fintype κ]
    (hκ : 2 ≤ Fintype.card κ) {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    ∃ B : Matrix κ (Fin 2 ⊕ Fin (Fintype.card κ - 2)) R,
      Bᴴ * B = fromBlocks !![0, 1; 1, 0] 0 0 1 := by
  have hcard : Fintype.card κ = Fintype.card (Fin 2 ⊕ Fin (Fintype.card κ - 2)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hκ]
  exact ⟨hyperbolicBasis (Fintype.equivOfCardEq hcard) c τ,
    conjTranspose_mul_hyperbolicBasis _ hc hτ⟩

/-- If `kᴴ * H * k = 1` (an orthonormal family for a hermitian form `H`), then precomposing with
`hyperbolicBasis e c τ` transforms `H` to `fromBlocks !![0, 1; 1, 0] 0 0 1`. -/
theorem conjTranspose_mul_mul_hyperbolicBasis {m κ α : Type*} [Fintype m] [Fintype κ]
    [DecidableEq κ] [DecidableEq α] {H : Matrix m m R} {k : Matrix m κ R} (hk : kᴴ * H * k = 1)
    (e : κ ≃ Fin 2 ⊕ α) {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    (k * hyperbolicBasis e c τ)ᴴ * H * (k * hyperbolicBasis e c τ) =
      fromBlocks !![0, 1; 1, 0] 0 0 1 := by
  calc (k * hyperbolicBasis e c τ)ᴴ * H * (k * hyperbolicBasis e c τ)
      = (hyperbolicBasis e c τ)ᴴ * (kᴴ * H * k) * hyperbolicBasis e c τ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (hyperbolicBasis e c τ)ᴴ * hyperbolicBasis e c τ := by rw [hk, Matrix.mul_one]
    _ = fromBlocks !![0, 1; 1, 0] 0 0 1 := conjTranspose_mul_hyperbolicBasis e hc hτ

end Congruence

end Matrix
