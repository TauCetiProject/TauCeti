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
`C = !![1, star τ; c, -(τ * c)]` (`TauCeti.hyperbolicBasisFinTwo c τ`) transforms the standard
hermitian form `1` into the hyperbolic plane `!![0, 1; 1, 0]`, i.e. `Cᴴ * C = !![0, 1; 1, 0]`,
and has unit determinant `-c`.

In any finite rank `≥ 2`, combining `C` on two coordinates with the identity on the remaining
coordinates produces a change-of-basis matrix `B` satisfying
`Bᴴ * B = Matrix.fromBlocks !![0, 1; 1, 0] 0 0 1` (`Equiv.conjTranspose_mul_hyperbolicBasis` and
`TauCeti.exists_conjTranspose_mul_eq_fromBlocks_hyperbolic`). At a finite place of a CM field this
splits off a hyperbolic plane from the standard hermitian form, enabling disintegration of volume
along its quadrics.

## Main definitions and results

* `TauCeti.hyperbolicBasisFinTwo`: the `2 × 2` change-of-basis matrix `!![1, star τ; c, -(τ * c)]`.
* `TauCeti.conjTranspose_mul_hyperbolicBasisFinTwo`: `Cᴴ * C = !![0, 1; 1, 0]` whenever
  `star c * c = -1` and `τ + star τ = 1`.
* `TauCeti.det_hyperbolicBasisFinTwo` and `TauCeti.isUnit_det_hyperbolicBasisFinTwo`: `det C = -c`,
  which is a unit whenever `star c * c = -1`.
* `TauCeti.hyperbolicBasisFinTwo_def`, `Equiv.hyperbolicBasis_def`, and the `@[simp]` entry
  lemmas `TauCeti.hyperbolicBasisFinTwo_apply_*` and `Equiv.hyperbolicBasis_symm_*`.
* `Equiv.hyperbolicBasis`: block-diagonal extension `(fromBlocks C 0 0 1).submatrix e id` along
  any equivalence `e : κ ≃ Fin 2 ⊕ α`.
* `Equiv.conjTranspose_mul_hyperbolicBasis`: `Bᴴ * B = fromBlocks !![0, 1; 1, 0] 0 0 1`.
* `TauCeti.exists_conjTranspose_mul_eq_fromBlocks_hyperbolic`: existence of a hyperbolic basis
  `B : Matrix κ (Fin 2 ⊕ Fin (Fintype.card κ - 2)) R` whenever `2 ≤ Fintype.card κ`.
* `TauCeti.conjTranspose_mul_mul_hyperbolicBasis`: precomposing an orthonormal family
  `kᴴ * H * k = 1` with `e.hyperbolicBasis c τ` transforms `H` to `fromBlocks !![0, 1; 1, 0] 0 0 1`.

## Provenance

Adapted and generalized (from `SemilocalField` / `IntegralPlace` to arbitrary `[CommRing R]`
`[StarRing R]`, adding the explicit `hyperbolicBasisFinTwo`, determinant/unit properties, and
equivalence-indexed `hyperbolicBasis`) from `New.Floors.IntegralPlace.exists_hyperbolic_basis` in
`grh/src/Lib/SiegelWeil/OneVector/StandardQuadrics.lean` of `lsernau/grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

/-- The `2 × 2` matrix `!![1, star τ; c, -(τ * c)]` sending the standard hermitian form `1` to the
hyperbolic plane `!![0, 1; 1, 0]` whenever `star c * c = -1` and `τ + star τ = 1`. -/
def hyperbolicBasisFinTwo {R : Type*} [Mul R] [One R] [Neg R] [Star R] (c τ : R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![1, star τ; c, -(τ * c)]

section Entries

variable {R : Type*} [One R] [Mul R] [Neg R] [Star R]

/-- The defining entries of `hyperbolicBasisFinTwo c τ`. -/
theorem hyperbolicBasisFinTwo_def (c τ : R) :
    hyperbolicBasisFinTwo c τ = !![1, star τ; c, -(τ * c)] := by
  rw [hyperbolicBasisFinTwo]

/-- The `(0, 0)` entry of `hyperbolicBasisFinTwo c τ` is `1`. -/
@[simp]
theorem hyperbolicBasisFinTwo_apply_zero_zero (c τ : R) : hyperbolicBasisFinTwo c τ 0 0 = 1 := by
  simp [hyperbolicBasisFinTwo]

/-- The `(0, 1)` entry of `hyperbolicBasisFinTwo c τ` is `star τ`. -/
@[simp]
theorem hyperbolicBasisFinTwo_apply_zero_one (c τ : R) :
    hyperbolicBasisFinTwo c τ 0 1 = star τ := by
  simp [hyperbolicBasisFinTwo]

/-- The `(1, 0)` entry of `hyperbolicBasisFinTwo c τ` is `c`. -/
@[simp]
theorem hyperbolicBasisFinTwo_apply_one_zero (c τ : R) : hyperbolicBasisFinTwo c τ 1 0 = c := by
  simp [hyperbolicBasisFinTwo]

/-- The `(1, 1)` entry of `hyperbolicBasisFinTwo c τ` is `-(τ * c)`. -/
@[simp]
theorem hyperbolicBasisFinTwo_apply_one_one (c τ : R) :
    hyperbolicBasisFinTwo c τ 1 1 = -(τ * c) := by
  simp [hyperbolicBasisFinTwo]

end Entries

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

end Congruence

end TauCeti

namespace Equiv

open TauCeti

/-- The block change-of-basis matrix placing `hyperbolicBasisFinTwo c τ` on the `Fin 2` block and
the identity on `α`, reindexed along `e : κ ≃ Fin 2 ⊕ α`. -/
def hyperbolicBasis {R κ α : Type*} [Zero R] [One R] [Mul R] [Neg R] [Star R] [DecidableEq α]
    (e : κ ≃ Fin 2 ⊕ α) (c τ : R) : Matrix κ (Fin 2 ⊕ α) R :=
  (fromBlocks (hyperbolicBasisFinTwo c τ) 0 0 1).submatrix e id

section BlockEntries

variable {R κ α : Type*} [Zero R] [One R] [Mul R] [Neg R] [Star R] [DecidableEq α]

/-- The defining block structure of `hyperbolicBasis e c τ`. -/
theorem hyperbolicBasis_def (e : κ ≃ Fin 2 ⊕ α) (c τ : R) :
    hyperbolicBasis e c τ = (fromBlocks (hyperbolicBasisFinTwo c τ) 0 0 1).submatrix e id := by
  rw [hyperbolicBasis]

/-- The entries of `hyperbolicBasis e c τ` are those of the block matrix at `e k`. -/
theorem hyperbolicBasis_apply (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (k : κ) (j : Fin 2 ⊕ α) :
    hyperbolicBasis e c τ k j = fromBlocks (hyperbolicBasisFinTwo c τ) 0 0 1 (e k) j := by
  rw [hyperbolicBasis_def, submatrix_apply, id]

/-- On the `Fin 2` block, `hyperbolicBasis e c τ` has the entries of
`hyperbolicBasisFinTwo c τ`. -/
@[simp]
theorem hyperbolicBasis_symm_inl_inl (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (i j : Fin 2) :
    hyperbolicBasis e c τ (e.symm (Sum.inl i)) (Sum.inl j) = hyperbolicBasisFinTwo c τ i j := by
  simp [hyperbolicBasis_apply]

/-- The upper-right block of `hyperbolicBasis e c τ` vanishes. -/
@[simp]
theorem hyperbolicBasis_symm_inl_inr (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (i : Fin 2) (b : α) :
    hyperbolicBasis e c τ (e.symm (Sum.inl i)) (Sum.inr b) = 0 := by
  simp [hyperbolicBasis_apply]

/-- The lower-left block of `hyperbolicBasis e c τ` vanishes. -/
@[simp]
theorem hyperbolicBasis_symm_inr_inl (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (a : α) (j : Fin 2) :
    hyperbolicBasis e c τ (e.symm (Sum.inr a)) (Sum.inl j) = 0 := by
  simp [hyperbolicBasis_apply]

/-- On the `α` block, `hyperbolicBasis e c τ` is the identity. -/
@[simp]
theorem hyperbolicBasis_symm_inr_inr (e : κ ≃ Fin 2 ⊕ α) (c τ : R) (a b : α) :
    hyperbolicBasis e c τ (e.symm (Sum.inr a)) (Sum.inr b) = (1 : Matrix α α R) a b := by
  simp [hyperbolicBasis_apply]

end BlockEntries

section Congruence

variable {R : Type*} [CommRing R] [StarRing R]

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

end Congruence

end Equiv

namespace TauCeti

section Congruence

variable {R : Type*} [CommRing R] [StarRing R]

/-- Any finite type `κ` with `2 ≤ Fintype.card κ` admits a change-of-basis matrix
`B : Matrix κ (Fin 2 ⊕ Fin (Fintype.card κ - 2)) R` with
`Bᴴ * B = fromBlocks !![0, 1; 1, 0] 0 0 1` whenever `star c * c = -1` and `τ + star τ = 1`. -/
theorem exists_conjTranspose_mul_eq_fromBlocks_hyperbolic {κ : Type*} [Fintype κ]
    (hκ : 2 ≤ Fintype.card κ) {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    ∃ B : Matrix κ (Fin 2 ⊕ Fin (Fintype.card κ - 2)) R,
      Bᴴ * B = fromBlocks !![0, 1; 1, 0] 0 0 1 := by
  have hcard : Fintype.card κ = Fintype.card (Fin 2 ⊕ Fin (Fintype.card κ - 2)) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hκ]
  exact ⟨Equiv.hyperbolicBasis (Fintype.equivOfCardEq hcard) c τ,
    Equiv.conjTranspose_mul_hyperbolicBasis _ hc hτ⟩

/-- If `kᴴ * H * k = 1` (an orthonormal family for a hermitian form `H`), then precomposing with
`hyperbolicBasis e c τ` transforms `H` to `fromBlocks !![0, 1; 1, 0] 0 0 1`. -/
theorem conjTranspose_mul_mul_hyperbolicBasis {m κ α : Type*} [Fintype m] [Fintype κ]
    [DecidableEq κ] [DecidableEq α] {H : Matrix m m R} {k : Matrix m κ R} (hk : kᴴ * H * k = 1)
    (e : κ ≃ Fin 2 ⊕ α) {c τ : R} (hc : star c * c = -1) (hτ : τ + star τ = 1) :
    (k * e.hyperbolicBasis c τ)ᴴ * H * (k * e.hyperbolicBasis c τ) =
      fromBlocks !![0, 1; 1, 0] 0 0 1 := by
  calc (k * e.hyperbolicBasis c τ)ᴴ * H * (k * e.hyperbolicBasis c τ)
      = (e.hyperbolicBasis c τ)ᴴ * (kᴴ * H * k) * e.hyperbolicBasis c τ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = (e.hyperbolicBasis c τ)ᴴ * e.hyperbolicBasis c τ := by rw [hk, Matrix.mul_one]
    _ = fromBlocks !![0, 1; 1, 0] 0 0 1 := e.conjTranspose_mul_hyperbolicBasis hc hτ

end Congruence

end TauCeti
