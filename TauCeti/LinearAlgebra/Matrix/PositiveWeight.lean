/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Matrices preserving the coordinates of positive weight

Let `wt : n → ℤ` be weights on the indices of `R^n`, for a commutative ring `R`, and let
`K = (1 : Matrix n n R).submatrix id val` be the inclusion of the coordinates of positive weight
`{i // 0 < wt i}`. A square matrix `M` maps the span of these coordinates to itself exactly when
its entries `(i, l)` with `wt i ≤ 0 < wt l` vanish, and then `M K = K M₊`, where `M₊` is the block
of `M` in positive weights. A matrix whose rows of weight `≤ 0` vanish is `K` times its rows of
positive weight. These identities are read through an invertible change of coordinates `x`, as
used for adelic frames: if `x G x⁻¹` preserves the coordinates of positive weight, then `G`
acts on the frame `x⁻¹ K` by the block `(x G x⁻¹)₊`.

## Main results

* `Matrix.submatrix_one_posWeight_mul_apply`: the entries of `K B`.
* `Matrix.mul_submatrix_one_posWeight`: `M K = K M₊` when `M` preserves the coordinates of
  positive weight.
* `Matrix.submatrix_one_posWeight_mul_submatrix`: a matrix whose rows of weight `≤ 0` vanish is
  `K` times its rows of positive weight.
* `Matrix.mul_inv_mul_submatrix_one_posWeight`,
  `Matrix.mul_inv_mul_mul_eq_add_of_posWeight`: the same identities through a change of
  coordinates `x`.
* `Matrix.apply_eq_zero_of_posWeight_of_unitriangular`,
  `Matrix.det_submatrix_posWeight_of_unitriangular`: if `A` agrees with `C` in the columns of
  positive weight and `C` is the identity at the entries `(i, l)` with `wt i ≤ min 0 (wt l)`, then
  `A` preserves the coordinates of positive weight and its block there has determinant `det C`.

## References

Ported from `New.Seesaw.kAdelic_mul_submatrix`, `New.Seesaw.actsOnFrame_submatrix_ratCoordMatrix`
and the private `New.Seesaw.det_submatrix_of_hasDegreeGe` in
`src/Lib/Weil/Periods/ConstantTerm.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the identities are stated for the
adelic frames of a space; here they hold over any commutative ring.
-/

public section

namespace Matrix

variable {n n₀ m R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {wt : n → ℤ}

/-- The entry `(i, j)` of `K B`, for the inclusion `K` of the coordinates of positive weight, is
the entry `(i, j)` of `B` if `i` has positive weight and `0` otherwise. -/
theorem submatrix_one_posWeight_mul_apply {B : Matrix {i // 0 < wt i} m R} (i : n) (j : m) :
    ((1 : Matrix n n R).submatrix id (Subtype.val : {i // 0 < wt i} → n) * B) i j =
      if h : 0 < wt i then B ⟨i, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  simp only [submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hk ↦ ite_eq_right fun h ↦ hk (Subtype.ext h.symm))
      (by simp)]
    simp
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h : i = k.val ↦ hi (h ▸ k.property)

/-- If `M` preserves the coordinates of positive weight, that is `M i l = 0` whenever
`wt i ≤ 0 < wt l`, then `M K = K M₊` for the inclusion `K` of these coordinates and the block `M₊`
of `M` in positive weights. -/
theorem mul_submatrix_one_posWeight {M : Matrix n n R}
    (hM : ∀ i l, wt i ≤ 0 → 0 < wt l → M i l = 0) :
    M * (1 : Matrix n n R).submatrix id (Subtype.val : {i // 0 < wt i} → n) =
      (1 : Matrix n n R).submatrix id (Subtype.val : {i // 0 < wt i} → n) *
        M.submatrix Subtype.val Subtype.val := by
  ext i l
  have h_left : (M * (1 : Matrix n n R).submatrix id Subtype.val) i l = M i l := by
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h_left, submatrix_one_posWeight_mul_apply]
  split_ifs with hi
  · rfl
  · exact hM i l (not_lt.1 hi) l.property

/-- A matrix `B` whose rows of weight `≤ 0` vanish is `K B₊`, for the inclusion `K` of the
coordinates of positive weight and the rows `B₊` of `B` of positive weight. -/
theorem submatrix_one_posWeight_mul_submatrix {B : Matrix n m R}
    (hB : ∀ i j, wt i ≤ 0 → B i j = 0) :
    (1 : Matrix n n R).submatrix id (Subtype.val : {i // 0 < wt i} → n) *
        B.submatrix Subtype.val id = B := by
  ext i j
  rw [submatrix_one_posWeight_mul_apply]
  split_ifs with hi
  · rfl
  · exact (hB i j (not_lt.1 hi)).symm

/-- If `x G x⁻¹` preserves the coordinates of positive weight, then `G` acts on the frame
`x⁻¹ K` by the block `(x G x⁻¹)₊`: `G (x⁻¹ K) = (x⁻¹ K) (x G x⁻¹)₊`. -/
theorem mul_inv_mul_submatrix_one_posWeight (x : GL n R) (G : Matrix n n R)
    (h : ∀ i l, wt i ≤ 0 → 0 < wt l → ((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹) i l = 0) :
    G * ((x : Matrix n n R)⁻¹ *
        (1 : Matrix n n R).submatrix id (Subtype.val : {i // 0 < wt i} → n)) =
      (x : Matrix n n R)⁻¹ *
          (1 : Matrix n n R).submatrix id (Subtype.val : {i // 0 < wt i} → n) *
        ((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹).submatrix Subtype.val Subtype.val := by
  have hx : (x : Matrix n n R)⁻¹ * x = 1 := by
    rw [← coe_units_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Matrix.mul_assoc (x : Matrix n n R)⁻¹, ← mul_submatrix_one_posWeight h]
  simp only [← Matrix.mul_assoc, hx, Matrix.one_mul]

/-- If the rows of weight `≤ 0` of `Δ = (x G x⁻¹) ι - ι (x₀ G₀ x₀⁻¹)` vanish, then `G` moves the
frame `x⁻¹ ι x₀` to `(x⁻¹ ι x₀) G₀` up to the frame `x⁻¹ K`:
`G (x⁻¹ ι x₀) = (x⁻¹ ι x₀) G₀ + (x⁻¹ K) (Δ₊ x₀)`, with `Δ₊` the rows of `Δ` of positive weight. -/
theorem mul_inv_mul_mul_eq_add_of_posWeight [Fintype n₀] [DecidableEq n₀] (x : GL n R)
    (x₀ : GL n₀ R) (G : Matrix n n R) (G₀ : Matrix n₀ n₀ R) (ι : Matrix n n₀ R)
    (h : ∀ i j, wt i ≤ 0 → ((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹ * ι -
      ι * ((x₀ : Matrix n₀ n₀ R) * G₀ * (x₀ : Matrix n₀ n₀ R)⁻¹)) i j = 0) :
    G * ((x : Matrix n n R)⁻¹ * (ι * (x₀ : Matrix n₀ n₀ R))) =
      (x : Matrix n n R)⁻¹ * (ι * (x₀ : Matrix n₀ n₀ R)) * G₀ +
        (x : Matrix n n R)⁻¹ * (1 : Matrix n n R).submatrix id (Subtype.val : {i // 0 < wt i} → n) *
          (((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹ * ι -
            ι * ((x₀ : Matrix n₀ n₀ R) * G₀ * (x₀ : Matrix n₀ n₀ R)⁻¹)).submatrix
              Subtype.val id * (x₀ : Matrix n₀ n₀ R)) := by
  have hx : (x : Matrix n n R)⁻¹ * x = 1 := by rw [← coe_units_inv, ← Units.val_mul,
    inv_mul_cancel, Units.val_one]
  have hx₀ : (x₀ : Matrix n₀ n₀ R)⁻¹ * x₀ = 1 := by rw [← coe_units_inv, ← Units.val_mul,
    inv_mul_cancel, Units.val_one]
  rw [Matrix.mul_assoc (x : Matrix n n R)⁻¹
      ((1 : Matrix n n R).submatrix id (Subtype.val : {i // 0 < wt i} → n)),
    ← Matrix.mul_assoc ((1 : Matrix n n R).submatrix id (Subtype.val : {i // 0 < wt i} → n)),
    submatrix_one_posWeight_mul_submatrix h]
  -- Expand `Δ`; the terms of `ι G₀` cancel and `x⁻¹ (x G x⁻¹) ι x₀ = G x⁻¹ ι x₀`.
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hx₀, Matrix.mul_one]
  simp only [← Matrix.mul_assoc, hx, Matrix.one_mul]
  abel

omit [Fintype n] in
/-- If `A` agrees with `C` in the columns of positive weight and `C` is the identity at the entries
`(i, l)` with `wt i ≤ min 0 (wt l)`, then `A` preserves the coordinates of positive weight:
`A i l = 0` whenever `wt i ≤ 0 < wt l`. -/
theorem apply_eq_zero_of_posWeight_of_unitriangular {A C : Matrix n n R}
    (hAC : ∀ i l, 0 < wt l → A i l = C i l)
    (hC : ∀ i l, wt i ≤ 0 → wt i ≤ wt l → C i l = (1 : Matrix n n R) i l) {i l : n}
    (hi : wt i ≤ 0) (hl : 0 < wt l) : A i l = 0 := by
  rw [hAC i l hl, hC i l hi (by omega), one_apply_ne (ne_of_apply_ne wt (by omega))]

/-- If `A` agrees with `C` in the columns of positive weight and `C` is the identity at the entries
`(i, l)` with `wt i ≤ min 0 (wt l)`, then the block of `A` in positive weights has determinant
`det C`. -/
theorem det_submatrix_posWeight_of_unitriangular {A C : Matrix n n R}
    (hAC : ∀ i l, 0 < wt l → A i l = C i l)
    (hC : ∀ i l, wt i ≤ 0 → wt i ≤ wt l → C i l = (1 : Matrix n n R) i l) :
    (A.submatrix (Subtype.val : {i // 0 < wt i} → n) Subtype.val).det = C.det := by
  -- `C` is block triangular, with a unitriangular block in weights `≤ 0`.
  have h_low : (C.toBlock (¬0 < wt ·) (¬0 < wt ·)).det = 1 :=
    det_eq_one_of_apply_eq_ite_of_le (fun i ↦ wt i.val) fun a b hab ↦ by
      rw [toBlock_apply, hC a b (not_lt.1 a.property) hab, Matrix.one_apply]
      simp [Subtype.ext_iff]
  calc (A.submatrix (Subtype.val : {i // 0 < wt i} → n) Subtype.val).det
      = (C.toBlock (0 < wt ·) (0 < wt ·)).det :=
        congrArg det (Matrix.ext fun i l ↦ hAC i l l.property)
    _ = C.det := by
        rw [twoBlockTriangular_det C (0 < wt ·) fun i hi l hl ↦
          (hAC i l hl).symm.trans (apply_eq_zero_of_posWeight_of_unitriangular hAC hC
            (not_lt.1 hi) hl), h_low, mul_one]

end Matrix
