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
# Matrices preserving a coordinate subspace

Let `p` be a decidable predicate on the indices `n` of `R^n` and
`K = (1 : Matrix n n R).submatrix id val` the inclusion of the coordinates `{i // p i}`. A square
matrix `M` maps the span of these coordinates to itself when its entries `(i, l)` with `¬p i` and
`p l` vanish, and then `M K = K M₊`, where `M₊` is the block of `M` on `{i // p i}`. A matrix
whose rows outside `p` vanish is `K` times its rows in `p`. These identities are read through an
invertible change of coordinates `x`, as used for adelic frames: if `x G x⁻¹` preserves the
coordinate subspace, then `G` acts on the frame `x⁻¹ K` by the block `(x G x⁻¹)₊`.

For integer weights `wt : n → ℤ` and the coordinates of positive weight: if `A` agrees with `C` in
the columns of positive weight and `C` is the identity at the entries `(i, l)` with
`wt i ≤ min 0 (wt l)`, then `A` preserves the coordinates of positive weight and its block there
has determinant `det C`.

## Main results

* `Matrix.submatrix_one_subtype_mul_apply`: the entries of `K B`.
* `Matrix.submatrix_one_subtype_mulVec_apply`: the entries of `K b` for a vector `b`.
* `Matrix.range_mulVecLin_submatrix_one_subtype`: the range of `K` consists of the vectors that
  vanish outside `p`.
* `Matrix.mul_submatrix_one_subtype`: `M K = K M₊` when `M` preserves the coordinate subspace.
* `Matrix.submatrix_one_subtype_mul_submatrix`: a matrix whose rows outside `p` vanish is `K`
  times its rows in `p`.
* `Matrix.mul_inv_mul_submatrix_one_subtype`,
  `Matrix.mul_inv_mul_mul_eq_mul_add_submatrix_one_subtype_mul`: the same identities through a
  change of coordinates `x`.
* `Matrix.apply_eq_zero_of_posWeight_of_eq_one_of_wt_le_min`,
  `Matrix.det_submatrix_posWeight_of_eq_one_of_wt_le_min`: the weight criterion above.

## References

Ported from `New.Seesaw.kAdelic_mul_submatrix`, `New.Seesaw.actsOnFrame_submatrix_ratCoordMatrix`
and the private `New.Seesaw.det_submatrix_of_hasDegreeGe` in
`src/Lib/Weil/Periods/ConstantTerm.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the identities are stated for the
adelic frames of a space and the coordinates of positive weight; here they hold over any ring and
for any coordinate subspace.
-/

public section

namespace Matrix

variable {n n₀ m R : Type*} [Fintype n] [DecidableEq n] {p : n → Prop} [DecidablePred p]

section Semiring

variable [NonAssocSemiring R]

/-- The entry `(i, j)` of `K B`, for the inclusion `K` of the coordinates `{i // p i}`, is the
entry `(i, j)` of `B` if `p i` and `0` otherwise. -/
theorem submatrix_one_subtype_mul_apply {B : Matrix {i // p i} m R} (i : n) (j : m) :
    ((1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) * B) i j =
      if h : p i then B ⟨i, h⟩ j else 0 := by
  rw [Matrix.mul_apply]
  simp only [submatrix_apply, id_eq, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun k _ hk ↦ ite_eq_right fun h ↦ hk (Subtype.ext h.symm))
      (by simp)]
    simp
  · exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h : i = k.val ↦ hi (h ▸ k.property)

/-- The entry `i` of `K b`, for the inclusion `K` of the coordinates `{i // p i}`, is the entry `i`
of the vector `b` if `p i` and `0` otherwise. -/
theorem submatrix_one_subtype_mulVec_apply (b : {i // p i} → R) (i : n) :
    ((1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *ᵥ b) i =
      if h : p i then b ⟨i, h⟩ else 0 := by
  -- This is the previous lemma for the matrix with the single column `b`.
  have h := submatrix_one_subtype_mul_apply (B := replicateCol Unit b) i ()
  simpa only [← replicateCol_mulVec, replicateCol_apply] using h

/-- If `M` preserves the coordinates `{i // p i}`, that is `M i l = 0` whenever `¬p i` and `p l`,
then `M K = K M₊` for the inclusion `K` of these coordinates and the block `M₊` of `M` on them. -/
theorem mul_submatrix_one_subtype {M : Matrix n n R}
    (hM : ∀ i l, ¬p i → p l → M i l = 0) :
    M * (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) =
      (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *
        M.submatrix Subtype.val Subtype.val := by
  ext i l
  -- `M K` is the submatrix of `M` on the columns in `p`, by Mathlib's `mul_submatrix_one`.
  refine (congrFun (congrFun (mul_submatrix_one (Equiv.refl n) Subtype.val M) i) l).trans ?_
  rw [submatrix_one_subtype_mul_apply]
  split_ifs with hi
  · -- The value of `⟨i, hi⟩ : {i // p i}` is `i`.
    rfl
  · exact hM i l hi l.property

/-- A matrix `B` whose rows outside `p` vanish is `K B₊`, for the inclusion `K` of the coordinates
`{i // p i}` and the rows `B₊` of `B` in `p`. -/
theorem submatrix_one_subtype_mul_submatrix {B : Matrix n m R} (hB : ∀ i j, ¬p i → B i j = 0) :
    (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *
        B.submatrix Subtype.val id = B := by
  ext i j
  rw [submatrix_one_subtype_mul_apply]
  split_ifs with hi
  · rw [submatrix_apply, id_eq]
  · exact (hB i j hi).symm

/-- Extending the selected rows by zero recovers a matrix exactly when its excluded rows vanish. -/
theorem submatrix_one_subtype_mul_submatrix_iff {B : Matrix n m R} :
    (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *
        B.submatrix Subtype.val id = B ↔ ∀ i j, ¬p i → B i j = 0 := by
  refine ⟨?_, submatrix_one_subtype_mul_submatrix⟩
  intro h i j hi
  rw [← congrFun₂ h i j, submatrix_one_subtype_mul_apply, dite_eq_right hi]

end Semiring

section CommSemiring

variable [CommSemiring R]

/-- The span of the coordinate vectors with index in `p` consists of the vectors that vanish outside
`p`. -/
theorem range_mulVecLin_submatrix_one_subtype :
    LinearMap.range ((1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n)).mulVecLin =
      Submodule.pi {i | ¬p i} fun _ ↦ ⊥ := by
  ext v
  simp only [LinearMap.mem_range, mulVecLin_apply, Submodule.mem_pi, Set.mem_ofPred_eq,
    Submodule.mem_bot]
  constructor
  · rintro ⟨b, rfl⟩ i hi
    rw [submatrix_one_subtype_mulVec_apply, dite_eq_right hi]
  · refine fun h ↦ ⟨fun i ↦ v i, funext fun i ↦ ?_⟩
    rw [submatrix_one_subtype_mulVec_apply]
    split_ifs with hi
    · rfl
    · exact (h i hi).symm

end CommSemiring

section CommRing

variable [CommRing R]

/-- If `x G x⁻¹` preserves the coordinates `{i // p i}`, then `G` acts on the frame `x⁻¹ K` by the
block `(x G x⁻¹)₊`: `G (x⁻¹ K) = (x⁻¹ K) (x G x⁻¹)₊`. -/
theorem mul_inv_mul_submatrix_one_subtype (x : GL n R) (G : Matrix n n R)
    (h : ∀ i l, ¬p i → p l → ((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹) i l = 0) :
    G * ((x : Matrix n n R)⁻¹ * (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n)) =
      (x : Matrix n n R)⁻¹ * (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *
        ((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹).submatrix Subtype.val Subtype.val := by
  rw [Matrix.mul_assoc (x : Matrix n n R)⁻¹, ← mul_submatrix_one_subtype h]
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnits_det_units x), Matrix.one_mul]

/-- If the rows outside `p` of `Δ = (x G x⁻¹) ι - ι (x₀ G₀ x₀⁻¹)` vanish, then `G` moves the frame
`x⁻¹ ι x₀` to `(x⁻¹ ι x₀) G₀` up to the frame `x⁻¹ K`:
`G (x⁻¹ ι x₀) = (x⁻¹ ι x₀) G₀ + (x⁻¹ K) (Δ₊ x₀)`, with `Δ₊` the rows of `Δ` in `p`. -/
theorem mul_inv_mul_mul_eq_mul_add_submatrix_one_subtype_mul [Fintype n₀] [DecidableEq n₀]
    (x : GL n R) (x₀ : GL n₀ R) (G : Matrix n n R) (G₀ : Matrix n₀ n₀ R) (ι : Matrix n n₀ R)
    (h : ∀ i j, ¬p i → ((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹ * ι -
      ι * ((x₀ : Matrix n₀ n₀ R) * G₀ * (x₀ : Matrix n₀ n₀ R)⁻¹)) i j = 0) :
    G * ((x : Matrix n n R)⁻¹ * (ι * (x₀ : Matrix n₀ n₀ R))) =
      (x : Matrix n n R)⁻¹ * (ι * (x₀ : Matrix n₀ n₀ R)) * G₀ +
        (x : Matrix n n R)⁻¹ * (1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n) *
          (((x : Matrix n n R) * G * (x : Matrix n n R)⁻¹ * ι -
            ι * ((x₀ : Matrix n₀ n₀ R) * G₀ * (x₀ : Matrix n₀ n₀ R)⁻¹)).submatrix
              Subtype.val id * (x₀ : Matrix n₀ n₀ R)) := by
  rw [Matrix.mul_assoc (x : Matrix n n R)⁻¹
      ((1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n)),
    ← Matrix.mul_assoc ((1 : Matrix n n R).submatrix id (Subtype.val : {i // p i} → n)),
    submatrix_one_subtype_mul_submatrix h]
  -- Expand `Δ`; the terms of `ι G₀` cancel and `x⁻¹ (x G x⁻¹) ι x₀ = G x⁻¹ ι x₀`.
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnits_det_units x₀), Matrix.mul_one]
  simp only [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnits_det_units x), Matrix.one_mul]
  abel

end CommRing

variable {wt : n → ℤ}

omit [Fintype n] in
/-- If `A` agrees with `C` in the columns of positive weight and `C` is the identity at the entries
`(i, l)` with `wt i ≤ min 0 (wt l)`, then `A` preserves the coordinates of positive weight:
`A i l = 0` whenever `wt i ≤ 0 < wt l`. -/
theorem apply_eq_zero_of_posWeight_of_eq_one_of_wt_le_min [Zero R] [One R] {A C : Matrix n n R}
    (hAC : ∀ i l, 0 < wt l → A i l = C i l)
    (hC : ∀ i l, wt i ≤ 0 → wt i ≤ wt l → C i l = (1 : Matrix n n R) i l) {i l : n}
    (hi : wt i ≤ 0) (hl : 0 < wt l) : A i l = 0 := by
  rw [hAC i l hl, hC i l hi (by omega), one_apply_ne (ne_of_apply_ne wt (by omega))]

/-- If `A` agrees with `C` in the columns of positive weight and `C` is the identity at the entries
`(i, l)` with `wt i ≤ min 0 (wt l)`, then the block of `A` in positive weights has determinant
`det C`. -/
theorem det_submatrix_posWeight_of_eq_one_of_wt_le_min [CommRing R] {A C : Matrix n n R}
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
          (hAC i l hl).symm.trans (apply_eq_zero_of_posWeight_of_eq_one_of_wt_le_min hAC hC
            (not_lt.1 hi) hl), h_low, mul_one]

end Matrix
