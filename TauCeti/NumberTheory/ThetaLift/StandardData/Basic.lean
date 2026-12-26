/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.LinearAlgebra.Matrix.Determinant.RowCompletion
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UnimodularFrame.Semilocal
public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Basic
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

/-!
# Standard row and column data

For an integral matrix `s` with `b` rows and `b + a` columns, the standard row datum
at `x` is the inverse determinant character of the square matrix with rows `s, x`.
The standard column datum at `y` is the inverse determinant character of `s * y`; it needs no
splitting of the columns of `s`, and is defined for a matrix `s` of any shape.
Both are extended by zero from integral matrices to matrices over the ambient ring.
A multiplicative character of the integral subring already vanishes on nonunits.

These functions are partners: their values on the last rows of `k⁻¹` and the first
columns of `k` differ by the determinant character of `k`. Over a semilocal integral
subring, they are supported on blocks of invertible integral matrices. These
algebraic facts allow row data to be exchanged with column data in local theta integrals.

## References

The standard data and partner assertion follow [ShortProof], `lsernau/grh-lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`,
[grh/src/Lib/SiegelWeil/Tower/LineGaussSums.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/Tower/LineGaussSums.lean)
(`New.stdRowDatum`, `New.stdColDatum`, `New.areMatched_stdRowDatum_stdColDatum`).
Its column-support input is `New.IsValuationPair.exists_firstCols_iff` in
[grh/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/PartnerAlgebra.lean).
The proofs here are independent.

`Subring.standardRowDatum_fromCols_zero` computes the standard row datum of block rows `(x₀ | 0)`
through the standard column datum of `1`, and `Subring.standardColDatum_transpose` says that a
square standard column datum is invariant under transposition. They are adapted from the
finite-vector steps of `New.Exchange.namedVector_det_fromCols_eq_boxProd` and
`New.Exchange.stdColDatum_transpose_eq_stdDatum` in `src/New/Determinant/Exchange/LargeTriple.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; it descends from https://github.com/lsernau/grh-lean).

`Subring.standardColDatum_add_mul` is adapted from
`New.Exchange.IntegralFrame.stdColDatum_shear_of_isIntMatrix` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0).
-/

public section

noncomputable section

open Matrix

namespace Subring

variable {A C b a : Type*} [CommRing A] [CommGroupWithZero C]
  [Fintype b] [Fintype a] [DecidableEq b] [DecidableEq a]

/-- The standard row datum, extended by zero off integral matrices.
The first block of rows is `s`; its character is evaluated on the determinant of `s, x`. -/
def standardRowDatum (O : Subring A) (χ : MulChar O C) (s : Matrix b (b ⊕ a) O) :
    Matrix a (b ⊕ a) A → C :=
  Function.extend (fun M : Matrix a (b ⊕ a) O ↦ M.map Subtype.val)
    (fun x ↦ (χ (fromRows s x).det)⁻¹) 0

/-- The standard column datum of a `b × m` matrix `r`, extended by zero off integral matrices.
The determinant character vanishes unless `r * y` is invertible over `O`. -/
def standardColDatum {m : Type*} [Fintype m] (O : Subring A) (χ : MulChar O C) (r : Matrix b m O) :
    Matrix m b A → C :=
  Function.extend (fun M : Matrix m b O ↦ M.map Subtype.val) (fun y ↦ (χ (r * y).det)⁻¹) 0

variable {m : Type*} [Fintype m] (O : Subring A) (χ : MulChar O C) (s : Matrix b (b ⊕ a) O)
  (r : Matrix b m O)

/-- Unfold the standard row datum as extension by zero. -/
theorem standardRowDatum_def : O.standardRowDatum χ s =
    Function.extend (fun M : Matrix a (b ⊕ a) O ↦ M.map Subtype.val)
    (fun x ↦ (χ (fromRows s x).det)⁻¹) 0 :=
  (rfl)

/-- Unfold the standard column datum as extension by zero. -/
theorem standardColDatum_def : O.standardColDatum χ r =
    Function.extend (fun M : Matrix m b O ↦ M.map Subtype.val)
      (fun y ↦ (χ (r * y).det)⁻¹) 0 :=
  (rfl)

@[simp]
theorem standardRowDatum_map (x : Matrix a (b ⊕ a) O) :
    O.standardRowDatum χ s (x.map Subtype.val) = (χ (fromRows s x).det)⁻¹ :=
  (Matrix.map_injective O.subtype_injective).extend_apply _ _ x

@[simp]
theorem standardColDatum_map (y : Matrix m b O) :
    O.standardColDatum χ r (y.map Subtype.val) = (χ (r * y).det)⁻¹ :=
  (Matrix.map_injective O.subtype_injective).extend_apply _ _ y

/-- The row datum vanishes at a matrix with a nonintegral entry. -/
theorem standardRowDatum_eq_zero_of_not_integral {x : Matrix a (b ⊕ a) A}
    (hx : ¬ ∃ x₀ : Matrix a (b ⊕ a) O, x₀.map Subtype.val = x) :
    O.standardRowDatum χ s x = 0 :=
  Function.extend_apply' _ _ _ hx

open scoped Classical in
/-- The standard row datum at `x` is `χ⁻¹ det (s; x)` if `x` is integral, and `0` otherwise. -/
theorem standardRowDatum_eq_dite (x : Matrix a (b ⊕ a) A) :
    O.standardRowDatum χ s x = if h : ∀ i j, x i j ∈ O then
      (χ (fromRows s (of fun i j ↦ (⟨x i j, h i j⟩ : O))).det)⁻¹ else 0 := by
  split_ifs with h
  · have hx : (of fun i j ↦ (⟨x i j, h i j⟩ : O)).map Subtype.val = x := by
      ext
      simp
    rw [← O.standardRowDatum_map χ s, hx]
  · refine O.standardRowDatum_eq_zero_of_not_integral χ s fun ⟨x₀, hx₀⟩ ↦ h fun i j ↦ ?_
    rw [← hx₀]
    exact (x₀ i j).property

/-- The column datum vanishes at a matrix with a nonintegral entry. -/
theorem standardColDatum_eq_zero_of_not_integral {y : Matrix m b A}
    (hy : ¬ ∃ y₀ : Matrix m b O, y₀.map Subtype.val = y) :
    O.standardColDatum χ r y = 0 :=
  Function.extend_apply' _ _ _ hy

open scoped Classical in
/-- The standard column datum at `y` is `χ⁻¹ det (r y)` if `y` is integral, and `0` otherwise. -/
theorem standardColDatum_eq_dite (y : Matrix m b A) :
    O.standardColDatum χ r y = if h : ∀ i j, y i j ∈ O then
      (χ (r * of fun i j ↦ (⟨y i j, h i j⟩ : O)).det)⁻¹ else 0 := by
  split_ifs with h
  · have hy : (of fun i j ↦ (⟨y i j, h i j⟩ : O)).map Subtype.val = y := by
      ext
      simp
    rw [← O.standardColDatum_map χ r, hy]
  · refine O.standardColDatum_eq_zero_of_not_integral χ r fun ⟨y₀, hy₀⟩ ↦ h fun i j ↦ ?_
    rw [← hy₀]
    exact (y₀ i j).property

/-- Nonvanishing is precisely integrality and invertibility of the completed row matrix. -/
theorem standardRowDatum_ne_zero_iff {x : Matrix a (b ⊕ a) A} :
    O.standardRowDatum χ s x ≠ 0 ↔ ∃ x₀ : Matrix a (b ⊕ a) O,
      x₀.map Subtype.val = x ∧ IsUnit (fromRows s x₀).det := by
  constructor
  · intro hx
    obtain ⟨x₀, rfl⟩ := not_not.mp (mt
      (O.standardRowDatum_eq_zero_of_not_integral χ s) hx)
    rw [standardRowDatum_map, ne_eq, inv_eq_zero] at hx
    exact ⟨x₀, rfl, MulChar.apply_ne_zero_iff.mp hx⟩
  · rintro ⟨x₀, rfl, hx⟩
    rw [standardRowDatum_map, ne_eq, inv_eq_zero]
    exact MulChar.apply_ne_zero_iff.mpr hx

/-- Nonvanishing is precisely integrality and invertibility of the pairing matrix. -/
theorem standardColDatum_ne_zero_iff {y : Matrix m b A} :
    O.standardColDatum χ r y ≠ 0 ↔ ∃ y₀ : Matrix m b O,
      y₀.map Subtype.val = y ∧ IsUnit (r * y₀).det := by
  constructor
  · intro hy
    obtain ⟨y₀, rfl⟩ := not_not.mp (mt
      (O.standardColDatum_eq_zero_of_not_integral χ r) hy)
    rw [standardColDatum_map, ne_eq, inv_eq_zero] at hy
    exact ⟨y₀, rfl, MulChar.apply_ne_zero_iff.mp hy⟩
  · rintro ⟨y₀, rfl, hy⟩
    rw [standardColDatum_map, ne_eq, inv_eq_zero]
    exact MulChar.apply_ne_zero_iff.mpr hy

/-- A nonzero column datum has an integral left inverse. -/
theorem exists_leftInverse_of_standardColDatum_ne_zero {y : Matrix m b A}
    (hy : O.standardColDatum χ r y ≠ 0) :
    ∃ (y₀ : Matrix m b O) (t : Matrix b m O),
      y₀.map Subtype.val = y ∧ t * y₀ = 1 := by
  obtain ⟨y₀, hmap, hdet⟩ := (O.standardColDatum_ne_zero_iff χ r).mp hy
  exact ⟨y₀, (r * y₀)⁻¹ * r, hmap, by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hdet]⟩

/-- The standard row and column data satisfy the determinant matching identity. -/
theorem standardRowDatum_map_toRows₂_inv_eq_mul_standardColDatum
    (k : GeneralLinearGroup (b ⊕ a) O) :
    O.standardRowDatum χ s (((↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂).map Subtype.val) =
    χ (k : Matrix (b ⊕ a) (b ⊕ a) O).det *
      O.standardColDatum χ s (((k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁).map Subtype.val) := by
  rw [standardRowDatum_map, standardColDatum_map,
    ← det_fromRows_toRows₂_inv_mul_det s k, map_mul, _root_.mul_inv_rev]
  have hχ : χ (k : Matrix (b ⊕ a) (b ⊕ a) O).det ≠ 0 :=
    MulChar.apply_ne_zero_iff.mpr k.det.isUnit
  simp [hχ]

/-- Every point where the row datum is nonzero is the last rows of an integral inverse. -/
theorem exists_toRows₂_inv_eq_of_standardRowDatum_ne_zero {x : Matrix a (b ⊕ a) A}
    (hx : O.standardRowDatum χ s x ≠ 0) :
    ∃ k : GeneralLinearGroup (b ⊕ a) O,
      (((↑k⁻¹ : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂).map Subtype.val) = x := by
  obtain ⟨x₀, hmap, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ s).mp hx
  obtain ⟨g, hg⟩ := (isUnit_iff_isUnit_det (fromRows s x₀)).mpr hdet
  refine ⟨g⁻¹, ?_⟩
  simpa only [inv_inv, hg, toRows₂_fromRows] using hmap

/-- Over a semilocal ring every point where the column datum is nonzero is the first
columns of an integral invertible matrix. -/
theorem exists_toCols₁_eq_of_standardColDatum_ne_zero [Finite (MaximalSpectrum O)]
    {y : Matrix (b ⊕ a) b A} (hy : O.standardColDatum χ s y ≠ 0) :
    ∃ k : GeneralLinearGroup (b ⊕ a) O,
      (((k : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁).map Subtype.val) = y := by
  obtain ⟨y₀, t, hmap, ht⟩ := O.exists_leftInverse_of_standardColDatum_ne_zero χ s hy
  obtain ⟨k, hk⟩ := y₀.exists_toCols₁_eq_iff.mpr ⟨t, ht⟩
  exact ⟨k, (congrArg (fun M ↦ M.map Subtype.val) hk).trans hmap⟩

/-- Simultaneous right multiplication of the fixed and varying rows scales the datum
by the inverse determinant character. No invertibility hypothesis is needed. -/
theorem standardRowDatum_mul_right (x : Matrix a (b ⊕ a) O)
    (k : Matrix (b ⊕ a) (b ⊕ a) O) :
    O.standardRowDatum χ (s * k) ((x * k).map Subtype.val) =
      (χ k.det)⁻¹ * O.standardRowDatum χ s (x.map Subtype.val) := by
  simp only [standardRowDatum_map, ← fromRows_mul, det_mul, map_mul, _root_.mul_inv_rev]

/-- Right multiplication of the column frame scales the datum by the inverse
determinant character. No invertibility hypothesis is needed. -/
theorem standardColDatum_mul_right (y : Matrix m b O) (t : Matrix b b O) :
    O.standardColDatum χ r ((y * t).map Subtype.val) =
      (χ t.det)⁻¹ * O.standardColDatum χ r (y.map Subtype.val) := by
  simp only [standardColDatum_map, ← Matrix.mul_assoc, det_mul, map_mul, _root_.mul_inv_rev]

/-- The column datum of `r` at `P y` is the column datum of `r P` at `y`, for integral `P` and `y`
of any shapes. -/
theorem standardColDatum_mul_left {m' : Type*} [Fintype m'] (P : Matrix m m' O)
    (y : Matrix m' b O) :
    O.standardColDatum χ r ((P * y).map Subtype.val) =
      O.standardColDatum χ (r * P) (y.map Subtype.val) := by
  simp only [standardColDatum_map, Matrix.mul_assoc]

/-- Left multiplication of the fixed rows `r` by a square matrix `G` scales the column datum by
the inverse determinant character. No invertibility hypothesis is needed. -/
theorem standardColDatum_mul_fixed (G : Matrix b b O) (y : Matrix m b A) :
    O.standardColDatum χ (G * r) y = (χ G.det)⁻¹ * O.standardColDatum χ r y := by
  by_cases hy : ∃ y₀ : Matrix m b O, y₀.map Subtype.val = y
  · obtain ⟨y₀, rfl⟩ := hy
    simp only [standardColDatum_map, Matrix.mul_assoc, det_mul, map_mul, mul_inv]
  · rw [O.standardColDatum_eq_zero_of_not_integral χ _ hy,
      O.standardColDatum_eq_zero_of_not_integral χ _ hy, mul_zero]

variable {s} in
omit [DecidableEq a] in
/-- If `s v = 0` with `v` integral, the standard column datum of `s` is invariant under the shear
`y ↦ y + v s y`. -/
theorem standardColDatum_add_mul {v : Matrix (b ⊕ a) b O}
    (hv : s * v = 0) (y : Matrix (b ⊕ a) b A) :
    O.standardColDatum χ s (y + v.map Subtype.val * (s.map Subtype.val * y)) =
      O.standardColDatum χ s y := by
  -- the shear by `w` of an integral matrix is integral
  have hmap (w : Matrix (b ⊕ a) b O) (y₀ : Matrix (b ⊕ a) b O) :
      y₀.map Subtype.val + w.map Subtype.val * (s.map Subtype.val * y₀.map Subtype.val) =
        (y₀ + w * (s * y₀)).map Subtype.val := by
    ext i j
    simp [Matrix.mul_apply]
  by_cases hy : ∃ y₀ : Matrix (b ⊕ a) b O, y₀.map Subtype.val = y
  · obtain ⟨y₀, rfl⟩ := hy
    rw [hmap, standardColDatum_map, standardColDatum_map, Matrix.mul_add, ← Matrix.mul_assoc, hv,
      Matrix.zero_mul, add_zero]
  · rw [O.standardColDatum_eq_zero_of_not_integral χ s hy,
      O.standardColDatum_eq_zero_of_not_integral χ s]
    rintro ⟨y₁, hy₁⟩
    -- the shear by `-v` recovers `y`
    refine hy ⟨y₁ + -v * (s * y₁), ?_⟩
    have hsv : s.map Subtype.val * v.map Subtype.val = (0 : Matrix b b A) := by
      rw [← Matrix.map_val_mul, hv, Matrix.map_zero _ (ZeroMemClass.coe_zero O)]
    have hneg : (-v).map Subtype.val = -(v.map Subtype.val : Matrix (b ⊕ a) b A) := by
      ext
      simp
    rw [← hmap, hy₁, hneg, Matrix.mul_add (s.map Subtype.val), ← Matrix.mul_assoc (s.map _),
      hsv, Matrix.zero_mul, add_zero, Matrix.neg_mul, add_neg_cancel_right]

omit s in
/-- The row datum of the standard first rows takes value one on the standard last rows. -/
theorem standardRowDatum_one :
    O.standardRowDatum χ ((1 : Matrix (b ⊕ a) (b ⊕ a) O).toRows₁)
      (((1 : Matrix (b ⊕ a) (b ⊕ a) O).toRows₂).map Subtype.val) = 1 := by
  rw [standardRowDatum_map, fromRows_toRows, det_one, map_one, inv_one]

omit s in
/-- The column datum of the standard first rows takes value one on the standard first columns. -/
theorem standardColDatum_one :
    O.standardColDatum χ ((1 : Matrix (b ⊕ a) (b ⊕ a) O).toRows₁)
      (((1 : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁).map Subtype.val) = 1 := by
  have hrows : (1 : Matrix (b ⊕ a) (b ⊕ a) O).toRows₁ =
      (1 : Matrix (b ⊕ a) (b ⊕ a) O).submatrix (Function.Embedding.inl (β := a)) id := by
    ext i j
    rw [toRows₁_apply, submatrix_apply, Function.Embedding.inl_apply, id_eq]
  have hcols : (1 : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ =
      (1 : Matrix (b ⊕ a) (b ⊕ a) O).submatrix id (Function.Embedding.inl (β := a)) := by
    ext i j
    rw [toCols₁_apply, submatrix_apply, Function.Embedding.inl_apply, id_eq]
  have hprod : (1 : Matrix (b ⊕ a) (b ⊕ a) O).toRows₁ *
      (1 : Matrix (b ⊕ a) (b ⊕ a) O).toCols₁ = 1 := by
    rw [hrows, hcols]
    exact submatrix_one_mul_submatrix_one _
  rw [standardColDatum_map, hprod, det_one, map_one, inv_one]

/-- Standard row and column data are partners over a semilocal integral subring. -/
theorem areMatrixPartners_standardData [Finite (MaximalSpectrum O)] :
    O.AreMatrixPartners χ (O.standardRowDatum χ s) (O.standardColDatum χ s) :=
  ⟨fun _ ↦ O.exists_toRows₂_inv_eq_of_standardRowDatum_ne_zero χ s,
    (fun _ ↦ O.exists_toCols₁_eq_of_standardColDatum_ne_zero χ s),
    O.standardRowDatum_map_toRows₂_inv_eq_mul_standardColDatum χ s⟩

open scoped Classical in
/-- **The standard row datum of `(x₀ | 0)`.** For the first rows `(x₀ | 0)`, the standard row
datum of `M = (M₁ | M₂)` is `χ(det x₀)⁻¹` times the standard column datum of `1` at `M₂` if `M₁`
is integral, and `0` otherwise. -/
theorem standardRowDatum_fromCols_zero (x₀ : Matrix b b O) (M : Matrix a (b ⊕ a) A) :
    O.standardRowDatum χ (fromCols x₀ 0) M = if ∀ i j, M i (Sum.inl j) ∈ O then
      (χ x₀.det)⁻¹ * O.standardColDatum χ 1 (M.submatrix id Sum.inr) else 0 := by
  rw [standardRowDatum_eq_dite, standardColDatum_eq_dite]
  by_cases h₁ : ∀ i j, M i (Sum.inl j) ∈ O
  · by_cases h₂ : ∀ i j, M.submatrix id Sum.inr i j ∈ O
    · have h : ∀ i j, M i j ∈ O := fun i j ↦ by
        rcases j with j | j
        exacts [h₁ i j, h₂ i j]
      have h_blocks : fromRows (fromCols x₀ 0) (of fun i j ↦ (⟨M i j, h i j⟩ : O)) =
          fromBlocks x₀ 0 (of fun i j ↦ (⟨M i (Sum.inl j), h₁ i j⟩ : O))
            (of fun i j ↦ (⟨M.submatrix id Sum.inr i j, h₂ i j⟩ : O)) := by
        ext (i | i) (j | j) <;> simp
      rw [dite_eq_left h, ite_eq_left h₁, dite_eq_left h₂, h_blocks, det_fromBlocks_zero₁₂, map_mul,
        mul_inv, Matrix.one_mul]
    · have h : ¬ ∀ i j, M i j ∈ O := fun h ↦ h₂ fun i j ↦ h i _
      rw [dite_eq_right h, ite_eq_left h₁, dite_eq_right h₂, mul_zero]
  · have h : ¬ ∀ i j, M i j ∈ O := fun h ↦ h₁ fun i j ↦ h i _
    rw [dite_eq_right h, ite_eq_right h₁]

/-- A square standard column datum is invariant under transposition. -/
@[simp]
theorem standardColDatum_transpose (r : Matrix a a O) (N : Matrix a a A) :
    O.standardColDatum χ r Nᵀ = O.standardColDatum χ r N := by
  by_cases h : ∃ N₀ : Matrix a a O, N₀.map Subtype.val = N
  · obtain ⟨N₀, rfl⟩ := h
    rw [← transpose_map, standardColDatum_map, standardColDatum_map, det_mul, det_mul,
      det_transpose]
  · have hT : ¬ ∃ N₀ : Matrix a a O, N₀.map Subtype.val = Nᵀ := fun ⟨N₀, hN⟩ ↦
      h ⟨N₀ᵀ, by rw [transpose_map, hN, transpose_transpose]⟩
    rw [O.standardColDatum_eq_zero_of_not_integral χ r hT,
      O.standardColDatum_eq_zero_of_not_integral χ r h]


end Subring
