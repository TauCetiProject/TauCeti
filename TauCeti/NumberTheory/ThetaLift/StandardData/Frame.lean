/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IntegralFrame
public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks

/-!
# Standard row data in integral frames

Let `O` be a subring of a commutative ring `A` and `χ` a multiplicative character of `O`. The
standard row datum of an integral `b × (b + a)` matrix `s` sends `x` to `χ⁻¹ det (s; x)` when `x`
is integral, and to `0` otherwise (`Subring.standardRowDatum`). This file records how it behaves
under integral changes of frame, and evaluates it on block triangular matrices.

* Changing the coordinates of the columns by an integral invertible `P`, and those of the rows of
  `x` by an integral invertible `G`, multiplies the datum by the constant `χ⁻¹ (det (P (1 ⊕ G)))`.
* When the rows of `x` are a line `k`, a core `m` and a line `l`, the columns are `b`, a line `k`,
  the core `m` and a line `l`, and `x` is block upper triangular in the order `k, (b, m), l`, the
  datum of `s = (y_b, 0, y_m, 0)` at `x` is `χ⁻¹ (c₁) χ⁻¹ (c₃)` times the datum of `y` at the core
  block `(Y_b, Y_m)` of `x`, where `c₁`, `c₃` are the diagonal entries of `x` on the two lines,
  provided the other entries of the two lines and of the core rows are integral; otherwise it is
  `0`.
* If `s` is the block `L^∨` of dual rows of an integral frame `(K | I | L)`
  (`TauCeti.IntegralFrame`), the datum is, up to the value of `χ` at a unit, the function
  `x ↦ χ⁻¹ (det (x (K | I)))` on integral `x`, extended by zero.

## Main definitions

* `Subring.invExtend`: the inverse `χ⁻¹` of a character of `O`, extended by zero to `A`.

## Main results

* `Subring.standardRowDatum_mul_mul`: the datum in new frames of the rows and columns.
* `Subring.standardRowDatum_triangular`: the datum at a block triangular matrix.
* `Subring.exists_standardRowDatum_eq_stdDatum`: the datum of a block of an integral frame.
* `Subring.standardRowDatum_submatrix_eq_stdDatum`: the same for a frame whose coordinates are
  ordered by `σ : p ⊕ a ≃ m`, for a given value of the unit.
* `Subring.standardRowDatum_submatrix_symm_eq_ite`: the datum of `y` at `w` as the function
  `w ↦ χ⁻¹ (det (yᵀ | wᵀ))` on integral `w`.
* `Subring.exists_mul_fromCols_mul_eq_one_of_standardRowDatum_ne_zero`: on the support of the datum
  of the block `L^∨`, the matrix `x (K | I)` has a right inverse.

## References

These are the steps `New.Exchange.stdColDatum_one_mul_mul` and
`New.Exchange.mul_stdColDatum_triangularForm` of the computation of the terms along a line on
standard data, `New.Exchange.exists_lineTerm_localDatum`, in
`src/Lib/SiegelWeil/Tower/LineGaussSums.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There they are stated for the column datum
`χ⁻¹ det` of square matrices over a semilocal field, with one order of the blocks for each of the
two terms along the line; here they are stated for the row datum over any subring, and one
triangular shape covers both terms.

The datum of a block of an integral frame is adapted from
`New.Exchange.IntegralFrame.exists_stdRowDatum_eq_stdDatum` in
`src/New/Determinant/Exchange/StableSpacesStandardData.lean` of the same repository and commit,
where the constant is only known to have absolute value one; here it is identified.
-/

public section

noncomputable section

open Matrix

namespace Subring

variable {A C : Type*} [CommRing A] [CommGroupWithZero C] (O : Subring A) (χ : MulChar O C)

/-! ### The inverse character extended by zero -/

/-- The inverse `χ⁻¹` of a character of `O`, extended by zero from `O` to `A`. -/
def invExtend : A → C :=
  Function.extend Subtype.val (fun x : O ↦ (χ x)⁻¹) 0

/-- Unfold `invExtend` as extension by zero. -/
theorem invExtend_def : O.invExtend χ = Function.extend Subtype.val (fun x : O ↦ (χ x)⁻¹) 0 :=
  (rfl)

/-- `invExtend` is `χ⁻¹` on `O`. For `simp`, this is `invExtend_of_mem`. -/
theorem invExtend_coe (x : O) : O.invExtend χ x = (χ x)⁻¹ :=
  Subtype.val_injective.extend_apply _ _ x

/-- `invExtend` is `χ⁻¹` at an element of `A` lying in `O`. -/
@[simp]
theorem invExtend_of_mem {x : A} (hx : x ∈ O) : O.invExtend χ x = (χ ⟨x, hx⟩)⁻¹ :=
  invExtend_coe O χ ⟨x, hx⟩

/-- `invExtend` vanishes off `O`. -/
@[simp]
theorem invExtend_of_notMem {x : A} (hx : x ∉ O) : O.invExtend χ x = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, rfl⟩
  exact hx y.property

/-- `invExtend` is nonzero exactly at the units of `O`. -/
theorem invExtend_ne_zero_iff {x : A} : O.invExtend χ x ≠ 0 ↔ ∃ u : O, ↑u = x ∧ IsUnit u := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hx : x ∈ O
    · refine ⟨⟨x, hx⟩, rfl, ?_⟩
      by_contra hu
      exact h (by rw [invExtend_of_mem O χ hx, χ.map_nonunit hu, _root_.inv_zero])
    · exact absurd (invExtend_of_notMem O χ hx) h
  · rintro ⟨u, rfl, hu⟩
    rw [invExtend_coe]
    exact inv_ne_zero (hu.map χ).ne_zero

/-! ### Change of frames -/

variable {b a a' : Type*} [Fintype b] [Fintype a] [Fintype a'] [DecidableEq b] [DecidableEq a]
  [DecidableEq a'] (s : Matrix b (b ⊕ a) O)

/-- **The standard row datum in new frames.** Let `P` be integral with an integral right inverse
`P'`, and `G` integral with an integral inverse `G'`. Changing the frame of the columns by `P` and
that of the rows of `x` by `G` multiplies the datum by the constant `χ⁻¹ (det (P (1 ⊕ G)))`:
`Φ_{s P}(G x P) = χ⁻¹ (det (P (1 ⊕ G))) Φ_s(x)`. -/
theorem standardRowDatum_mul_mul {P : Matrix (b ⊕ a) (b ⊕ a') O}
    {P' : Matrix (b ⊕ a') (b ⊕ a) O} (hPP' : P * P' = 1) {G : Matrix a' a O} {G' : Matrix a a' O}
    (hGG' : G * G' = 1) (hG'G : G' * G = 1) (x : Matrix a (b ⊕ a) A) :
    O.standardRowDatum χ (s * P) (G.map Subtype.val * x * P.map Subtype.val) =
      (χ (P * fromBlocks 1 0 0 G).det)⁻¹ * O.standardRowDatum χ s x := by
  by_cases hx : ∃ x₀ : Matrix a (b ⊕ a) O, x₀.map Subtype.val = x
  · obtain ⟨x₀, rfl⟩ := hx
    have h_map : G.map Subtype.val * x₀.map Subtype.val * P.map Subtype.val =
        (G * x₀ * P).map Subtype.val := by
      rw [map_val_mul, map_val_mul]
    -- `(s P; G x P) = (1 ⊕ G) (s; x) P`, and `1 ⊕ G` has the inverse `1 ⊕ G'`.
    have h_rows : fromRows (s * P) (G * x₀ * P) = fromBlocks 1 0 0 G * fromRows s x₀ * P := by
      simp [fromBlocks_mul_fromRows, fromRows_mul]
    have h_inv :
        fromBlocks (1 : Matrix b b O) 0 0 G * fromBlocks (1 : Matrix b b O) 0 0 G' = 1 := by
      rw [fromBlocks_multiply]
      simp [hGG']
    have h_inv' :
        fromBlocks (1 : Matrix b b O) 0 0 G' * fromBlocks (1 : Matrix b b O) 0 0 G = 1 := by
      rw [fromBlocks_multiply]
      simp [hG'G]
    -- Rotating `1 ⊕ G` past its inverse: `det ((1 ⊕ G) (s; x) P) = det (s; x) det (P (1 ⊕ G))`.
    have h_det : (fromBlocks 1 0 0 G * fromRows s x₀ * P).det =
        (fromRows s x₀).det * (P * fromBlocks 1 0 0 G).det := by
      rw [Matrix.mul_assoc, det_comm' h_inv h_inv', Matrix.mul_assoc, det_mul]
    rw [h_map, standardRowDatum_map, standardRowDatum_map, h_rows, h_det]
    -- Split the character of the product.
    rw [map_mul, mul_inv, mul_comm]
  · rw [O.standardRowDatum_eq_zero_of_not_integral χ s hx, mul_zero]
    refine O.standardRowDatum_eq_zero_of_not_integral χ _ fun h ↦ hx ?_
    exact (exists_map_eq_iff_exists_map_eq_mul_mul hG'G hPP' x).2 h

/-! ### Block triangular matrices -/

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype b] [DecidableEq b] [Fintype m] [DecidableEq m] in
/-- The block triangular matrix of `standardRowDatum_triangular` is integral exactly when its
line entries `c₁`, `c₂`, `c₃`, its rows `r_b`, `r_m`, its column `v` and its core block
`(Y_b, Y_m)` are. -/
private theorem forall_mem_triangular_iff (c₁ c₂ c₃ : A) (r_b : b → A) (r_m : m → A)
    (Y_b : Matrix m b A) (Y_m : Matrix m m A) (v : m → A) :
    (∀ i (j : b ⊕ (Unit ⊕ (m ⊕ Unit))), (fromRows
        (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
        (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
          (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃))))) i j ∈ O) ↔
      ((∀ j, r_b j ∈ O) ∧ (∀ j, r_m j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O) ∧ c₁ ∈ O ∧ c₃ ∈ O ∧
        ∀ i j, fromCols Y_b Y_m i j ∈ O := by
  refine ⟨fun h ↦ ⟨⟨fun j ↦ by simpa using h (.inl ()) (.inl j),
      fun j ↦ by simpa using h (.inl ()) (.inr (.inr (.inl j))),
      by simpa using h (.inl ()) (.inr (.inr (.inr ()))),
      fun i ↦ by simpa using h (.inr (.inl i)) (.inr (.inr (.inr ())))⟩,
    by simpa using h (.inl ()) (.inr (.inl ())),
    by simpa using h (.inr (.inr ())) (.inr (.inr (.inr ()))), ?_⟩, ?_⟩
  · rintro i (j | j)
    · simpa using h (.inr (.inl i)) (.inl j)
    · simpa using h (.inr (.inl i)) (.inr (.inr (.inl j)))
  · rintro ⟨⟨hr_b, hr_m, hc₂, hv⟩, hc₁, hc₃, hY⟩ i j
    have hY_b (i j) : Y_b i j ∈ O := by simpa using hY i (.inl j)
    have hY_m (i j) : Y_m i j ∈ O := by simpa using hY i (.inr j)
    rcases i with _ | i | _ <;> rcases j with j | _ | j | _ <;>
      simp [hr_b, hr_m, hc₂, hv, hc₁, hc₃, hY_b, hY_m]

open scoped Classical in
/-- **The standard row datum at a block triangular matrix.** Order the columns as `b`, a line `k`,
a core `m` and a line `l`, and the rows of `x` as `k`, `m`, `l`. Let `s = (y_b, 0, y_m, 0)` for
an integral `y = (y_b, y_m)`, and let `x` have rows `(r_b, c₁, r_m, c₂)`, `(Y_b, 0, Y_m, v)` and
`(0, 0, 0, c₃)`. Then the datum of `s` at `x` is `χ⁻¹ (c₁) χ⁻¹ (c₃)` times the datum of `y` at
`(Y_b, Y_m)` if `r_b`, `r_m`, `c₂` and `v` are integral, and `0` otherwise; here `χ⁻¹` is extended
by zero off `O`. -/
theorem standardRowDatum_triangular (y : Matrix b (b ⊕ m) O) (c₁ c₂ c₃ : A) (r_b : b → A)
    (r_m : m → A) (Y_b : Matrix m b A) (Y_m : Matrix m m A) (v : m → A) :
    O.standardRowDatum χ (fromCols y.toCols₁ (fromCols 0 (fromCols y.toCols₂ 0)))
        (fromRows (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
          (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
            (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃))))) =
      (if (∀ j, r_b j ∈ O) ∧ (∀ j, r_m j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O then 1 else 0) *
        O.invExtend χ c₁ * O.invExtend χ c₃ * O.standardRowDatum χ y (fromCols Y_b Y_m) := by
  rw [standardRowDatum_eq_dite, standardRowDatum_eq_dite]
  by_cases h : ∀ i (j : b ⊕ (Unit ⊕ (m ⊕ Unit))), (fromRows
      (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
      (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
        (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃))))) i j ∈ O
  · -- All entries are integral: compare the determinants over `O` after mapping them to `A`.
    obtain ⟨hc, hc₁, hc₃, hY⟩ :=
      (forall_mem_triangular_iff O c₁ c₂ c₃ r_b r_m Y_b Y_m v).1 h
    rw [dite_eq_left h, ite_eq_left hc, dite_eq_left hY, invExtend_of_mem O χ hc₁,
      invExtend_of_mem O χ hc₃, one_mul]
    simp only [← mul_inv, ← map_mul]
    congr 2
    -- `Subtype.val` is the coercion of the ring hom `O.subtype`, which commutes with `det`.
    have hval {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι O) :
        ((M.det : O) : A) = (M.map Subtype.val).det :=
      RingHom.map_det O.subtype M
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_mul, hval, hval, Subtype.coe_mk, Subtype.coe_mk]
    convert Matrix.det_fromRows_triangular (y.toCols₁.map Subtype.val)
      (y.toCols₂.map Subtype.val) c₁ c₂ c₃ r_b r_m Y_b Y_m v using 2
    · ext (i | (_ | i | _)) (j | (_ | j | _)) <;> simp
    · congr 1
      ext (i | i) (j | j) <;> simp
  · -- Some entry of `x` is not integral: one of the factors on the right vanishes.
    rw [dite_eq_right h]
    rw [forall_mem_triangular_iff, not_and_or, not_and_or (a := c₁ ∈ O),
      not_and_or (a := c₃ ∈ O)] at h
    rcases h with hc | hc₁ | hc₃ | hY
    · rw [ite_eq_right hc, zero_mul, zero_mul, zero_mul]
    · rw [invExtend_of_notMem O χ hc₁, mul_zero, zero_mul, zero_mul]
    · rw [invExtend_of_notMem O χ hc₃, mul_zero, zero_mul]
    · rw [dite_eq_right hY, mul_zero]

/-! ### The datum of a block of an integral frame -/

section IntegralFrame

variable {p a n : Type*} [Fintype p] [DecidableEq p] [Fintype a] [DecidableEq a] [Fintype n]
  [DecidableEq n]

/-- **The standard row datum of a block of an integral frame.** Let `(K | I | L)` be an integral
frame of `A^(p + a)`, with dual rows `K^∨, I^∨, L^∨`, and let `e` identify `a` with the columns
`p + n` of `(K | I)`. The determinant `u` of `(L | K | I)` is a unit of `O`, and the standard row
datum of `s = L^∨` is `x ↦ χ (u) χ⁻¹ (det (x (K | I)))` on integral `x`, and `0` elsewhere. -/
theorem exists_standardRowDatum_eq_stdDatum (F : TauCeti.IntegralFrame O (p ⊕ a) n p)
    (e : a ≃ p ⊕ n) {s : Matrix p (p ⊕ a) O} (hs : s.map Subtype.val = F.dualL) :
    ∃ u : Oˣ, (u : A) = (fromCols F.L ((fromCols F.K F.I).submatrix id e)).det ∧
      O.standardRowDatum χ s =
        F.stdDatum fun x : Matrix a (p ⊕ n) A ↦ χ u * O.invExtend χ (x.submatrix id e).det := by
  obtain ⟨u, hu⟩ := F.exists_unit_eq_det e
  refine ⟨u, hu, funext fun x ↦ ?_⟩
  rw [standardRowDatum_eq_dite, TauCeti.IntegralFrame.stdDatum_apply]
  split_ifs with hx
  · obtain ⟨x₀, hx₀, hx₀x⟩ : ∃ x₀ : Matrix a (p ⊕ a) O,
        x₀ = of (fun i j ↦ ⟨x i j, hx i j⟩) ∧ x₀.map Subtype.val = x := ⟨_, rfl, by ext; simp⟩
    have hrows : ((fromRows s x₀).det : A) = (fromRows F.dualL x).det := by
      rw [← hs, ← hx₀x, ← fromRows_map]
      exact RingHom.map_det O.subtype _
    have hdet : ((x * fromCols F.K F.I).submatrix id e).det = ((fromRows s x₀).det * u : O) := by
      rw [← F.det_fromRows_dualL_mul_det e x, Subring.coe_mul, hrows, hu]
    have hχu : χ u ≠ 0 := MulChar.apply_ne_zero_iff.mpr u.isUnit
    rw [← hx₀, hdet, invExtend_coe]
    simp [hχu]
  · rfl

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **The standard row datum of the last dual rows of an integral frame.** Let `(K | I | L)` be an
integral frame, let `σ` order its coordinates as `p + a`, and let `e` identify `a` with the columns
`p + n` of `(K | I)`. If `u ∈ Oˣ` is the determinant of `(L | K | I)` in these orders, the standard
row datum of `s = L^∨` at `x` is `χ(u) χ⁻¹(det (x (K | I)))` if `x` is integral, and `0`
otherwise. -/
theorem standardRowDatum_submatrix_eq_stdDatum (F : TauCeti.IntegralFrame O m n p)
    (σ : p ⊕ a ≃ m) (e : a ≃ p ⊕ n) {s : Matrix p m O} (hs : s.map Subtype.val = F.dualL)
    {u : Oˣ} (hu : (u : A) =
      ((fromCols F.L ((fromCols F.K F.I).submatrix id e)).submatrix σ id).det) (x : Matrix a m A) :
    O.standardRowDatum χ (s.submatrix id σ) (x.submatrix id σ) =
      F.stdDatum (fun y ↦ χ u * O.invExtend χ (y.submatrix id e).det) x := by
  obtain ⟨u', hu', h⟩ := O.exists_standardRowDatum_eq_stdDatum χ (F.reindex σ) e
    (s := s.submatrix id σ) (by rw [← submatrix_map, hs, TauCeti.IntegralFrame.reindex_dualL])
  have huu : u' = u := by
    refine Units.ext (Subtype.ext (hu'.trans ((congrArg det ?_).trans hu.symm)))
    ext i (j | j)
    · simp
    · rcases h : e j with k | k <;> simp [h]
  rw [h, huu, TauCeti.IntegralFrame.stdDatum_reindex]

/-- For an integral frame `(K | I | L)`, with its coordinates ordered as `p + a` by `σ` and `a`
identified with the columns `p + n` of `(K | I)` by `e`, the determinant of `(L | K | I)` is a unit
of `O`. -/
theorem exists_unit_eq_det_submatrix (F : TauCeti.IntegralFrame O m n p) (σ : p ⊕ a ≃ m)
    (e : a ≃ p ⊕ n) : ∃ u : Oˣ, (u : A) =
      ((fromCols F.L ((fromCols F.K F.I).submatrix id e)).submatrix σ id).det := by
  obtain ⟨u, hu⟩ := (F.reindex σ).exists_unit_eq_det e
  refine ⟨u, hu.trans (congrArg det ?_)⟩
  ext i (j | j)
  · simp
  · rcases h : e j with k | k <;> simp [h]

open scoped Classical in
/-- **The standard row datum as a function of the last columns.** Let `e` identify `a` with
`p + n`, and let `y` be an integral `p × a` matrix. The standard row datum of `y` at an `n × a`
matrix `w`, both with columns ordered by `e⁻¹`, is `χ⁻¹(det (yᵀ | wᵀ))` if `w` is integral, with the
columns of `(yᵀ | wᵀ)` ordered by `e`, and `0` otherwise. -/
theorem standardRowDatum_submatrix_symm_eq_ite (e : a ≃ p ⊕ n) (y : Matrix p a O)
    (w : Matrix n a A) :
    O.standardRowDatum χ (y.submatrix id e.symm) (w.submatrix id e.symm) =
      if ∀ i j, w i j ∈ O then
        O.invExtend χ ((fromCols (y.map Subtype.val)ᵀ wᵀ).submatrix id e).det else 0 := by
  have h_int : (∀ i j, w.submatrix id e.symm i j ∈ O) ↔ ∀ i j, w i j ∈ O :=
    forall_congr' fun i ↦ e.symm.forall_congr_left.trans (by simp)
  rw [standardRowDatum_eq_dite]
  by_cases hw : ∀ i j, w i j ∈ O
  · obtain ⟨w₀, rfl⟩ : ∃ w₀ : Matrix n a O, w₀.map Subtype.val = w :=
      ⟨of fun i j ↦ ⟨w i j, hw i j⟩, by ext; simp⟩
    rw [dite_eq_left (h_int.2 hw), ite_eq_left hw]
    -- The two determinants are those of a matrix and of its transpose, reindexed along `e`.
    have h_det : ((fromCols (y.map Subtype.val)ᵀ (w₀.map Subtype.val)ᵀ).submatrix id e).det =
        ((fromRows (y.submatrix id e.symm) (w₀.submatrix id e.symm)).det : O) := by
      rw [← Subring.coe_subtype, RingHom.map_det, ← det_transpose,
        ← det_submatrix_equiv_self e.symm]
      congr 1
      ext (i | i) j <;> simp
    rw [h_det, invExtend_coe]
    rfl
  · rw [dite_eq_right (mt h_int.1 hw), ite_eq_right hw]

end IntegralFrame

/-! ### The support of the datum of a block of an integral frame -/

section Support

variable {p a m n : Type*} [Fintype p] [DecidableEq p] [Fintype a] [DecidableEq a] [Fintype m]
  [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The support of the datum of a block of an integral frame.** Let `(K | I | L)` be an integral
frame with dual rows `K^∨, I^∨, L^∨`. If the standard row datum of `s = L^∨`, for an ordering `σ`
of the columns, does not vanish at `x`, then `x (K | I)` has a right inverse. -/
theorem exists_mul_fromCols_mul_eq_one_of_standardRowDatum_ne_zero
    (F : TauCeti.IntegralFrame O m n p) (σ : p ⊕ a ≃ m) {s : Matrix p m O}
    (hs : s.map Subtype.val = F.dualL) {x : Matrix a m A}
    (hx : O.standardRowDatum χ (s.submatrix id σ) (x.submatrix id σ) ≠ 0) :
    ∃ R : Matrix (p ⊕ n) a A, x * fromCols F.K F.I * R = 1 := by
  obtain ⟨x₀, hx₀, hdet⟩ := (O.standardRowDatum_ne_zero_iff χ _).1 hx
  -- The last columns `C` of the inverse of `(s; x)` satisfy `s C = 0` and `x C = 1`.
  obtain ⟨C, hsC, hxC⟩ : ∃ C : Matrix (p ⊕ a) a O, s.submatrix id σ * C = 0 ∧ x₀ * C = 1 := by
    have h := mul_nonsing_inv _ hdet
    rw [← fromCols_toCols (fromRows (s.submatrix id σ) x₀)⁻¹, fromRows_mul_fromCols,
      ← fromBlocks_one, fromBlocks_inj] at h
    exact ⟨_, h.2.1, h.2.2.2⟩
  -- Reorder the rows of `C` by `σ⁻¹`, to multiply it by matrices with columns in the order of `F`.
  have hL : F.dualL * (C.map Subtype.val).submatrix σ.symm id = 0 := by
    rw [← submatrix_id_mul_right, submatrix_id_id, ← hs, submatrix_map, ← map_val_mul, hsC,
      Matrix.map_zero _ O.coe_zero]
  have h_one : x * (C.map Subtype.val).submatrix σ.symm id = 1 := by
    rw [← submatrix_id_mul_right, submatrix_id_id, ← hx₀, ← map_val_mul, hxC,
      Matrix.map_one _ O.coe_zero O.coe_one]
  -- Expand `x` in the frame: the component along `L^∨` kills `C`.
  refine ⟨fromRows F.dualK F.dualI * (C.map Subtype.val).submatrix σ.symm id, ?_⟩
  have h := congrArg (· * (C.map Subtype.val).submatrix σ.symm id)
    (F.mul_K_mul_dualK_add_mul_I_mul_dualI_add_mul_L_mul_dualL x)
  simp only [Matrix.add_mul, Matrix.mul_assoc, hL, h_one, Matrix.mul_zero, add_zero] at h
  simpa only [mul_fromCols, ← Matrix.mul_assoc, fromCols_mul_fromRows, Matrix.add_mul] using h

end Support

end Subring
