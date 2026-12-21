/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import Mathlib.LinearAlgebra.Determinant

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

## Main definitions

* `Subring.invExtend`: the inverse `χ⁻¹` of a character of `O`, extended by zero to `A`.

## Main results

* `Subring.standardRowDatum_mul_mul`: the datum in new frames of the rows and columns.
* `Subring.standardRowDatum_triangular`: the datum at a block triangular matrix.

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

/-- `invExtend` is `χ⁻¹` on `O`. -/
@[simp]
theorem invExtend_coe (x : O) : O.invExtend χ x = (χ x)⁻¹ :=
  Subtype.val_injective.extend_apply _ _ x

/-- `invExtend` vanishes off `O`. -/
theorem invExtend_of_notMem {x : A} (hx : x ∉ O) : O.invExtend χ x = 0 := by
  refine Function.extend_apply' _ _ _ ?_
  rintro ⟨y, rfl⟩
  exact hx y.property

/-! ### Change of frames -/

variable {b a a' : Type*} [Fintype b] [Fintype a] [Fintype a'] [DecidableEq b] [DecidableEq a]
  [DecidableEq a'] (s : Matrix b (b ⊕ a) O)

omit [Fintype a'] [DecidableEq a'] in
open scoped Classical in
/-- The standard row datum at `x` is `χ⁻¹ det (s; x)` if `x` is integral, and `0` otherwise. -/
theorem standardRowDatum_eq_dite (x : Matrix a (b ⊕ a) A) :
    O.standardRowDatum χ s x = if h : ∀ i j, x i j ∈ O then
      (χ (fromRows s (of fun i j ↦ (⟨x i j, h i j⟩ : O))).det)⁻¹ else 0 := by
  split_ifs with h
  · exact O.standardRowDatum_map χ s (of fun i j ↦ ⟨x i j, h i j⟩)
  · refine O.standardRowDatum_eq_zero_of_not_integral χ s fun ⟨x₀, hx₀⟩ ↦ h fun i j ↦ ?_
    rw [← hx₀]
    exact (x₀ i j).property

omit [Fintype b] [Fintype a] [Fintype a'] [DecidableEq b] [DecidableEq a] [DecidableEq a'] in
/-- Mapping matrices over `O` to `A` entrywise is multiplicative. This is `Matrix.map_mul` for the
ring hom `O.subtype`, stated with `Subtype.val` as in the standard data, so that it rewrites
them. -/
theorem map_val_mul {m n p : Type*} [Fintype n] (M : Matrix m n O) (N : Matrix n p O) :
    (M * N).map Subtype.val = M.map Subtype.val * N.map Subtype.val :=
  -- `Subtype.val` is the coercion of the ring hom `O.subtype`.
  Matrix.map_mul (f := O.subtype)

omit [Fintype b] [Fintype a] [Fintype a'] [DecidableEq b] [DecidableEq a] [DecidableEq a'] in
/-- A matrix `x` over `A` is integral exactly when `G x P` is, for integral `G` with an integral
left inverse `G'` and integral `P` with an integral right inverse `P'`. -/
theorem exists_map_eq_iff_exists_map_eq_mul_mul {m n m' n' : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [DecidableEq m] [DecidableEq n] {G : Matrix m' m O}
    {G' : Matrix m m' O} (hG'G : G' * G = 1) {P : Matrix n n' O} {P' : Matrix n' n O}
    (hPP' : P * P' = 1) (x : Matrix m n A) :
    (∃ x₀ : Matrix m n O, x₀.map Subtype.val = x) ↔
      ∃ z₀ : Matrix m' n' O, z₀.map Subtype.val = G.map Subtype.val * x * P.map Subtype.val := by
  refine ⟨fun ⟨x₀, hx₀⟩ ↦ ⟨G * x₀ * P, ?_⟩, fun ⟨z₀, hz₀⟩ ↦ ⟨G' * z₀ * P', ?_⟩⟩
  · rw [← hx₀, map_val_mul, map_val_mul]
  · have h₁ : G'.map Subtype.val * G.map Subtype.val = 1 := by
      rw [← map_val_mul, hG'G, Matrix.map_one _ rfl rfl]
    have h₂ : P.map Subtype.val * P'.map Subtype.val = 1 := by
      rw [← map_val_mul, hPP', Matrix.map_one _ rfl rfl]
    rw [map_val_mul, map_val_mul, hz₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁,
      Matrix.one_mul, Matrix.mul_assoc, h₂, Matrix.mul_one]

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
      rw [fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, zero_add,
        add_zero, fromRows_mul]
    have h_inv :
        fromBlocks (1 : Matrix b b O) 0 0 G * fromBlocks (1 : Matrix b b O) 0 0 G' = 1 := by
      rw [fromBlocks_multiply]
      simp [hGG']
    have h_inv' :
        fromBlocks (1 : Matrix b b O) 0 0 G' * fromBlocks (1 : Matrix b b O) 0 0 G = 1 := by
      rw [fromBlocks_multiply]
      simp [hG'G]
    rw [h_map, standardRowDatum_map, standardRowDatum_map, h_rows, Matrix.mul_assoc,
      det_comm' h_inv h_inv', Matrix.mul_assoc, det_mul, map_mul, mul_inv, mul_comm]
  · rw [O.standardRowDatum_eq_zero_of_not_integral χ s hx, mul_zero]
    refine O.standardRowDatum_eq_zero_of_not_integral χ _ fun h ↦ hx ?_
    exact (O.exists_map_eq_iff_exists_map_eq_mul_mul hG'G hPP' x).2 h

/-! ### Block triangular matrices -/

variable {m : Type*} [Fintype m] [DecidableEq m]

omit [Fintype a] [Fintype a'] [DecidableEq a] [DecidableEq a'] in
/-- The determinant of `(s; x)` for `s = (y_b, 0, y_m, 0)` and `x` with rows `(r_b, c₁, r_m, c₂)`,
`(Y_b, 0, Y_m, v)` and `(0, 0, 0, c₃)` is `c₁ c₃ det (y; Y)`: in the order `k, (b, m), l` of rows
and columns the matrix is block upper triangular. -/
theorem det_fromRows_triangular {R : Type*} [CommRing R] (y_b : Matrix b b R) (y_m : Matrix b m R)
    (c₁ c₂ c₃ : R) (r_b : b → R) (r_m : m → R) (Y_b : Matrix m b R) (Y_m : Matrix m m R)
    (v : m → R) :
    (fromRows (fromCols y_b (fromCols 0 (fromCols y_m 0)))
        (fromRows (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
          (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
            (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃)))))).det =
      c₁ * c₃ * (fromRows (fromCols y_b y_m) (fromCols Y_b Y_m)).det := by
  -- Reorder the rows and the columns as `k, (b, m), l`.
  let e : Unit ⊕ ((b ⊕ m) ⊕ Unit) ≃ b ⊕ (Unit ⊕ (m ⊕ Unit)) :=
    { toFun := Sum.elim (fun _ ↦ .inr (.inl ()))
        (Sum.elim (Sum.elim .inl fun j ↦ .inr (.inr (.inl j))) fun _ ↦ .inr (.inr (.inr ())))
      invFun := Sum.elim (fun i ↦ .inr (.inl (.inl i)))
        (Sum.elim (fun _ ↦ .inl ())
          (Sum.elim (fun j ↦ .inr (.inl (.inr j))) fun _ ↦ .inr (.inr ())))
      -- Both composites are the identity on each of the four summands.
      left_inv := by rintro (_ | (_ | _) | _) <;> rfl
      right_inv := by rintro (_ | _ | _ | _) <;> rfl }
  rw [← det_submatrix_equiv_self e]
  have h_blocks : (fromRows (fromCols y_b (fromCols 0 (fromCols y_m 0)))
        (fromRows (of fun _ : Unit ↦ Sum.elim r_b (Sum.elim (fun _ ↦ c₁) (Sum.elim r_m fun _ ↦ c₂)))
          (fromRows (fromCols Y_b (fromCols 0 (fromCols Y_m (of fun i _ ↦ v i))))
            (of fun _ : Unit ↦ Sum.elim 0 (Sum.elim 0 (Sum.elim 0 fun _ ↦ c₃)))))).submatrix e e =
      fromBlocks (of fun _ _ ↦ c₁) (of fun _ ↦ Sum.elim (Sum.elim r_b r_m) fun _ ↦ c₂) 0
        (fromBlocks (fromRows (fromCols y_b y_m) (fromCols Y_b Y_m))
          (fromRows 0 (of fun i _ ↦ v i)) 0 (of fun _ _ ↦ c₃)) := by
    ext (_ | (i | i) | _) (_ | (j | j) | _) <;> simp [e]
  rw [h_blocks, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁,
    det_unique (of fun _ _ ↦ c₁ : Matrix Unit Unit R),
    det_unique (of fun _ _ ↦ c₃ : Matrix Unit Unit R),
    of_apply, of_apply]
  ring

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
    have hc : (∀ j, r_b j ∈ O) ∧ (∀ j, r_m j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O :=
      ⟨fun j ↦ by simpa using h (.inl ()) (.inl j),
        fun j ↦ by simpa using h (.inl ()) (.inr (.inr (.inl j))),
        by simpa using h (.inl ()) (.inr (.inr (.inr ()))),
        fun i ↦ by simpa using h (.inr (.inl i)) (.inr (.inr (.inr ())))⟩
    have hc₁ : c₁ ∈ O := by simpa using h (.inl ()) (.inr (.inl ()))
    have hc₃ : c₃ ∈ O := by simpa using h (.inr (.inr ())) (.inr (.inr (.inr ())))
    have hY : ∀ i j, fromCols Y_b Y_m i j ∈ O := by
      rintro i (j | j)
      · simpa using h (.inr (.inl i)) (.inl j)
      · simpa using h (.inr (.inl i)) (.inr (.inr (.inl j)))
    rw [dite_eq_left h, ite_eq_left hc, dite_eq_left hY,
      show O.invExtend χ c₁ = (χ ⟨c₁, hc₁⟩)⁻¹ from invExtend_coe O χ ⟨c₁, hc₁⟩,
      show O.invExtend χ c₃ = (χ ⟨c₃, hc₃⟩)⁻¹ from invExtend_coe O χ ⟨c₃, hc₃⟩, one_mul,
      ← mul_inv, ← mul_inv, ← map_mul, ← map_mul]
    congr 2
    -- `Subtype.val` is the coercion of the ring hom `O.subtype`, which commutes with `det`.
    have hval {ι : Type _} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι O) :
        ((M.det : O) : A) = (M.map Subtype.val).det :=
      RingHom.map_det O.subtype M
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_mul, hval, hval, Subtype.coe_mk, Subtype.coe_mk]
    convert det_fromRows_triangular (y.toCols₁.map Subtype.val) (y.toCols₂.map Subtype.val) c₁ c₂ c₃
      r_b r_m Y_b Y_m v using 2
    · ext (i | (_ | i | _)) (j | (_ | j | _)) <;> simp
    · congr 1
      ext (i | i) (j | j) <;> simp
  · -- Some entry of `x` is not integral: one of the factors on the right vanishes.
    rw [dite_eq_right h]
    by_cases hc : (∀ j, r_b j ∈ O) ∧ (∀ j, r_m j ∈ O) ∧ c₂ ∈ O ∧ ∀ i, v i ∈ O
    · by_cases hc₁ : c₁ ∈ O
      · by_cases hc₃ : c₃ ∈ O
        · by_cases hY : ∀ i j, fromCols Y_b Y_m i j ∈ O
          · refine absurd (fun i j ↦ ?_) h
            obtain ⟨hr_b, hr_m, hc₂, hv⟩ := hc
            rcases i with _ | i | _ <;> rcases j with j | _ | j | _
            all_goals simp_all
          · rw [dite_eq_right hY, mul_zero]
        · rw [invExtend_of_notMem O χ hc₃, mul_zero, zero_mul]
      · rw [invExtend_of_notMem O χ hc₁, mul_zero, zero_mul, zero_mul]
    · rw [ite_eq_right hc, zero_mul, zero_mul, zero_mul]

end Subring
