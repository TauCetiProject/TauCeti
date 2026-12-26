/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Frame.Split
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FrameDilation
import TauCeti.Analysis.Matrix.DeterminantBound.CrossGram
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Cross Gram bounds for nearby Bessel frames

The normalized frame columns are those indexed by `besselFrame` in `y` and `y * D * g * D⁻¹`,
where `D` is the frame dilation. A frame box bounds both families' Euclidean column norms by `L`.
Right multiplication by `D` restores the original columns, multiplying each column norm by
its scale norm `‖d i‖`. The bound `‖d i‖ ^ 2 ≤ S` controls this transfer and yields bounds for
the entries and leading principal minors of the unnormalized cross Gram matrix. For the trivial
dilation, bounds on the moved frame vectors of `Y` and `z` control the frame Gram matrix of
`Y z⁻¹` (`Matrix.norm_frameGram_mul_inv_apply_le`).

The application and its constants are those of `New.Filling.IsNear.norm_frameProducts_le`
and `New.Filling.IsNear.norm_map_leadingMinor_sq_le` in `New/Spanning/Unfolding/Terms.lean`
of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open TauCeti WithLp
open scoped InnerProductSpace

namespace Matrix

variable {𝕜 X : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {r : ℕ}

/-- The negative member of a normalized Bessel frame has Euclidean norm at least one because
its self-pairing for the split form is `−1`. -/
theorem one_le_norm_col_besselFrame_last
    (y : unitaryGroupOf (splitGram r (middleGram (κ := X) (1 : 𝕜)))) :
    1 ≤ ‖toLp 2 ((y.val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜).col
      (besselFrame (Fin.last r)))‖ := by
  let Y : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜 := y.val
  let J := splitGram r (middleGram (κ := X) (1 : 𝕜))
  let z := besselFrame (κ := X) (Fin.last r)
  let v := Y.col z
  have hy : Yᴴ * J * Y = J := by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroupOf_iff.mp y.property
  have hzz : J z z = -1 := by simp [J, z, BesselIndex.z]
  have hv : ⟪toLp 2 v, toLp 2 (J *ᵥ v)⟫_𝕜 = -1 := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
      ← conjTranspose_mul_mul_apply Y J Y, hy, hzz]
  have h := norm_inner_le_norm (𝕜 := 𝕜) (toLp 2 v) (toLp 2 (J *ᵥ v))
  have hJJ : Jᴴ * J = 1 := by
    rw [(isHermitian_hyperbolicGram (isHermitian_middleGram (star_one 𝕜))).eq]
    exact splitGram_middleGram_one_mul_self
  rw [hv, norm_neg, norm_one, norm_toLp_mulVec_of_conjTranspose_mul_self hJJ] at h
  nlinarith [norm_nonneg (toLp 2 v), sq_nonneg (‖toLp 2 v‖ - 1)]

/-- The Euclidean norm of a frame column scales by the norm of its dilation factor. -/
@[simp] theorem norm_col_mul_besselFrameDilation {m : Type*} [Fintype m]
    (A : Matrix m (BesselIndex r X) 𝕜) (d : Fin (r + 1) → 𝕜ˣ) (j : Fin (r + 1)) :
    ‖toLp 2 ((A * (besselFrameDilation (X := X) d :
        Matrix (BesselIndex r X) (BesselIndex r X) 𝕜)).col (besselFrame j))‖ =
      ‖(d j : 𝕜)‖ * ‖toLp 2 (A.col (besselFrame j))‖ := by
  have hcol : (A * (besselFrameDilation (X := X) d :
      Matrix (BesselIndex r X) (BesselIndex r X) 𝕜)).col (besselFrame j) =
        (d j : 𝕜) • A.col (besselFrame j) := by
    funext k
    simp [col_apply, Pi.smul_apply, mul_comm]
  rw [hcol, toLp_smul, norm_smul]

/-- For self-adjoint isotropic scales, normalized frame column norms bounded by `L`, and
squared scale norms bounded by `S`, the unnormalized frame Gram matrix factors as `Uᴴ * V`.
Each squared column norm of `U` and `V` is at most `S * L ^ 2`. -/
private theorem exists_frameGram_eq_conjTranspose_mul
    (g : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜)
    (d : Fin (r + 1) → 𝕜ˣ) (hd : ∀ i : Fin r, star (d i.castSucc : 𝕜) = d i.castSucc)
    {L S : ℝ} (hscale : ∀ i, ‖(d i : 𝕜)‖ ^ 2 ≤ S)
    (y : unitaryGroupOf (splitGram r (middleGram (κ := X) (1 : 𝕜))))
    (hL : ∀ i, ‖toLp 2 ((y.val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜).col
      (besselFrame i))‖ ≤ L)
    (hM : ∀ i, ‖toLp 2 ((((y.val * besselFrameDilation d : GL (BesselIndex r X) 𝕜) :
      Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) * g *
      ((besselFrameDilation d)⁻¹ : GL (BesselIndex r X) 𝕜)).col (besselFrame i))‖ ≤ L) :
    ∃ U V : Matrix (BesselIndex r X) (Fin (r + 1)) 𝕜,
      frameGram (middleGram (star (d (Fin.last r) : 𝕜) * d (Fin.last r))) g = Uᴴ * V ∧
        (∀ i, ‖toLp 2 (U.col i)‖ ^ 2 ≤ S * L ^ 2) ∧
        ∀ i, ‖toLp 2 (V.col i)‖ ^ 2 ≤ S * L ^ 2 := by
  have hsq (a : ℝ) (ha : 0 ≤ a) (i : Fin (r + 1)) (h : a ≤ ‖(d i : 𝕜)‖ * L) :
      a ^ 2 ≤ S * L ^ 2 :=
    (pow_le_pow_left₀ ha h 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (hscale i) (sq_nonneg L))
  let J := splitGram r (middleGram (κ := X) (1 : 𝕜))
  let D : GL (BesselIndex r X) 𝕜 := besselFrameDilation d
  let C : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜 := ↑(y.val * D)
  let Y : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜 := y.val
  let B : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜 := D
  have hCY : C = Y * B := Units.val_mul _ _
  have hy : star Y * J * Y = J := mem_unitaryGroupOf_iff.mp y.property
  have hCJ : Cᴴ * J * C = Bᴴ * J * B := by
    rw [hCY]
    exact conjTranspose_mul_mul_mul_of_star_mul_mul_eq (A := J) (B := J) (x := Y) hy B B
  have hC : Cᴴ * J * C = splitGram r
      (middleGram (κ := X) (star (d (Fin.last r) : 𝕜) * d (Fin.last r))) := by
    rw [hCJ]
    simpa only [mul_one] using besselFrameDilation_conjTranspose_mul_mul (X := X) d hd (1 : 𝕜)
  refine ⟨C.submatrix id besselFrame, (J * (C * g)).submatrix id besselFrame, ?_, ?_, ?_⟩
  · calc
      _ = (_ * g).submatrix besselFrame besselFrame :=
        Matrix.ext fun i j ↦ frameGram_apply _ _ i j
      _ = _ := by
        rw [← hC, Matrix.mul_assoc (Cᴴ * J) C g, Matrix.mul_assoc Cᴴ J (C * g),
          submatrix_mul _ _ besselFrame id besselFrame Function.bijective_id,
          conjTranspose_submatrix]
  · intro i
    rw [col_submatrix_eq_comp, Function.comp_id, hCY]
    exact hsq _ (norm_nonneg _) i <| (norm_col_mul_besselFrameDilation Y d i).trans_le
      (mul_le_mul_of_nonneg_left (hL i) (norm_nonneg _))
  · intro i
    apply hsq _ (norm_nonneg _) i
    have he : C * g = (C * g * (↑D⁻¹ : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜)) * B := by
      simp only [B, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    have hV : ‖toLp 2 ((C * g).col (besselFrame i))‖ ≤ ‖(d i : 𝕜)‖ * L := by
      rw [he]
      exact (norm_col_mul_besselFrameDilation _ d i).trans_le
        (mul_le_mul_of_nonneg_left (hM i) (norm_nonneg _))
    have hJJ : Jᴴ * J = 1 := by
      rw [(isHermitian_hyperbolicGram (isHermitian_middleGram (star_one 𝕜))).eq]
      exact splitGram_middleGram_one_mul_self
    rw [col_submatrix_eq_comp, Function.comp_id, norm_toLp_col_mul_of_conjTranspose_mul_self hJJ]
    exact hV

/-- If the normalized columns of `y` and `y * D * g * D⁻¹` have Euclidean norm at most `L`,
where `D` is the frame dilation, the isotropic scales `d i.castSucc` are self-adjoint, and the
squared norms of all scales are at most `S`, then the unnormalized cross Gram entries have norm
at most `S * L ^ 2`. The negative-line scale need not be self-adjoint. -/
theorem norm_frameGram_apply_le
    (g : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) (d : Fin (r + 1) → 𝕜ˣ)
    (hd : ∀ i : Fin r, star (d i.castSucc : 𝕜) = d i.castSucc)
    {L S : ℝ} (hscale : ∀ i, ‖(d i : 𝕜)‖ ^ 2 ≤ S)
    (y : unitaryGroupOf (splitGram r (middleGram (κ := X) (1 : 𝕜))))
    (hbox : ∀ i, ‖toLp 2 ((y.val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜).col
      (besselFrame i))‖ ≤ L)
    (hbox' : ∀ i, ‖toLp 2 ((((y.val * besselFrameDilation d : GL (BesselIndex r X) 𝕜) :
      Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) * g *
      ((besselFrameDilation d)⁻¹ : GL (BesselIndex r X) 𝕜)).col (besselFrame i))‖ ≤ L)
    (i j : Fin (r + 1)) :
    ‖frameGram (middleGram (star (d (Fin.last r) : 𝕜) * d (Fin.last r))) g i j‖ ≤ S * L ^ 2 := by
  obtain ⟨U, V, hZ, hU, hV⟩ := exists_frameGram_eq_conjTranspose_mul g d hd hscale y hbox hbox'
  rw [hZ, ← inner_matrix_col_col U V i j]
  refine (norm_inner_le_norm (𝕜 := 𝕜) (toLp 2 (U.col i)) (toLp 2 (V.col j))).trans ?_
  nlinarith only [hU i, hV j, sq_nonneg (‖toLp 2 (U.col i)‖ - ‖toLp 2 (V.col j)‖)]

/-- **Entries of the frame Gram matrix of `Y z⁻¹`.** If the moved frame vectors of `Y` and of `z`
have norm at most `M`, then the entries of the frame Gram matrix of `Y z⁻¹` have norm at most
`M ^ 2`. This is `Matrix.norm_frameGram_apply_le` for the trivial dilation. -/
theorem norm_frameGram_mul_inv_apply_le
    {Y z : unitaryGroupOf (splitGram r (middleGram (κ := X) (1 : 𝕜)))} {M : ℝ}
    (hY : ∀ a, ‖besselFrameVector Y a‖ ≤ M) (hz : ∀ a, ‖besselFrameVector z a‖ ≤ M)
    (a b : Fin (r + 1)) :
    ‖frameGram (middleGram (1 : 𝕜)) ((Y * z⁻¹).val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜)
      a b‖ ≤ M ^ 2 := by
  simp only [besselFrameVector_eq_toLp_col] at hY hz
  have h := norm_frameGram_apply_le ((Y * z⁻¹).val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜)
    (fun _ ↦ 1) (fun _ ↦ by simp) (S := 1) (fun _ ↦ by simp) Y⁻¹ hY (fun i ↦ by
      simpa [← Matrix.mul_assoc] using hz i) a b
  simpa using h

/-- With both normalized frame column families bounded by `L`, squared scale norms bounded by
`S`, and the isotropic scales `d i.castSucc` self-adjoint, the squared norm of the leading
`l`-minor of the unnormalized cross Gram matrix is at most `(S * L ^ 2) ^ (2 * l)`.
The negative-line scale need not be self-adjoint. -/
theorem norm_det_submatrix_castLE_frameGram_sq_le
    (g : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) (d : Fin (r + 1) → 𝕜ˣ)
    (hd : ∀ i : Fin r, star (d i.castSucc : 𝕜) = d i.castSucc)
    {L S : ℝ} (hscale : ∀ i, ‖(d i : 𝕜)‖ ^ 2 ≤ S)
    (y : unitaryGroupOf (splitGram r (middleGram (κ := X) (1 : 𝕜))))
    (hbox : ∀ i, ‖toLp 2 ((y.val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜).col
      (besselFrame i))‖ ≤ L)
    (hbox' : ∀ i, ‖toLp 2 ((((y.val * besselFrameDilation d : GL (BesselIndex r X) 𝕜) :
      Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) * g *
      ((besselFrameDilation d)⁻¹ : GL (BesselIndex r X) 𝕜)).col (besselFrame i))‖ ≤ L)
    {l : ℕ} (hl : l ≤ r + 1) :
    ‖((frameGram (middleGram (star (d (Fin.last r) : 𝕜) * d (Fin.last r))) g).submatrix
      (Fin.castLE hl) (Fin.castLE hl)).det‖ ^ 2 ≤ (S * L ^ 2) ^ (2 * l) := by
  obtain ⟨U, V, hZ, hU, hV⟩ := exists_frameGram_eq_conjTranspose_mul g d hd hscale y hbox hbox'
  let e := Fin.castLE hl
  rw [hZ, submatrix_mul _ _ e id e Function.bijective_id, ← conjTranspose_submatrix]
  refine (norm_det_conjTranspose_mul_sq_le_prod _ _).trans ?_
  calc
    _ ≤ (∏ _ : Fin l, S * L ^ 2) * ∏ _ : Fin l, S * L ^ 2 := by
      apply mul_le_mul
      · exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ by
          simpa only [col_submatrix_eq_comp, Function.comp_id] using hU (e i))
      · exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) (fun i _ ↦ by
          simpa only [col_submatrix_eq_comp, Function.comp_id] using hV (e i))
      · positivity
      · apply Finset.prod_nonneg
        intro i _
        exact (sq_nonneg _).trans (hU (e i))
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, two_mul, pow_add]

/-- The box bound implies `1 ≤ b` and controls the product of the scale bound and the squared
box radius at the exponents used in the near-term estimates. -/
private theorem frameBox_pow_bounds {b : ℝ} {r : ℕ} (h : 1 ≤ b ^ (6 * (r + 1) + 29)) :
    1 ≤ b ∧ b ^ (60 * (r + 1)) * (b ^ (6 * (r + 1) + 29)) ^ 2 ≤ b ^ (134 * (r + 1)) := by
  have hodd : Odd (6 * (r + 1) + 29) := ⟨3 * (r + 1) + 14, by omega⟩
  have hb : 1 ≤ b := hodd.pow_le_pow.mp (by simpa only [one_pow] using h)
  refine ⟨hb, ?_⟩
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ hb (by omega)

/-- For `n = r + 1`, box radius `b^(6n+29)` and squared frame dilation scale norms `‖d i‖²`
bounded by `b^(60n)` give a norm bound of `b^(134n)` for each unnormalized cross Gram entry.
The isotropic scales `d i.castSucc` must be self-adjoint; the negative-line scale need not be. -/
theorem norm_frameGram_apply_le_pow_of_box
    (g : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) (d : Fin (r + 1) → 𝕜ˣ)
    (hd : ∀ i : Fin r, star (d i.castSucc : 𝕜) = d i.castSucc)
    {b : ℝ} (hscale : ∀ i, ‖(d i : 𝕜)‖ ^ 2 ≤ b ^ (60 * (r + 1)))
    (y : unitaryGroupOf (splitGram r (middleGram (κ := X) (1 : 𝕜))))
    (hbox : ∀ i, ‖toLp 2 ((y.val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜).col
      (besselFrame i))‖ ≤ b ^ (6 * (r + 1) + 29))
    (hbox' : ∀ i, ‖toLp 2 ((((y.val * besselFrameDilation d : GL (BesselIndex r X) 𝕜) :
      Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) * g *
      ((besselFrameDilation d)⁻¹ : GL (BesselIndex r X) 𝕜)).col (besselFrame i))‖ ≤
        b ^ (6 * (r + 1) + 29)) (i j : Fin (r + 1)) :
    ‖frameGram (middleGram (star (d (Fin.last r) : 𝕜) * d (Fin.last r))) g i j‖ ≤
      b ^ (134 * (r + 1)) :=
  (norm_frameGram_apply_le g d hd hscale y hbox hbox' i j).trans
    (frameBox_pow_bounds ((one_le_norm_col_besselFrame_last y).trans (hbox (Fin.last r)))).2

/-- For `n = r + 1`, box radius `b^(6n+29)` and squared frame dilation scale norms `‖d i‖²`
bounded by `b^(60n)` give a squared norm bound of `b^(270n²)` for each unnormalized leading
principal minor, including the empty minor and the full determinant. The isotropic scales
`d i.castSucc` must be self-adjoint; the negative-line scale need not be. -/
theorem norm_det_submatrix_castLE_frameGram_sq_le_pow_of_box
    (g : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) (d : Fin (r + 1) → 𝕜ˣ)
    (hd : ∀ i : Fin r, star (d i.castSucc : 𝕜) = d i.castSucc)
    {b : ℝ} (hscale : ∀ i, ‖(d i : 𝕜)‖ ^ 2 ≤ b ^ (60 * (r + 1)))
    (y : unitaryGroupOf (splitGram r (middleGram (κ := X) (1 : 𝕜))))
    (hbox : ∀ i, ‖toLp 2 ((y.val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜).col
      (besselFrame i))‖ ≤ b ^ (6 * (r + 1) + 29))
    (hbox' : ∀ i, ‖toLp 2 ((((y.val * besselFrameDilation d : GL (BesselIndex r X) 𝕜) :
      Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) * g *
      ((besselFrameDilation d)⁻¹ : GL (BesselIndex r X) 𝕜)).col (besselFrame i))‖ ≤
        b ^ (6 * (r + 1) + 29)) {l : ℕ} (hl : l ≤ r + 1) :
    ‖((frameGram (middleGram (star (d (Fin.last r) : 𝕜) * d (Fin.last r))) g).submatrix
      (Fin.castLE hl) (Fin.castLE hl)).det‖ ^ 2 ≤ b ^ (270 * (r + 1) ^ 2) := by
  obtain ⟨hb, hbound⟩ :=
    frameBox_pow_bounds ((one_le_norm_col_besselFrame_last y).trans (hbox (Fin.last r)))
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  calc
    _ ≤ (b ^ (60 * (r + 1)) * (b ^ (6 * (r + 1) + 29)) ^ 2) ^ (2 * l) :=
      norm_det_submatrix_castLE_frameGram_sq_le g d hd hscale y hbox hbox' hl
    _ ≤ (b ^ (134 * (r + 1))) ^ (2 * l) :=
      pow_le_pow_left₀ (mul_nonneg (pow_nonneg hb₀ _) (sq_nonneg _)) hbound _
    _ ≤ _ := by
      rw [← pow_mul]
      apply pow_le_pow_right₀ hb
      nlinarith only [Nat.mul_le_mul_left (134 * (r + 1)) hl]

end Matrix
