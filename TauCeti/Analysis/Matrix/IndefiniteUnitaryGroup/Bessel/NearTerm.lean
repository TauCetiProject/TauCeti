/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FrameDilation
import TauCeti.Analysis.Matrix.DeterminantBound.CrossGram
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic

/-!
# Cross Gram bounds for nearby Bessel frames

If a point and its translate both lie in a frame box, the two families of frame columns
are simultaneously bounded in Euclidean norm. Pairing them in the normalized split form
bounds the entries of the cross Gram matrix, and hence its leading principal minors.
An inverse dilation transfers these estimates to the original (unnormalized) basis.

The application and its constants are those of `New.Filling.IsNear.norm_frameProducts_le`
and `New.Filling.IsNear.norm_map_leadingMinor_sq_le` in `New/Spanning/Unfolding/Terms.lean`
of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open TauCeti WithLp
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 X : Type*} [RCLike 𝕜] [Fintype X] [DecidableEq X] {r : ℕ}

/-- The normalized split form is norm nonincreasing on Euclidean vectors. -/
private theorem norm_toLp_splitGram_mulVec_le (v : BesselIndex r X → 𝕜) :
    ‖toLp 2 (splitGram r (middleGram (κ := X) (1 : 𝕜)) *ᵥ v)‖ ≤ ‖toLp 2 v‖ := by
  let J := splitGram r (middleGram (κ := X) (1 : 𝕜))
  have hJmem : J ∈ unitary (Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) := by
    rw [← submatrix_equiv_mem_unitary (e₁ := gradedSplitEquiv X r) (e₂ := gradedSplitEquiv X r),
      ← gradedGram_eq_submatrix_splitGram]
    exact gradedGram_one_mem_unitary
  have hJ : ‖J‖ = 1 := CStarRing.norm_coe_unitary ⟨J, hJmem⟩
  simpa only [hJ, one_mul, PiLp.coe_symm_continuousLinearEquiv, ofLp_toLp] using
    J.l2_opNorm_mulVec (toLp 2 v)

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
  have h := (norm_inner_le_norm (𝕜 := 𝕜) (toLp 2 v) (toLp 2 (J *ᵥ v))).trans
    (mul_le_mul_of_nonneg_left (norm_toLp_splitGram_mulVec_le v) (norm_nonneg _))
  rw [hv, norm_neg, norm_one] at h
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

/-- Move the two frames by the same isometry in normalized coordinates, then absorb the
normalized form into the second matrix without enlarging its column bounds. -/
private theorem exists_frameGram_eq_conjTranspose_mul
    (g : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜)
    (d : Fin (r + 1) → 𝕜ˣ) (hd : ∀ i : Fin r, star (d i.castSucc : 𝕜) = d i.castSucc)
    (y : unitaryGroupOf (splitGram r (middleGram (κ := X) (1 : 𝕜)))) {L : ℝ}
    (hL : ∀ i, ‖toLp 2 ((y.val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜).col
      (besselFrame i))‖ ≤ L)
    (hM : ∀ i, ‖toLp 2 ((((y.val * besselFrameDilation d : GL (BesselIndex r X) 𝕜) :
      Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) * g *
      ((besselFrameDilation d)⁻¹ : GL (BesselIndex r X) 𝕜)).col (besselFrame i))‖ ≤ L) :
    ∃ U V : Matrix (BesselIndex r X) (Fin (r + 1)) 𝕜,
      frameGram (middleGram (star (d (Fin.last r) : 𝕜) * d (Fin.last r))) g = Uᴴ * V ∧
        (∀ i, ‖toLp 2 (U.col i)‖ ≤ ‖(d i : 𝕜)‖ * L) ∧
        ∀ i, ‖toLp 2 (V.col i)‖ ≤ ‖(d i : 𝕜)‖ * L := by
  let J := splitGram r (middleGram (κ := X) (1 : 𝕜))
  let D : GL (BesselIndex r X) 𝕜 := besselFrameDilation d
  let C : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜 := ↑(y.val * D)
  let Y : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜 := y.val
  let B : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜 := D
  have hy : star Y * J * Y = J := mem_unitaryGroupOf_iff.mp y.property
  have hCJ : Cᴴ * J * C = Bᴴ * J * B :=
    conjTranspose_mul_mul_mul_of_star_mul_mul_eq (A := J) (B := J) (x := Y) hy B B
  have hC : Cᴴ * J * C = splitGram r
      (middleGram (κ := X) (star (d (Fin.last r) : 𝕜) * d (Fin.last r))) := by
    rw [hCJ]
    simpa only [one_mul] using besselFrameDilation_conjTranspose_mul_mul (X := X) d hd (1 : 𝕜)
  refine ⟨C.submatrix id besselFrame, (J * (C * g)).submatrix id besselFrame, ?_, ?_, ?_⟩
  · ext i j
    rw [frameGram_apply, ← hC, Matrix.mul_assoc (Cᴴ * J) C g, Matrix.mul_assoc Cᴴ J (C * g)]
    simp only [conjTranspose_submatrix, Matrix.mul_apply, submatrix_apply, id_eq]
  · intro i
    have h := (norm_col_mul_besselFrameDilation Y d i).trans_le
      (mul_le_mul_of_nonneg_left (hL i) (norm_nonneg _))
    simpa only [col_apply', submatrix_apply, id_eq, C, D, Y, Units.val_mul] using h
  · intro i
    have he : C * g = (C * g * (↑D⁻¹ : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜)) * B := by
      simp only [B, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    have hV : ‖toLp 2 ((C * g).col (besselFrame i))‖ ≤ ‖(d i : 𝕜)‖ * L := by
      rw [he]
      exact (norm_col_mul_besselFrameDilation _ d i).trans_le
        (mul_le_mul_of_nonneg_left (hM i) (norm_nonneg _))
    have h : ‖toLp 2 ((J * (C * g)).col (besselFrame i))‖ ≤
        ‖toLp 2 ((C * g).col (besselFrame i))‖ := by
      rw [col_mul_eq_mulVec_col]
      exact norm_toLp_splitGram_mulVec_le _
    simpa only [col_apply', submatrix_apply, id_eq] using h.trans hV

/-- Suppose a point with inverse `y` and its translate by the inverse of the normalized `g`
have frame columns bounded by `b^(6n+29)`, with `n = r+1`. If the squared norm of each inverse
frame scale is at most
`b^(60n)`, then every unnormalized cross Gram entry is at most `b^(134n)` in norm and every
leading principal minor has squared norm at most `b^(270n²)`. The scale bound holds for inverse
frame scales `√N/κ^(r-i)` when `|κ| ≥ 1` and `N ≤ b^(60n)`. -/
theorem norm_frameGram_apply_and_norm_det_submatrix_castLE_sq_le_of_near
    (g : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) (d : Fin (r + 1) → 𝕜ˣ)
    (hd : ∀ i : Fin r, star (d i.castSucc : 𝕜) = d i.castSucc)
    {b : ℝ} (hscale : ∀ i, ‖(d i : 𝕜)‖ ^ 2 ≤ b ^ (60 * (r + 1)))
    (y : unitaryGroupOf (splitGram r (middleGram (κ := X) (1 : 𝕜))))
    (hbox : ∀ i, ‖toLp 2 ((y.val : Matrix (BesselIndex r X) (BesselIndex r X) 𝕜).col
      (besselFrame i))‖ ≤ b ^ (6 * (r + 1) + 29))
    (hbox' : ∀ i, ‖toLp 2 ((((y.val * besselFrameDilation d : GL (BesselIndex r X) 𝕜) :
      Matrix (BesselIndex r X) (BesselIndex r X) 𝕜) * g *
      ((besselFrameDilation d)⁻¹ : GL (BesselIndex r X) 𝕜)).col (besselFrame i))‖ ≤
        b ^ (6 * (r + 1) + 29)) :
    let Z := frameGram (middleGram (star (d (Fin.last r) : 𝕜) * d (Fin.last r))) g
    (∀ i j, ‖Z i j‖ ≤ b ^ (134 * (r + 1))) ∧
      ∀ l (hl : l ≤ r + 1), ‖(Z.submatrix (Fin.castLE hl) (Fin.castLE hl)).det‖ ^ 2 ≤
        b ^ (270 * (r + 1) ^ 2) := by
  have hpow := (one_le_norm_col_besselFrame_last y).trans (hbox (Fin.last r))
  have hodd : Odd (6 * (r + 1) + 29) := ⟨3 * (r + 1) + 14, by omega⟩
  have hb₀ : 0 ≤ b := hodd.pow_nonneg_iff.mp (zero_le_one.trans hpow)
  have hb : 1 ≤ b := le_of_not_gt fun h ↦ (pow_lt_one₀ hb₀ h (by omega)).not_ge hpow
  obtain ⟨U, V, hZ, hU, hV⟩ := exists_frameGram_eq_conjTranspose_mul g d hd y hbox hbox'
  dsimp only
  rw [hZ]
  have hcol (A : Matrix (BesselIndex r X) (Fin (r + 1)) 𝕜)
      (hA : ∀ i, ‖toLp 2 (A.col i)‖ ≤ ‖(d i : 𝕜)‖ * b ^ (6 * (r + 1) + 29)) (i : Fin (r + 1)) :
      ‖toLp 2 (A.col i)‖ ^ 2 ≤ b ^ (134 * (r + 1)) := by
    calc
      _ ≤ (‖(d i : 𝕜)‖ * b ^ (6 * (r + 1) + 29)) ^ 2 := by gcongr; exact hA i
      _ ≤ b ^ (60 * (r + 1)) * (b ^ (6 * (r + 1) + 29)) ^ 2 := by
        rw [mul_pow]
        gcongr
        exact hscale i
      _ ≤ _ := by simp only [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ hb (by omega)
  refine ⟨fun i j ↦ ?_, fun l hl ↦ ?_⟩
  · have he : (Uᴴ * V) i j = ⟪toLp 2 (U.col i), toLp 2 (V.col j)⟫_𝕜 := by
      simp [Matrix.mul_apply, EuclideanSpace.inner_toLp_toLp, col_apply, dotProduct, mul_comm]
    rw [he]
    refine (norm_inner_le_norm _ _).trans ?_
    nlinarith only [hcol U hU i, hcol V hV j, sq_nonneg (‖toLp 2 (U.col i)‖ - ‖toLp 2 (V.col j)‖)]
  · let e := Fin.castLE hl
    rw [submatrix_mul _ _ e id e Function.bijective_id, ← conjTranspose_submatrix]
    refine (norm_det_conjTranspose_mul_sq_le_prod _ _).trans ?_
    calc
      _ ≤ (∏ _ : Fin l, b ^ (134 * (r + 1))) * ∏ _ : Fin l, b ^ (134 * (r + 1)) := by
        gcongr with i _ i _ <;> first | exact hcol U hU (e i) | exact hcol V hV (e i)
      _ ≤ _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← pow_add]
        apply pow_le_pow_right₀ hb
        nlinarith only [Nat.mul_le_mul_left (134 * (r + 1)) hl]

end Matrix
