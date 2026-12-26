/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.GramSection.Isometry
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.NearTerm
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Graded
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Grading
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Length
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Sizes along the Gram section

Let `G` be the unitary group of the split form `J` of `diag(1_κ, -1)`, `f = (e₀, …, e_{ϱ-1}, z)`
the Bessel frame and `γ_Z = TauCeti.besselGramSection k Z` the Gram section at `Z` in the open
cell. An element of the Bessel subgroup moves the frame by its frame block and preserves the
discriminant of the frame Gram matrix. The columns of `z⁻¹` at the dual vectors `e*_m` are
combinations of the frame columns of `(s γ_Z z)⁻¹` and of `z⁻¹`, with coefficients from `Z⁻¹` and
from the inverse frame Gram matrix of `s γ_Z`. Bounding all columns of `z⁻¹` bounds `z`. Hence a
point `z` whose moved frame is bounded and such that `γ_Z z` has short right coset length for the
Bessel subgroup has operator norm at most `R ^ 5`.

## Main results

* `TauCeti.gramDisc_frameGram_mul_of_mem_besselS`: invariance of the discriminant.
* `TauCeti.inv_mulVec_single_eStar_eq`: the dual columns of `z⁻¹`.
* `TauCeti.norm_add_one_le_of_norm_col_inv_le_of_frame`: the norm from the columns of `z⁻¹`.
* `TauCeti.norm_le_of_rightCosetLength_besselGramSection_mul_le`: the bound `‖z‖ ≤ R ^ 5`.

## References

* Adapted from `New.inv_apply_eStar_eq_sum_frameVector`, `New.norm_inv_apply_eStar_le`
  and `New.norm_le_of_besselLength_gramSection_mul_le`
  in `src/New/Spanning/Bessel/OpenCellBound.lean` of the Lean project
  leanprover-community/riemann-hypothesis
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
  which descends from grh-lean (https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic,
  PBC). The source uses an explicit section matrix; the dual columns
  are recomputed here for main's `TauCeti.besselGramSection`.
-/

public section

open Matrix TauCeti.Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

local notation "T₁" => middleGram (κ := κ) (1 : ℂ)
local notation "mat(" g ")" =>
  (Units.val (Subtype.val g) : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
local notation "E" => (besselFrameMatrix : Matrix (BesselIndex ϱ κ) (Fin (ϱ + 1)) ℂ)

/-- An element of the Bessel subgroup moves the frame by its frame block: `s E = E s_E`, where
`s_E` is the block of `s` on the frame. -/
private theorem mul_frame_of_mem_besselS {s : unitaryGroupOf (splitGram ϱ T₁)}
    (hs : s ∈ besselS ϱ T₁) :
    mat(s) * E = E * mat(s).submatrix besselFrame besselFrame := by
  have hA : ∀ k b, (∀ a, besselFrame a = k → b ≤ a) →
      mat(s) k (besselFrame b) = (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) k
        (besselFrame b) := fun k b hk ↦ by
    have hc : ∀ (h : ϱ + 1 ≤ ϱ + 1) (a : Fin (ϱ + 1)), Fin.castLE h a = a := fun _ _ ↦ Fin.ext rfl
    have := apply_besselFrame_castLE_of_mem_partialUnitriangularSubgroup (le_refl (ϱ + 1))
      (le_refl _) hs k b (by simpa only [hc] using hk)
    convert this using 3 <;> exact Fin.ext rfl
  have h := submatrix_mul_of_apply_eq_one_apply
    (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) mat(s) id besselFrame_injective hA
  rw [Matrix.one_mul] at h
  rw [mul_besselFrameMatrix, h,
    ← mul_besselFrameMatrix (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ), Matrix.one_mul]

/-- Left multiplication by an element of the Bessel subgroup preserves the discriminant of the frame
Gram matrix. -/
theorem gramDisc_frameGram_mul_of_mem_besselS {s : unitaryGroupOf (splitGram ϱ T₁)}
    (hs : s ∈ besselS ϱ T₁) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    gramDisc 1 (frameGram T₁ (mat(s) * γ)) = gramDisc 1 (frameGram T₁ γ) := by
  have h (j : Fin (ϱ + 2)) : frameMinor T₁ (mat(s) * γ) j = frameMinor T₁ γ j := by
    have := frameMinor_inv_mul_mul (s := s⁻¹) (s' := 1) (inv_mem hs) (one_mem _) γ j
      (by have := j.is_le; omega)
    simpa only [inv_inv, OneMemClass.coe_one, Units.val_one, Matrix.mul_one] using this
  have hdet (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
      (frameGram T₁ M).det = frameMinor T₁ M (Fin.last _) := by
    rw [frameMinor_def]
    exact (det_submatrix_equiv_self (Fin.castOrderIso rfl).toEquiv _).symm
  have hcor (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
      ((frameGram T₁ M).submatrix Fin.castSucc Fin.castSucc).det =
        frameMinor T₁ M (Fin.last ϱ).castSucc := by
    rw [frameMinor_def]
    -- `frameMinor` at the last-but-one index is this corner minor, by definition.
    rfl
  rw [gramDisc_def, gramDisc_def, hdet, hdet, hcor, hcor, h, h]

/-- A column of a matrix has Euclidean norm at most the operator norm of the matrix. -/
private theorem norm_toLp_col_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) (j : m) : ‖WithLp.toLp 2 (A.col j)‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (Pi.single j 1))
  have hcol : A *ᵥ Pi.single j 1 = A.col j := by
    ext i
    simp [Matrix.mulVec_single]
  have h1 : ‖WithLp.toLp 2 (Pi.single (M := fun _ : m ↦ ℂ) j 1)‖ = 1 :=
    by rw [PiLp.toLp_single, PiLp.norm_single, norm_one]
  rw [h1, mul_one, hcol] at h
  exact h

/-- **Entries of the frame Gram matrix of `Y z⁻¹`.** If the frame columns of `Y⁻¹` and of `z⁻¹`
have norm at most `M`, then the entries of the frame Gram matrix of `Y z⁻¹` have norm at most
`M ^ 2`. -/
theorem norm_frameGram_mul_inv_apply_le {Y z : unitaryGroupOf (splitGram ϱ T₁)} {M : ℝ}
    (hY : ∀ a, ‖WithLp.toLp 2 (mat(Y⁻¹).col (besselFrame a))‖ ≤ M)
    (hz : ∀ a, ‖WithLp.toLp 2 (mat(z⁻¹).col (besselFrame a))‖ ≤ M) (a b : Fin (ϱ + 1)) :
    ‖frameGram T₁ (mat(Y) * mat(z⁻¹)) a b‖ ≤ M ^ 2 := by
  have h := norm_frameGram_apply_le (mat(Y) * mat(z⁻¹)) (fun _ ↦ 1) (fun _ ↦ by simp)
    (S := 1) (fun _ ↦ by simp) Y⁻¹ hY (fun i ↦ by
      have he : mat(Y⁻¹) * (mat(Y) * mat(z⁻¹)) = mat(z⁻¹) := by
        rw [← Matrix.mul_assoc, InvMemClass.coe_inv, Units.inv_mul, Matrix.one_mul]
      simpa [he] using hz i) a b
  simpa using h

omit [Fintype κ] in
/-- The column `m < ϱ` of the normalized frame is `e*_m` minus a combination of `e₀, …, e_{ϱ-1}`:
`e*_m = Φ e_m + E β` with `β_i = ā_i a_m / 2` for `i < ϱ` and `β_ϱ = 0`. -/
private theorem single_eStar_eq_besselNormalizedFrame_mulVec_add (k : κ) (a : Fin (ϱ + 1) → ℂ)
    (t : ℂ) (m : Fin ϱ) :
    Pi.single (Sum.inr (Sum.inr m)) 1 =
      besselNormalizedFrame (r := ϱ) k a t *ᵥ Pi.single m.castSucc 1 +
        E *ᵥ Fin.lastCases 0 (fun i ↦ star (a i.castSucc) * a m.castSucc / 2) := by
  ext i
  rcases i with i | ((i | i) | i)
  · simp [besselNormalizedFrame_def, Matrix.mulVec_single, (Fin.castSucc_lt_last m).ne,
      vecMulVec_apply]
    ring
  · simp [besselNormalizedFrame_def, Matrix.mulVec_single, (Fin.castSucc_lt_last m).ne]
  · simp [besselNormalizedFrame_def, besselDualFrameOfGram_apply, Matrix.mulVec_single,
      (Fin.castSucc_lt_last m).ne]
  · simp [besselNormalizedFrame_def, Matrix.mulVec_single, Pi.single_apply, eq_comm]

/-- For `s` in the Bessel subgroup, with frame block `s_E`, the frame Gram matrices `Z' = Z(s γ)`
and `Z = Z(γ)` satisfy `Z'ᴴ s_E = Zᴴ`. -/
private theorem conjTranspose_frameGram_mul_mul_submatrix {s : unitaryGroupOf (splitGram ϱ T₁)}
    (hs : s ∈ besselS ϱ T₁) (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ) :
    (frameGram T₁ (mat(s) * γ))ᴴ * mat(s).submatrix besselFrame besselFrame =
      (frameGram T₁ γ)ᴴ := by
  have hu : mat(s)ᴴ * splitGram ϱ T₁ * mat(s) = splitGram ϱ T₁ :=
    mem_unitaryGroupOf_iff.1 s.property
  rw [← frameColumns_gram, ← frameColumns_gram, ← besselFrameMatrix_eq_submatrix]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_splitGram_middleGram_one,
    Matrix.mul_assoc]
  rw [← mul_frame_of_mem_besselS hs]
  congr 2
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hu]

/-- **The dual columns of `z⁻¹`.** Let `Z` lie in the open cell, `γ_Z` be the Gram section, `s` lie
in the Bessel subgroup and `Y = s γ_Z z`. With `Z' = Z(s γ_Z)` and `a` the last row of `Zᴴ⁻¹`,
the column of `z⁻¹` at `e*_m` is `Y⁻¹ E Z'ᴴ⁻¹ e_m + z⁻¹ E β`, where `β_i = ā_i a_m / 2` for `i < ϱ`
and `β_ϱ = 0`. -/
theorem inv_mulVec_single_eStar_eq (k : κ) {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ}
    (hZ : Z ∈ besselOpenCell ℂ ϱ) {s z : unitaryGroupOf (splitGram ϱ T₁)}
    (hs : s ∈ besselS ϱ T₁) (m : Fin ϱ) :
    mat(z⁻¹) *ᵥ Pi.single (Sum.inr (Sum.inr m)) 1 =
      (mat((s * besselGramSection k Z * z)⁻¹) * E *
          (frameGram T₁ (mat(s) * mat(besselGramSection k Z)))ᴴ⁻¹) *ᵥ Pi.single m.castSucc 1 +
        (mat(z⁻¹) * E) *ᵥ Fin.lastCases 0
          (fun i ↦ star ((Zᴴ)⁻¹ (Fin.last ϱ) i.castSucc) * (Zᴴ)⁻¹ (Fin.last ϱ) m.castSucc / 2) := by
  set γ := besselGramSection k Z
  have hγ : mat(γ) = besselGramSectionMatrix k Z := coe_besselGramSection k hZ
  have hZu : IsUnit (Zᴴ).det :=
    (isUnit_iff_isUnit_det _).1 (mem_besselOpenCell_iff.1 hZ).1.star
  have hN : mat(γ) * besselNormalizedFrame k ((Zᴴ)⁻¹ (Fin.last ϱ))
      (Real.sqrt (1 - ‖(Zᴴ)⁻¹ (Fin.last ϱ) (Fin.last ϱ)‖ ^ 2)) = E * (Zᴴ)⁻¹ := by
    have h := besselGramSectionMatrix_mul_besselGramFrame_conjTranspose k hZ
    rw [besselGramFrame_def, ← hγ, ← Matrix.mul_assoc, ← besselFrameMatrix_eq_submatrix] at h
    rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ hZu, Matrix.mul_one]
  have hF : (frameGram T₁ (mat(s) * mat(γ)))ᴴ⁻¹ =
      mat(s).submatrix besselFrame besselFrame * (Zᴴ)⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [← Matrix.mul_assoc, conjTranspose_frameGram_mul_mul_submatrix hs,
      frameGram_besselGramSection k hZ, mul_nonsing_inv _ hZu]
  have hγγ : mat(γ⁻¹) * mat(γ) = 1 := by rw [InvMemClass.coe_inv, Units.inv_mul]
  have hinv : mat((s * γ * z)⁻¹) * mat(s) = mat(z⁻¹) * mat(γ⁻¹) := by
    have h : (s * γ * z)⁻¹ * s = z⁻¹ * γ⁻¹ := by group
    simpa only [Subgroup.coe_mul, Units.val_mul] using congrArg (fun g ↦ mat(g)) h
  rw [single_eStar_eq_besselNormalizedFrame_mulVec_add k _
      (Real.sqrt (1 - ‖(Zᴴ)⁻¹ (Fin.last ϱ) (Fin.last ϱ)‖ ^ 2)) m, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 2
  rw [hF, Matrix.mul_assoc _ E, ← Matrix.mul_assoc E, ← mul_frame_of_mem_besselS hs,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hinv, Matrix.mul_assoc _ _ E, Matrix.mul_assoc,
    Matrix.mul_assoc (mat(γ⁻¹)), ← hN, ← Matrix.mul_assoc (mat(γ⁻¹)), hγγ, Matrix.one_mul]

/-- A combination of frame columns of `A` has norm at most the combination of their norms. -/
private theorem norm_toLp_mul_frame_mulVec_le (A : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) ℂ)
    (w : Fin (ϱ + 1) → ℂ) :
    ‖WithLp.toLp 2 ((A * E) *ᵥ w)‖ ≤
      ∑ c, ‖w c‖ * ‖WithLp.toLp 2 (A.col (besselFrame c))‖ := by
  have h : WithLp.toLp 2 ((A * E) *ᵥ w) =
      ∑ c, w c • WithLp.toLp 2 (A.col (besselFrame c)) := by
    rw [mul_besselFrameMatrix]
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [norm_smul]

/-- **The dual columns of `z⁻¹` are bounded.** In the setting of `inv_mulVec_single_eStar_eq`, if
the frame columns of `Y⁻¹` and `z⁻¹` have norm at most `M`, and `Z⁻¹` and `Z'⁻¹` have operator norm
at most `R`, then the column of `z⁻¹` at `e*_m` has norm at most `(ϱ + 1) (R + R²) M`. -/
private theorem norm_col_inv_eStar_le (k : κ) {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ}
    (hZ : Z ∈ besselOpenCell ℂ ϱ) {s z : unitaryGroupOf (splitGram ϱ T₁)}
    (hs : s ∈ besselS ϱ T₁) {M R : ℝ}
    (hY : ∀ a, ‖WithLp.toLp 2
      (mat((s * besselGramSection k Z * z)⁻¹).col (besselFrame a))‖ ≤ M)
    (hz : ∀ a, ‖WithLp.toLp 2 (mat(z⁻¹).col (besselFrame a))‖ ≤ M) (hZR : ‖Z⁻¹‖ ≤ R)
    (hZ'R : ‖(frameGram T₁ (mat(s) * mat(besselGramSection k Z)))⁻¹‖ ≤ R) (m : Fin ϱ) :
    ‖WithLp.toLp 2 (mat(z⁻¹).col (Sum.inr (Sum.inr m)))‖ ≤ (ϱ + 1) * (R + R ^ 2) * M := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hZR
  have hcol : mat(z⁻¹).col (Sum.inr (Sum.inr m)) =
      mat(z⁻¹) *ᵥ Pi.single (Sum.inr (Sum.inr m)) 1 := by
    ext i
    simp [Matrix.mulVec_single]
  have hentry (C : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ) (i j) : ‖C i j‖ ≤ ‖C‖ :=
    norm_apply_le_l2_opNorm C i j
  have ha (i : Fin (ϱ + 1)) : ‖(Zᴴ)⁻¹ (Fin.last ϱ) i‖ ≤ R := by
    rw [← conjTranspose_nonsing_inv, conjTranspose_apply, norm_star]
    exact (hentry _ _ _).trans hZR
  rw [hcol, inv_mulVec_single_eStar_eq k hZ hs m, WithLp.toLp_add]
  refine (norm_add_le _ _).trans ?_
  rw [← Matrix.mulVec_mulVec]
  refine (add_le_add (norm_toLp_mul_frame_mulVec_le _ _) (norm_toLp_mul_frame_mulVec_le _ _)).trans
    ?_
  have h1 (c : Fin (ϱ + 1)) : ‖((frameGram T₁ (mat(s) * mat(besselGramSection k Z)))ᴴ⁻¹ *ᵥ
      Pi.single m.castSucc 1) c‖ ≤ R := by
    have he : ((frameGram T₁ (mat(s) * mat(besselGramSection k Z)))ᴴ⁻¹ *ᵥ
        Pi.single m.castSucc 1) c =
          (frameGram T₁ (mat(s) * mat(besselGramSection k Z)))ᴴ⁻¹ c m.castSucc := by
      simp [Matrix.mulVec_single]
    rw [he, ← conjTranspose_nonsing_inv, conjTranspose_apply, norm_star]
    exact (hentry _ _ _).trans hZ'R
  have h2 (c : Fin (ϱ + 1)) : ‖(Fin.lastCases 0 (fun i : Fin ϱ ↦
      star ((Zᴴ)⁻¹ (Fin.last ϱ) i.castSucc) * (Zᴴ)⁻¹ (Fin.last ϱ) m.castSucc / 2) c : ℂ)‖ ≤
      R ^ 2 := by
    induction c using Fin.lastCases with
    | last => simpa using sq_nonneg R
    | cast i =>
      rw [Fin.lastCases_castSucc, norm_div, norm_mul, norm_star, Complex.norm_ofNat, sq]
      have := mul_le_mul (ha i.castSucc) (ha m.castSucc) (norm_nonneg _) hR
      linarith [mul_nonneg (norm_nonneg ((Zᴴ)⁻¹ (Fin.last ϱ) i.castSucc))
        (norm_nonneg ((Zᴴ)⁻¹ (Fin.last ϱ) m.castSucc))]
  calc _ ≤ ∑ _c : Fin (ϱ + 1), R * M + ∑ _c : Fin (ϱ + 1), R ^ 2 * M := by
        exact add_le_add
          (Finset.sum_le_sum fun c _ ↦ mul_le_mul (h1 c) (hY c) (norm_nonneg _) hR)
          (Finset.sum_le_sum fun c _ ↦ mul_le_mul (h2 c) (hz c) (norm_nonneg _) (sq_nonneg R))
    _ = (ϱ + 1) * (R + R ^ 2) * M := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **A norm bound from the columns of the inverse.** If the columns of `z⁻¹` at the frame vectors
and at the dual vectors `e*_m` have norm at most `M ≥ 1`, then `‖z‖ + 1 ≤ (4 ϱ + 4) M`. -/
theorem norm_add_one_le_of_norm_col_inv_le_of_frame {z : unitaryGroupOf (splitGram ϱ T₁)} {M : ℝ}
    (hM : 1 ≤ M) (hframe : ∀ a, ‖WithLp.toLp 2 (mat(z⁻¹).col (besselFrame a))‖ ≤ M)
    (hdual : ∀ m : Fin ϱ, ‖WithLp.toLp 2 (mat(z⁻¹).col (Sum.inr (Sum.inr m)))‖ ≤ M) :
    ‖mat(z)‖ + 1 ≤ (4 * ϱ + 4) * M := by
  set g := gradedSplitEquiv κ ϱ
  let y := (splitGramGrading κ ϱ (1 : ℂ)).unitaryGroupEquiv z
  have hy (w : unitaryGroupOf (splitGram ϱ T₁)) :
      (((splitGramGrading κ ϱ (1 : ℂ)).unitaryGroupEquiv w : GL (κ ⊕ Fin (2 * ϱ + 1)) ℂ) :
        Matrix (κ ⊕ Fin (2 * ϱ + 1)) (κ ⊕ Fin (2 * ϱ + 1)) ℂ) = mat(w).submatrix g g := by
    rw [Matrix.Grading.coe_unitaryGroupEquiv, splitGramGrading_indexEquiv, Equiv.symm_symm]
  have hstring (i : BesselIndex ϱ κ) (hi : ∀ x : κ, i ≠ Sum.inr (Sum.inl (Sum.inl x))) :
      ‖WithLp.toLp 2 (mat(z⁻¹).col i)‖ ≤ M := by
    rcases i with b | ((x | u) | b)
    · simpa using hframe b.castSucc
    · exact absurd rfl (hi x)
    · simpa [BesselIndex.z] using hframe (Fin.last ϱ)
    · exact hdual b
  have hcol (a : Fin (2 * ϱ + 1)) : ‖WithLp.toLp 2 (((y⁻¹ : GL (κ ⊕ Fin (2 * ϱ + 1)) ℂ) :
      Matrix (κ ⊕ Fin (2 * ϱ + 1)) (κ ⊕ Fin (2 * ϱ + 1)) ℂ).col (.inr a))‖ ≤ M := by
    have hinv : ((y⁻¹ : GL (κ ⊕ Fin (2 * ϱ + 1)) ℂ) :
        Matrix (κ ⊕ Fin (2 * ϱ + 1)) (κ ⊕ Fin (2 * ϱ + 1)) ℂ) = mat(z⁻¹).submatrix g g := by
      rw [← hy, map_inv]
      -- What remains is the coercion of `z⁻¹` in two forms that agree by definition.
      rfl
    rw [hinv]
    -- A column of a submatrix is a composite, by definition of `Matrix.submatrix`.
    have he : (mat(z⁻¹).submatrix g g).col (.inr a) = mat(z⁻¹).col (g (.inr a)) ∘ g := rfl
    rw [he, PiLp.norm_toLp_comp_equiv]
    refine hstring _ fun x hx ↦ ?_
    have := congrArg g.symm hx
    simp [g] at this
  have h := norm_add_one_le_of_norm_col_inv_le y hM hcol
  have hnorm : ‖mat(z)‖ ≤ ‖((y : GL (κ ⊕ Fin (2 * ϱ + 1)) ℂ) :
      Matrix (κ ⊕ Fin (2 * ϱ + 1)) (κ ⊕ Fin (2 * ϱ + 1)) ℂ)‖ := by
    have hz : mat(z) = (mat(z).submatrix g g).submatrix g.symm g.symm := by
      simp
    rw [hz, ← hy]
    exact l2_opNorm_submatrix_le _ g.symm.injective g.symm.injective
  push_cast at h
  linarith


/-- An element of right coset length at most `M` for the Bessel subgroup has a representative
`s g`, `s` in the Bessel subgroup, of norm at most `M`. -/
private theorem exists_mem_besselS_norm_mul_le {g : unitaryGroupOf (splitGram ϱ T₁)} {M : ℝ}
    (h : (besselS ϱ T₁).rightCosetLength g ≤ M) : ∃ s ∈ besselS ϱ T₁, ‖mat(s * g)‖ ≤ M := by
  obtain ⟨s, hs⟩ := (besselS ϱ T₁).exists_norm_eq_rightCosetOpNorm
    (Unitary.isUnit_coe (U := ⟨_, splitGram_middleGram_one_mem_unitary⟩))
    (isClosed_partialUnitriangularSubgroup _ _) g
  rw [Subgroup.rightCosetLength_def] at h
  exact ⟨s, s.property, hs.le.trans (by linarith)⟩

/-- **The size of `z` along the Gram section.** Let `8 (ϱ + 1) ≤ M`, `M ^ (9 (ϱ + 1)) ≤ R`,
`M⁻¹ ≤ gramDisc 1 Z` and `‖Z⁻¹‖ ≤ R`. If the columns of `z⁻¹` at the frame vectors have norm at most
`M` and the right coset length of `γ_Z z` for the Bessel subgroup is at most `M`, where
`γ_Z = besselGramSection k Z`, then `‖z‖ ≤ R ^ 5`. -/
theorem norm_le_of_rightCosetLength_besselGramSection_mul_le (k : κ)
    {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) ℂ} {z : unitaryGroupOf (splitGram ϱ T₁)} {M R : ℝ}
    (h_size : 8 * (ϱ + 1) ≤ M) (h_pow : M ^ (9 * (ϱ + 1)) ≤ R) (h_disc : M⁻¹ ≤ gramDisc 1 Z)
    (hZ_inv : ‖Z⁻¹‖ ≤ R) (hz : ∀ a, ‖WithLp.toLp 2 (mat(z⁻¹).col (besselFrame a))‖ ≤ M)
    (h_len : (besselS ϱ T₁).rightCosetLength (besselGramSection k Z * z) ≤ M) :
    ‖mat(z)‖ ≤ R ^ 5 := by
  have hϱ : (0 : ℝ) ≤ ϱ := Nat.cast_nonneg ϱ
  have hM : 1 ≤ M := by linarith [hϱ]
  have hnM : (ϱ + 1 : ℝ) ≤ M := by linarith [hϱ]
  have hMR : M ≤ R := (le_self_pow₀ hM (by omega)).trans h_pow
  have hR : 1 ≤ R := hM.trans hMR
  have h8R : 8 * (ϱ + 1) ≤ R := h_size.trans hMR
  have hZ_mem : Z ∈ besselOpenCell ℂ ϱ :=
    mem_besselOpenCell_iff_gramDisc_pos.2 ((inv_pos.2 (by linarith)).trans_le h_disc)
  set γ := besselGramSection k Z
  obtain ⟨s, hs, hYnorm⟩ := exists_mem_besselS_norm_mul_le h_len
  rw [← mul_assoc] at hYnorm
  set Y := s * γ * z
  have hY (a : Fin (ϱ + 1)) : ‖WithLp.toLp 2 (mat(Y⁻¹).col (besselFrame a))‖ ≤ M := by
    refine (norm_toLp_col_le _ _).trans ?_
    have h := norm_val_inv_of_mem_unitaryGroupOf splitGram_middleGram_one_mem_unitary Y.property
    exact h.le.trans hYnorm
  have hYz : mat(Y) * mat(z⁻¹) = mat(s) * mat(γ) := by
    -- `mat(·)` is multiplicative: the coercions to `GL` and to matrices are monoid maps.
    rw [show mat(Y) * mat(z⁻¹) = mat(Y * z⁻¹) from rfl,
      show Y * z⁻¹ = s * γ by simp only [Y, mul_inv_cancel_right]]
    rfl
  have hZ'R : ‖(frameGram T₁ (mat(s) * mat(γ)))⁻¹‖ ≤ R := by
    have hentry (a b : Fin (ϱ + 1)) : ‖frameGram T₁ (mat(s) * mat(γ)) a b‖ ≤ M ^ 2 := by
      simpa only [hYz] using norm_frameGram_mul_inv_apply_le hY hz a b
    have hdisc : M⁻¹ ≤ gramDisc 1 (frameGram T₁ (mat(s) * mat(γ))) := by
      rwa [gramDisc_frameGram_mul_of_mem_besselS hs, frameGram_besselGramSection k hZ_mem]
    exact (isBoundedInCell_iff.1 <| isBoundedInCell_of_inv_le_gramDisc hnM hentry hdisc
      ((pow_le_pow_right₀ hM (by omega)).trans h_pow)).2.2.1
  have hR4 : 0 ≤ R ^ 4 := by positivity
  have hdual (m : Fin ϱ) : ‖WithLp.toLp 2 (mat(z⁻¹).col (Sum.inr (Sum.inr m)))‖ ≤ R ^ 4 := by
    refine (norm_col_inv_eStar_le k hZ_mem hs hY hz hZ_inv hZ'R m).trans ?_
    have h1 : R + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
    calc (ϱ + 1) * (R + R ^ 2) * M ≤ (R / 8) * (2 * R ^ 2) * R := by
          gcongr
          linarith [h8R]
      _ ≤ R ^ 4 := by nlinarith
  have hframe (a : Fin (ϱ + 1)) : ‖WithLp.toLp 2 (mat(z⁻¹).col (besselFrame a))‖ ≤ R ^ 4 :=
    (hz a).trans (hMR.trans (le_self_pow₀ hR (by norm_num)))
  have h := norm_add_one_le_of_norm_col_inv_le_of_frame (one_le_pow₀ hR) hframe hdual
  have h4 : (4 * ϱ + 4) * R ^ 4 ≤ R * R ^ 4 := by
    gcongr
    linarith
  calc ‖mat(z)‖ ≤ ‖mat(z)‖ + 1 := by linarith
    _ ≤ R * R ^ 4 := h.trans h4
    _ = R ^ 5 := by ring

end TauCeti
