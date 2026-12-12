/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Basic
public import TauCeti.Topology.Instances.Matrix

/-!
# Realizing cross Gram matrices of Bessel frames

In the split Hermitian space, fix the standard frame of isotropic vectors followed by the
negative unit vector. For an invertible matrix `Z` whose inverse has last diagonal entry of
modulus at most one, we continuously choose a second frame with the same Gram matrix and with
cross Gram `Z` against the standard frame. These frames supply the prescribed columns of an
isometry realizing the cross Gram. Normalizing the second frame on the right by `Z⁻¹` reduces
the cross Gram condition to the identity.

`TauCeti.besselGramFrame` is an entrywise adaptation of `New.RealPlace.sectionFrame Z Zᴴ`;
its normalized coefficients use `New.RealPlace.sectionCoeff`. The Bessel coordinates and
open-cell condition are those of `New.RealPlace.gramSection`. All three are from
`grh/src/New/Spanning/Bessel/GramSection.lean` of lsernau/grh-lean, revision `72fead1`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The Lean code is
adapted from the open Tau Ceti pull request #48599 by sqrt-of-2.

## Main results

* `TauCeti.besselGramFrame`, with cross Gram `Z` (`besselGramFrame_crossGram`), the self-Gram of
  the standard frame (`besselGramFrame_selfGram`) and continuity (`continuousOn_besselGramFrame`).
* `besselGramFrame_crossGram_left`, `besselGramFrame_crossGram_right`: the cross Grams as products.
* `besselFrame_selfGram`: the self-Gram of the standard frame, as a product.
-/

public section

open Matrix

namespace TauCeti

open Fin

variable {r : ℕ} {κ : Type*} [DecidableEq κ]

-- The columns have cross Gram equal to the identity with the standard frame. The positive
-- coordinate at `k` corrects the norm of the last column without changing this cross Gram.
private noncomputable def normalizedFrame (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ) :
    Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  of fun i ↦ match i with
  | .inl j => lastCases (-star (a j.castSucc) * a (last r))
      (fun l ↦ -(star (a j.castSucc) * a l.castSucc) / 2)
  | .inr (.inl (.inl j)) => Pi.single (last r) (if j = k then t else 0)
  | .inr (.inl (.inr _)) => Pi.single (last r) (-1)
  | .inr (.inr j) => Pi.single j.castSucc 1

local notation "J" => splitGram r (middleGram (κ := κ) (1 : ℂ))

private theorem normalizedFrame_cross [Fintype κ] (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ) :
    (J * normalizedFrame k a t).submatrix besselFrame id = 1 := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, normalizedFrame, Matrix.one_apply,
      Pi.single_apply, Fin.castSucc_ne_last, Fin.castSucc_inj, eq_comm]

private theorem normalizedFrame_gram [Fintype κ] (k : κ) (a : Fin (r + 1) → ℂ) (t : ℂ)
    (ht : star t * t = 1 - star (a (last r)) * a (last r)) :
    (normalizedFrame k a t)ᴴ * J * normalizedFrame k a t = -vecMulVec (star a) a := by
  have ht' : starRingEnd ℂ t * t = 1 - star (a (last r)) * a (last r) := by
    rwa [starRingEnd_apply]
  rw [Matrix.mul_assoc]
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, conjTranspose_apply, normalizedFrame,
      of_apply, Pi.single_apply, lastCases_last, lastCases_castSucc] <;>
    simp only [RCLike.star_def, neg_mul, star_neg, star_mul', RingHomCompTriple.comp_apply,
      RingHom.id_apply, splitGram_inl_inl, mul_neg, zero_mul, neg_zero, Finset.sum_const_zero,
      splitGram_inl_middle, ↓reduceIte, eq_comm, apply_ite, mul_zero, ite_self, Finset.univ_unique,
      PUnit.default_eq_unit, mul_one, add_zero, splitGram_inl_eStar, Matrix.one_apply,
      castSucc_ne_last, star_zero, splitGram_middle_inl, splitGram_middle_middle,
      middleGram_inl_inl, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ, middleGram_inl_inr,
      splitGram_middle_eStar, zero_add, ht', star_one, middleGram_inr_inl, middleGram_inr_inr,
      neg_neg, Finset.sum_const, Finset.card_singleton, one_smul, splitGram_eStar_inl,
      splitGram_eStar_middle, splitGram_eStar_eStar, Matrix.neg_apply, vecMulVec_apply,
      Pi.star_apply, castSucc_inj, neg_inj, star_div₀, star_ofNat] <;> ring

private theorem continuous_normalizedFrame (k : κ) :
    Continuous (fun p : (Fin (r + 1) → ℂ) × ℂ ↦ normalizedFrame k p.1 p.2) := by
  refine continuous_matrix fun i j ↦ ?_
  induction j using Fin.lastCases <;> rcases i with i | ((i | i) | i) <;>
    simp only [normalizedFrame, of_apply, lastCases_last, lastCases_castSucc, Pi.single_apply] <;>
    first | fun_prop | split_ifs <;> fun_prop

/-- The chosen columns with prescribed cross Gram `Z` against the standard Bessel frame.
The positive coordinate `k` supplies the correction to the self-Gram. If `Z` is invertible
and the last diagonal entry of `Z⁻¹` has norm at most one, the self-Gram equals that of the
standard frame: `-1` in the last diagonal entry and zero everywhere else. -/
noncomputable def besselGramFrame (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    Matrix (BesselIndex r κ) (Fin (r + 1)) ℂ :=
  normalizedFrame k (Z⁻¹ (last r)) (Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2)) * Z

private theorem besselGramFrame_row (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (i : BesselIndex r κ) :
    (besselGramFrame k Z).row i =
      (normalizedFrame k (Z⁻¹ (last r))
        (Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2))).row i ᵥ* Z := by
  rw [besselGramFrame, Matrix.row_mul_eq_vecMul_row]

/-- The `e_i` row is the corresponding coefficient row of the normalized frame multiplied
by `Z`. The coefficient at a non-last index has a factor of `1/2`. -/
theorem besselGramFrame_apply_inl (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (i : Fin r) (j : Fin (r + 1)) :
    besselGramFrame k Z (.inl i) j =
      (lastCases (-star (Z⁻¹ (last r) i.castSucc) * Z⁻¹ (last r) (last r))
        (fun l ↦ -(star (Z⁻¹ (last r) i.castSucc) * Z⁻¹ (last r) l.castSucc) / 2) ᵥ* Z) j := by
  simpa only [Matrix.row_apply, normalizedFrame, Matrix.row_of] using
    congrFun (besselGramFrame_row k Z (.inl i)) j

/-- Only the positive coordinate at `k` can be nonzero; its row is a multiple of the last
row of `Z`, with coefficient given by the square root of the inverse-corner defect. -/
@[simp] theorem besselGramFrame_apply_x (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (i : κ) (j : Fin (r + 1)) :
    besselGramFrame k Z (.inr (.inl (.inl i))) j =
      (if i = k then (Real.sqrt (1 - ‖Z⁻¹ (last r) (last r)‖ ^ 2) : ℂ) else 0) * Z (last r) j := by
  simpa only [Matrix.row_apply, normalizedFrame, Matrix.row_of, Matrix.single_vecMul, Pi.smul_apply,
    smul_eq_mul] using congrFun (besselGramFrame_row k Z (.inr (.inl (.inl i)))) j

/-- The row at the negative coordinate `z` is the negative of the last row of `Z`. -/
@[simp] theorem besselGramFrame_apply_z (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (j : Fin (r + 1)) :
    besselGramFrame k Z (BesselIndex.z r κ) j = -Z (last r) j := by
  simpa only [Matrix.row_apply, BesselIndex.z, normalizedFrame, Matrix.row_of, Matrix.single_vecMul,
    Pi.smul_apply, smul_eq_mul, neg_one_mul] using
    congrFun (besselGramFrame_row k Z (BesselIndex.z r κ)) j

/-- The row at `e*_i` is row `i.castSucc` of `Z`. -/
@[simp] theorem besselGramFrame_apply_eStar (k : κ) (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
    (i : Fin r) (j : Fin (r + 1)) :
    besselGramFrame k Z (.inr (.inr i)) j = Z i.castSucc j := by
  simpa only [Matrix.row_apply, normalizedFrame, Matrix.row_of, Matrix.single_one_vecMul] using
    congrFun (besselGramFrame_row k Z (.inr (.inr i))) j

/-- The cross Gram with the standard Bessel frame is `Z`, with no restriction on `Z`. -/
@[simp] theorem besselGramFrame_crossGram [Fintype κ] (k : κ)
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) :
    (J * besselGramFrame k Z).submatrix besselFrame id = Z := by
  rw [besselGramFrame, ← Matrix.mul_assoc,
    Matrix.submatrix_mul _ _ besselFrame id id Function.bijective_id]
  simp only [normalizedFrame_cross, Matrix.submatrix_id_id, Matrix.one_mul]

local notation "E" => Matrix.submatrix (1 : Matrix (BesselIndex r κ) (BesselIndex r κ) ℂ)
  (Equiv.refl _) (besselFrame (ϱ := r) (κ := κ))

/-- The cross Gram `Eᴴ J Φ` with the standard frame `E` as a matrix product: it is `Z`. -/
theorem besselGramFrame_crossGram_left [Fintype κ] (k : κ)
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : Eᴴ * J * besselGramFrame k Z = Z := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun₂ (besselGramFrame_crossGram k Z) i j

/-- The conjugate cross Gram `Φᴴ J E` with the standard frame `E` is `Zᴴ`. -/
theorem besselGramFrame_crossGram_right [Fintype κ] (k : κ)
    (Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) : (besselGramFrame k Z)ᴴ * J * E = Zᴴ := by
  have hJ : (J).IsHermitian := isHermitian_splitGram (isHermitian_middleGram (by simp))
  simpa only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, hJ.eq] using
    congrArg conjTranspose (besselGramFrame_crossGram_left k Z)

/-- The self-Gram `Eᴴ J E` of the standard frame `E`: its last diagonal entry is `-1` and all
others are zero. -/
theorem besselFrame_selfGram [Fintype κ] : Eᴴ * J * E = single (last r) (last r) (-1) := by
  simpa only [middleGram_inr_inr] using frameColumns_gram_self (ϱ := r) (middleGram (κ := κ) 1)

/-- At every invertible `Z` with inverse corner of norm at most one, the chosen frame has the
same self-Gram as the standard frame: the last diagonal entry is `-1` and all others are zero. -/
theorem besselGramFrame_selfGram [Fintype κ] (k : κ) {Z : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ}
    (hZ : IsUnit Z) (h : ‖Z⁻¹ (last r) (last r)‖ ≤ 1) :
    (besselGramFrame k Z)ᴴ * J * besselGramFrame k Z = single (last r) (last r) (-1) := by
  let a := Z⁻¹.row (last r)
  let t := Real.sqrt (1 - ‖a (last r)‖ ^ 2)
  have ht_sq : t ^ 2 = 1 - ‖a (last r)‖ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by
      simpa [a] using pow_le_pow_left₀ (norm_nonneg _) h 2))
  have ht : star (t : ℂ) * t = 1 - star (a (last r)) * a (last r) := by
    simpa only [Complex.star_def, Complex.conj_ofReal, Complex.conj_mul', Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_mul, pow_two] using congrArg Complex.ofReal ht_sq
  have hrow : a ᵥ* Z = Pi.single (last r) 1 := by
    dsimp only [a]
    rw [← Matrix.row_mul_eq_vecMul_row,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ)]
    funext j
    simp only [Matrix.row_apply, Matrix.one_eq_pi_single]
  calc
    _ = Zᴴ * ((normalizedFrame k a t)ᴴ * J * normalizedFrame k a t) * Z := by
      simp only [besselGramFrame, conjTranspose_mul, Matrix.mul_assoc, a, t, Matrix.row_apply']
    _ = -vecMulVec (star (a ᵥ* Z)) (a ᵥ* Z) := by
      rw [normalizedFrame_gram k a t ht]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
        Matrix.mulVec_conjTranspose, star_star]
    _ = _ := by
      rw [hrow, Pi.star_single, star_one, ← Matrix.single_eq_single_vecMulVec_single,
        Matrix.single_neg]

/-- The Bessel frame construction is continuous on the whole invertible locus, not just where
its self-Gram equals that of the standard frame. -/
theorem continuousOn_besselGramFrame (k : κ) :
    ContinuousOn (besselGramFrame (r := r) k) {Z | IsUnit Z} := by
  unfold besselGramFrame
  intro Z hZ
  have hinv :=
    continuous_id.continuousAt.matrix_inv ((Matrix.isUnit_iff_isUnit_det Z).mp hZ).ne_zero
  have hrow : ContinuousAt (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ ↦
      M⁻¹ (last r)) Z := (continuous_apply _).continuousAt.comp hinv
  have ha := (continuous_apply (last r)).continuousAt.comp hrow
  have ht : ContinuousAt (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ ↦
      (Real.sqrt (1 - ‖M⁻¹ (last r) (last r)‖ ^ 2) : ℂ)) Z := by
    exact Complex.continuous_ofReal.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (ha.norm.pow 2)))
  have hframe := (continuous_normalizedFrame k).continuousAt.comp (hrow.prodMk ht)
  exact ((continuous_fst.matrix_mul continuous_snd).continuousAt.comp
    (hframe.prodMk continuousAt_id)).continuousWithinAt

end TauCeti
