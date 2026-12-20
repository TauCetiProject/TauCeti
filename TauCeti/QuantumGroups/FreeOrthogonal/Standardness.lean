/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.FreeOrthogonal.Cup
public import TauCeti.CategoryTheory.Dagger.Standard

public import Mathlib.Basic.Real.Sign

/-! # Standardness of the signed SUq(2) fundamental pairing

For every real q ≠ 0, the actual SUq(2) fundamental matrix defines a signed
coevaluation on ℂ², with zigzag sign −sign(q). At q = 0 the matrix is zero and
cannot be an exact coevaluation. The pairing is standard exactly when |q| = 1.
This compares both closures for every Hilbert-space endomorphism of ℂ²,
including maps that are not SUq(2) intertwiners. It concerns the ambient Hilbert
category, not intrinsic standardness in the SUq(2) representation category.

## Main results

* `exists_exactPairing_suq2FundamentalMatrix_iff` — existence exactly for q ≠ 0.
* `suq2FundamentalMatrix_conjTranspose_mul`, `suq2FundamentalMatrix_mul_conjTranspose` —
  the two characteristic Gram matrices, including both signed endpoints.
* `suq2FundamentalMatrix_evaluation_eq` — evaluation of every such exact pairing.
* `suq2FundamentalMatrix_isStandard_iff` — ambient standardness exactly for |q| = 1.

## References

* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  §2.2, Definitions 2.2.10 and 2.2.12, and §2.5, Example 2.5.2.
* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct TauCeti

namespace TauCeti

/-- The signed SUq(2) fundamental F-matrix. Its cup is proportional to
`e₀ ⊗ e₁ − q e₁ ⊗ e₀`; the matrix is zero only at q = 0. -/
noncomputable def suq2FundamentalMatrix (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -((q / Real.sqrt |q| : ℝ) : ℂ); (Real.sqrt |q| : ℂ)⁻¹, 0]

/-- The entries of the signed SUq(2) fundamental matrix. -/
theorem suq2FundamentalMatrix_def (q : ℝ) :
    suq2FundamentalMatrix q =
      !![0, -((q / Real.sqrt |q| : ℝ) : ℂ); (Real.sqrt |q| : ℂ)⁻¹, 0] := (rfl)

private theorem suq2_ratio_sq (q : ℝ) : (q / Real.sqrt |q|) ^ 2 = |q| := by
  by_cases hq : q = 0
  · subst q; simp
  rw [div_pow, Real.sq_sqrt (abs_nonneg q)]
  apply (div_eq_iff (abs_ne_zero.2 hq)).2
  nlinarith [sq_abs q]

private theorem suq2_ratio_mul_inv (q : ℝ) :
    q / Real.sqrt |q| * (Real.sqrt |q|)⁻¹ = Real.sign q := by
  by_cases hq : q = 0
  · subst q; simp
  have hs : Real.sqrt |q| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hq)).ne'
  have he : q / Real.sqrt |q| = Real.sign q * Real.sqrt |q| := by
    apply (div_eq_iff hs).2
    rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg q)]
    rcases lt_or_gt_of_ne hq with hn | hp
    · simp [Real.sign_of_neg hn, abs_of_neg hn]
    · simp [Real.sign_of_pos hp, abs_of_pos hp]
  rw [he, mul_assoc, mul_inv_cancel₀ hs, mul_one]

/-- The conjugate square of the actual signed fundamental matrix. -/
theorem suq2FundamentalMatrix_mul_map_star (q : ℝ) :
    suq2FundamentalMatrix q * (suq2FundamentalMatrix q).map star =
      ((-Real.sign q : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have he : (q : ℂ) / (Real.sqrt |q| : ℂ) * (Real.sqrt |q| : ℂ)⁻¹ =
      (Real.sign q : ℂ) := by exact_mod_cast suq2_ratio_mul_inv q
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [suq2FundamentalMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.map_apply, Matrix.smul_apply, he, mul_comm]

/-- At the excluded parameter q = 0 the matrix vanishes. -/
theorem suq2FundamentalMatrix_zero : suq2FundamentalMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suq2FundamentalMatrix_def]

/-- For nonzero real q the fundamental cup has zigzag sign −sign(q), expressed
as an integer unit so the native signed-cup API applies. -/
theorem isSignedCup_suq2FundamentalMatrix_cup (q : ℝ) (hq : q ≠ 0) :
    IsSignedCup (C := FDHilbertCat.{0, 0} ℂ)
      (X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (if q < 0 then (1 : ℤˣ) else -1) (suq2FundamentalMatrix q).cup := by
  have hc : -Real.sign q ≠ 0 := neg_ne_zero.mpr (mt Real.sign_eq_zero_iff.mp hq)
  have ha : |-Real.sign q| = 1 := by
    rcases lt_or_gt_of_ne hq with hn | hp
    · simp [Real.sign_of_neg hn]
    · simp [Real.sign_of_pos hp]
  have hs : ((((if q < 0 then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) : ℝ) * |-Real.sign q| =
      -Real.sign q := by
    rcases lt_or_gt_of_ne hq with hn | hp
    · simp [hn, Real.sign_of_neg hn]
    · simp [not_lt_of_gt hp, Real.sign_of_pos hp]
  have hF : suq2FundamentalMatrix q * (suq2FundamentalMatrix q).map star =
      ((-Real.sign q : ℝ) : ℂ) • 1 := by
    exact suq2FundamentalMatrix_mul_map_star q
  have h := Matrix.isSignedCup_smul_cup (𝕜 := ℂ) (n := Fin 2)
    (suq2FundamentalMatrix q) (c := -Real.sign q) hF hc hs
  rw [ha] at h
  simpa using h

/-- The Gram matrix FᴴF is diagonal with entries |q|⁻¹ and |q|. -/
theorem suq2FundamentalMatrix_conjTranspose_mul (q : ℝ) :
    (suq2FundamentalMatrix q).conjTranspose * suq2FundamentalMatrix q =
      !![((|q| : ℝ) : ℂ)⁻¹, 0; 0, ((|q| : ℝ) : ℂ)] := by
  have hsq : (Real.sqrt |q| : ℂ) ^ 2 = ((|q| : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (abs_nonneg q)
  have hr : ((q : ℂ) / (Real.sqrt |q| : ℂ)) ^ 2 = ((|q| : ℝ) : ℂ) := by
    exact_mod_cast suq2_ratio_sq q
  have hinv : (Real.sqrt |q| : ℂ)⁻¹ ^ 2 = ((|q| : ℝ) : ℂ)⁻¹ := by rw [inv_pow, hsq]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [suq2FundamentalMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, ← sq, hr, hinv]

/-- The Gram matrix FFᴴ is diagonal with entries |q| and |q|⁻¹. -/
theorem suq2FundamentalMatrix_mul_conjTranspose (q : ℝ) :
    suq2FundamentalMatrix q * (suq2FundamentalMatrix q).conjTranspose =
      !![((|q| : ℝ) : ℂ), 0; 0, ((|q| : ℝ) : ℂ)⁻¹] := by
  have hsq : (Real.sqrt |q| : ℂ) ^ 2 = ((|q| : ℝ) : ℂ) := by
    exact_mod_cast Real.sq_sqrt (abs_nonneg q)
  have hr : ((q : ℂ) / (Real.sqrt |q| : ℂ)) ^ 2 = ((|q| : ℝ) : ℂ) := by
    exact_mod_cast suq2_ratio_sq q
  have hinv : (Real.sqrt |q| : ℂ)⁻¹ ^ 2 = ((|q| : ℝ) : ℂ)⁻¹ := by rw [inv_pow, hsq]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [suq2FundamentalMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, ← sq, hr, hinv]

private theorem suq2FundamentalMatrix_no_exactPairing_zero :
    ¬ ∃ P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))),
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
        (suq2FundamentalMatrix 0).cup := by
  rintro ⟨P, hP⟩
  let : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) := P
  have hn := TauCeti.coevaluation_ne_zero
    (Y := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
    (FDHilbertCat.not_isZero_of_nontrivial (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))))
  apply hn
  exact hP.trans (by rw [suq2FundamentalMatrix_zero, Matrix.cup_zero])

/-- The signed SUq(2) fundamental cup is an exact coevaluation precisely for q ≠ 0. -/
theorem exists_exactPairing_suq2FundamentalMatrix_iff (q : ℝ) :
    (∃ P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))),
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
        (suq2FundamentalMatrix q).cup) ↔ q ≠ 0 := by
  constructor
  · rintro ⟨P, hη⟩ rfl
    exact suq2FundamentalMatrix_no_exactPairing_zero ⟨P, hη⟩
  · intro hq
    have hs := isSignedCup_suq2FundamentalMatrix_cup q hq
    exact ⟨hs.exactPairing, hs.exactPairing_coevaluation⟩

/-- Evaluation of any exact pairing with the signed fundamental coevaluation. -/
theorem suq2FundamentalMatrix_evaluation_eq (q : ℝ)
    (P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))))
    (hη : @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
      (suq2FundamentalMatrix q).cup) :
    @ExactPairing.evaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
      (((if q < 0 then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) •
        dagger (suq2FundamentalMatrix q).cup := by
  have hq := (exists_exactPairing_suq2FundamentalMatrix_iff q).mp ⟨P, hη⟩
  let : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
    (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) := P
  exact (IsSignedCup.iff_evaluation_eq hη).mp (isSignedCup_suq2FundamentalMatrix_cup q hq)

/-- An exact pairing with fundamental coevaluation is ambient Hilbert-standard
precisely at both signed endpoints |q| = 1. -/
theorem suq2FundamentalMatrix_isStandard_iff (q : ℝ)
    (P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))))
    (hη : @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
      (suq2FundamentalMatrix q).cup) : P.IsStandard ↔ |q| = 1 := by
  have hq := (exists_exactPairing_suq2FundamentalMatrix_iff q).mp ⟨P, hη⟩
  rw [Matrix.isStandard_iff_of_isSignedCup _ (isSignedCup_suq2FundamentalMatrix_cup q hq) P hη,
    suq2FundamentalMatrix_conjTranspose_mul q, suq2FundamentalMatrix_mul_conjTranspose q]
  constructor
  · intro h
    have hv := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
    have he : |q|⁻¹ = |q| := Complex.ofReal_injective (by
      -- Select the (0,0) diagonal entries of the characteristic Gram matrices.
      change ((|q| : ℝ) : ℂ)⁻¹ = ((|q| : ℝ) : ℂ) at hv
      simpa only [Complex.ofReal_inv] using hv)
    have hs : |q| * |q| = 1 := by
      calc
        |q| * |q| = |q| * |q|⁻¹ := by rw [he]
        _ = 1 := mul_inv_cancel₀ (abs_ne_zero.2 hq)
    nlinarith [abs_nonneg q, sq_nonneg (|q| - 1)]
  · intro h
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

end TauCeti
