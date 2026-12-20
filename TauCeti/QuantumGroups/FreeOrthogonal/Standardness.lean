/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.FreeOrthogonal.Cup
public import TauCeti.CategoryTheory.Dagger.Standard

/-! # Standardness of the SUq(2) fundamental signed pairing

For q > 0, the SUq(2) fundamental matrix defines a signed coevaluation on ℂ²
with zigzag sign −1. For q ≤ 0, the matrix and its coevaluation vector are zero,
and no exact pairing has that coevaluation. The resulting finite-dimensional
Hilbert pairing is standard exactly at q = 1. Standardness here compares the two closures
for every Hilbert-space endomorphism of ℂ², including maps that are not SUq(2) intertwiners.
This criterion concerns the ambient Hilbert category; it does not assert that a standard
solution in the SUq(2) representation category exists only at q = 1.

## Main results

* `exists_exactPairing_suq2FundamentalMatrix_iff` — an exact pairing exists exactly when q > 0.
* `suq2FundamentalMatrix_conjTranspose_mul`, `suq2FundamentalMatrix_mul_conjTranspose` —
  the two characteristic Gram matrices.
* `suq2FundamentalMatrix_evaluation_eq` — the evaluation of every such exact pairing.
* `suq2FundamentalMatrix_isStandard_iff` — such a pairing is standard exactly when q = 1.

## References

* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  §2.2, Definitions 2.2.10 and 2.2.12, and §2.5.
* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct TauCeti

namespace TauCeti

/-- The SUq(2) fundamental F-matrix, intended as a signed cup on ℂ² for q > 0. It is zero for q ≤ 0;
see `suq2FundamentalMatrix_eq_zero_of_nonpos`. -/
noncomputable def suq2FundamentalMatrix (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]

/-- The entries of the SUq(2) fundamental matrix. -/
theorem suq2FundamentalMatrix_def (q : ℝ) :
    suq2FundamentalMatrix q = !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0] := (rfl)

/-- The SUq(2) fundamental matrix has conjugate square `-1` for positive parameters. -/
theorem suq2FundamentalMatrix_mul_map_star (q : ℝ) (hq : 0 < q) :
    suq2FundamentalMatrix q * (suq2FundamentalMatrix q).map star = -1 := by
  have hs : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [suq2FundamentalMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.map_apply, hs]

/-- The SUq(2) fundamental matrix vanishes at nonpositive real parameters. -/
theorem suq2FundamentalMatrix_eq_zero_of_nonpos (q : ℝ) (hq : q ≤ 0) :
    suq2FundamentalMatrix q = 0 := by
  have hs : Real.sqrt q = 0 := Real.sqrt_eq_zero_of_nonpos hq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suq2FundamentalMatrix_def, hs]


/-- For q > 0, the SUq(2) fundamental cup has zigzag sign −1 on its
finite-dimensional Hilbert object. -/
theorem isSignedCup_suq2FundamentalMatrix_cup (q : ℝ) (hq : 0 < q) :
    IsSignedCup (C := FDHilbertCat.{0, 0} ℂ)
      (X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) (-1 : ℤˣ)
      (suq2FundamentalMatrix q).cup := by
  let F := suq2FundamentalMatrix q
  let X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))
  have hF : F * F.map star = ((-1 : ℝ) : ℂ) • 1 :=
    by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
      suq2FundamentalMatrix_mul_map_star q hq
  have hSigned : IsSignedCup (C := FDHilbertCat.{0, 0} ℂ) (X := X) (-1 : ℤˣ)
      ((((Real.sqrt |(-1 : ℝ)|)⁻¹ : ℝ) : ℂ) •
        (F.cup : 𝟙_ (FDHilbertCat.{0, 0} ℂ) ⟶ X ⊗ X)) :=
    Matrix.isSignedCup_smul_cup (𝕜 := ℂ) (n := Fin 2) F (c := (-1 : ℝ)) hF
      (by norm_num) (s := (-1 : ℤˣ)) (by norm_num)
  simpa only [abs_neg, abs_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
    using hSigned

/-- The Gram matrix FᴴF of the SUq(2) fundamental matrix, for nonnegative q. -/
theorem suq2FundamentalMatrix_conjTranspose_mul (q : ℝ) (hq : 0 ≤ q) :
    (suq2FundamentalMatrix q).conjTranspose * suq2FundamentalMatrix q =
      !![(q : ℂ)⁻¹, 0; 0, (q : ℂ)] := by
  have hsq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq
  have hinv : (Real.sqrt q : ℂ)⁻¹ ^ 2 = (q : ℂ)⁻¹ := by rw [inv_pow, hsq]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [suq2FundamentalMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, ← sq, hsq, hinv]

/-- The Gram matrix FFᴴ of the SUq(2) fundamental matrix, for nonnegative q. -/
theorem suq2FundamentalMatrix_mul_conjTranspose (q : ℝ) (hq : 0 ≤ q) :
    suq2FundamentalMatrix q * (suq2FundamentalMatrix q).conjTranspose =
      !![(q : ℂ), 0; 0, (q : ℂ)⁻¹] := by
  have hsq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq
  have hinv : (Real.sqrt q : ℂ)⁻¹ ^ 2 = (q : ℂ)⁻¹ := by rw [inv_pow, hsq]
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [suq2FundamentalMatrix_def, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.conjTranspose_apply, ← sq, hsq, hinv]

/-- No exact pairing on the actual two-dimensional Hilbert object has this zero cup. -/
private theorem suq2FundamentalMatrix_no_exactPairing_of_nonpositive (q : ℝ) (hq : q ≤ 0) :
    let F := suq2FundamentalMatrix q
    let X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))
    ¬ ∃ P : ExactPairing X X,
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ X X P = F.cup := by
  dsimp only
  rintro ⟨P, hP⟩
  let : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) := P
  have hn := TauCeti.coevaluation_ne_zero
    (Y := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
    (FDHilbertCat.not_isZero_of_nontrivial (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))))
  apply hn
  exact hP.trans (by rw [suq2FundamentalMatrix_eq_zero_of_nonpos q hq, Matrix.cup_zero])


/-- The SUq(2) fundamental cup is a coevaluation on ℂ² exactly for positive real
parameters. The evaluation consequence is given by `IsSignedCup.iff_evaluation_eq`. -/
theorem exists_exactPairing_suq2FundamentalMatrix_iff (q : ℝ) :
    (∃ P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))),
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
        (suq2FundamentalMatrix q).cup) ↔ 0 < q := by
  constructor
  · rintro ⟨P, hη⟩
    by_contra hq
    exact suq2FundamentalMatrix_no_exactPairing_of_nonpositive q (le_of_not_gt hq) ⟨P, hη⟩
  · intro hq
    have hs := isSignedCup_suq2FundamentalMatrix_cup q hq
    exact ⟨hs.exactPairing, hs.exactPairing_coevaluation⟩

/-- The evaluation of any exact pairing with SUq(2) fundamental coevaluation is
its negative adjoint. -/
theorem suq2FundamentalMatrix_evaluation_eq (q : ℝ)
    (P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))))
    (hη : @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
      (suq2FundamentalMatrix q).cup) :
    @ExactPairing.evaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
      -dagger (suq2FundamentalMatrix q).cup := by
  have hq := (exists_exactPairing_suq2FundamentalMatrix_iff q).mp ⟨P, hη⟩
  let : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
    (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) := P
  exact ((IsSignedCup.iff_evaluation_eq (s := (-1 : ℤˣ)) hη).mp
    (isSignedCup_suq2FundamentalMatrix_cup q hq)).trans (neg_one_zsmul _)

/-- Any exact pairing on ℂ² whose coevaluation is the SUq(2) fundamental cup
is standard exactly when `q = 1`. -/
theorem suq2FundamentalMatrix_isStandard_iff (q : ℝ)
    (P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))))
    (hη : @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
      (suq2FundamentalMatrix q).cup) : P.IsStandard ↔ q = 1 := by
  have hq := (exists_exactPairing_suq2FundamentalMatrix_iff q).mp ⟨P, hη⟩
  rw [Matrix.isStandard_iff_of_isSignedCup _ (isSignedCup_suq2FundamentalMatrix_cup q hq) P hη,
    suq2FundamentalMatrix_conjTranspose_mul q hq.le,
    suq2FundamentalMatrix_mul_conjTranspose q hq.le]
  constructor
  · intro h
    have hv := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) h
    have he : q⁻¹ = q := Complex.ofReal_injective
      (by
          -- The (0,0) entry of the two displayed diagonal Gram matrices is q⁻¹ = q in ℂ.
          change (q : ℂ)⁻¹ = (q : ℂ) at hv
          simpa only [Complex.ofReal_inv] using hv)
    have hs : q * q = 1 := by
      calc
        q * q = q * q⁻¹ := by rw [he]
        _ = 1 := mul_inv_cancel₀ hq.ne'
    nlinarith [sq_nonneg (q - 1)]
  · intro h
    subst q
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num

end TauCeti
