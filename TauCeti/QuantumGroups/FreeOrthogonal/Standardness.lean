/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.FreeOrthogonal.Cup
public import TauCeti.CategoryTheory.Dagger.Standard

/-! # Standardness of the compact fundamental signed pairing

For q > 0, the compact fundamental matrix defines a signed coevaluation on ℂ²
with zigzag sign −1. For q ≤ 0, the matrix and its coevaluation vector are zero,
and no exact pairing has that coevaluation. The resulting finite-dimensional
Hilbert pairing is standard exactly at q = 1.

## Main results

* `compactFundamental_exactPairing_iff` — an exact pairing exists exactly when q > 0.
* `compactFundamental_evaluation_eq` — the evaluation of every such exact pairing.
* `compactFundamental_isStandard_iff` — such a pairing is standard exactly when q = 1.

## References

* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  §2.2, Definitions 2.2.10 and 2.2.12, and §2.5.
* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct TauCeti

namespace Matrix

/-- The matrix intended as a signed cup on ℂ² for q > 0. It is zero for q ≤ 0;
see `compactFundamental_eq_zero_of_nonpos`. -/
noncomputable def compactFundamental (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0]

/-- The entries of the compact fundamental matrix. -/
@[simp] theorem compactFundamental_def (q : ℝ) :
    compactFundamental q = !![0, -(Real.sqrt q : ℂ); (Real.sqrt q : ℂ)⁻¹, 0] := (rfl)

/-- The compact fundamental matrix has conjugate square `-1` for positive parameters. -/
theorem compactFundamental_mul_map_star (q : ℝ) (hq : 0 < q) :
    compactFundamental q * (compactFundamental q).map star = -1 := by
  have hs : (Real.sqrt q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, hs]

/-- The compact fundamental matrix vanishes at nonpositive real parameters. -/
theorem compactFundamental_eq_zero_of_nonpos (q : ℝ) (hq : q ≤ 0) :
    compactFundamental q = 0 := by
  have hs : Real.sqrt q = 0 := Real.sqrt_eq_zero_of_nonpos hq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hs]

end Matrix

namespace TauCeti

/-- For q > 0, the compact fundamental cup has zigzag sign −1 on its
finite-dimensional Hilbert object. -/
theorem isSignedCup_compactFundamental_cup (q : ℝ) (hq : 0 < q) :
    IsSignedCup (C := FDHilbertCat.{0, 0} ℂ)
      (X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) (-1 : ℤˣ)
      (Matrix.compactFundamental q).cup := by
  let F := Matrix.compactFundamental q
  let X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))
  have hF : F * F.map star = ((-1 : ℝ) : ℂ) • 1 :=
    by simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
      Matrix.compactFundamental_mul_map_star q hq
  have hSigned : IsSignedCup (C := FDHilbertCat.{0, 0} ℂ) (X := X) (-1 : ℤˣ)
      ((((Real.sqrt |(-1 : ℝ)|)⁻¹ : ℝ) : ℂ) •
        (F.cup : 𝟙_ (FDHilbertCat.{0, 0} ℂ) ⟶ X ⊗ X)) :=
    Matrix.isSignedCup_smul_cup (𝕜 := ℂ) (n := Fin 2) F (c := (-1 : ℝ)) hF
      (by norm_num) (s := (-1 : ℤˣ)) (by norm_num)
  simpa only [abs_neg, abs_one, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
    using hSigned

private theorem compactFundamental_gram (q : ℝ) (hq : 0 ≤ q) :
    (Matrix.compactFundamental q).conjTranspose * Matrix.compactFundamental q =
      !![(q : ℂ)⁻¹, 0; 0, (q : ℂ)] ∧
    Matrix.compactFundamental q * (Matrix.compactFundamental q).conjTranspose =
      !![(q : ℂ), 0; 0, (q : ℂ)⁻¹] := by
  have hsq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by
    exact_mod_cast Real.sq_sqrt hq
  have hinv : (Real.sqrt q : ℂ)⁻¹ ^ 2 = (q : ℂ)⁻¹ := by rw [inv_pow, hsq]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    ← sq, hsq, hinv]

private theorem compactFundamental_left_trace (q : ℝ) (hq : 0 ≤ q) :
    inner ℂ (Matrix.compactFundamental q).cupVector
        (TensorProduct.map (Matrix.toEuclideanLin !![1, 0; 0, 0]) LinearMap.id
          (Matrix.compactFundamental q).cupVector) = (q : ℂ)⁻¹ := by
  rw [Matrix.inner_cupVector_map_left, LinearEquiv.symm_apply_apply,
    (compactFundamental_gram q hq).1]
  have hπ : (!![(1 : ℂ), 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).transpose =
      !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hπ]
  norm_num [Matrix.trace, Fin.sum_univ_two]

private theorem compactFundamental_right_trace (q : ℝ) (hq : 0 ≤ q) :
    inner ℂ (Matrix.compactFundamental q).cupVector
        (TensorProduct.map LinearMap.id (Matrix.toEuclideanLin !![1, 0; 0, 0])
          (Matrix.compactFundamental q).cupVector) = (q : ℂ) := by
  rw [Matrix.inner_cupVector_map_right, LinearEquiv.symm_apply_apply,
    (compactFundamental_gram q hq).2]
  norm_num [Matrix.trace, Fin.sum_univ_two]

private theorem compactFundamental_closures_one
    (f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (Matrix.compactFundamental 1).cupVector
        (TensorProduct.map f.toLinearMap LinearMap.id (Matrix.compactFundamental 1).cupVector) =
      inner ℂ (Matrix.compactFundamental 1).cupVector
        (TensorProduct.map LinearMap.id f.toLinearMap (Matrix.compactFundamental 1).cupVector) := by
  rw [Matrix.inner_cupVector_map_left, Matrix.inner_cupVector_map_right,
    (compactFundamental_gram 1 (by norm_num)).1,
    (compactFundamental_gram 1 (by norm_num)).2]
  have h : (!![(1 : ℂ), 0; 0, (1 : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  simp only [Complex.ofReal_one, inv_one]
  rw [h, Matrix.one_mul, Matrix.one_mul, Matrix.trace_transpose]

/-- No exact pairing on the actual two-dimensional Hilbert object has this zero cup. -/
private theorem compactFundamental_no_exactPairing_of_nonpositive (q : ℝ) (hq : q ≤ 0) :
    let F := Matrix.compactFundamental q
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
  exact hP.trans (by rw [Matrix.compactFundamental_eq_zero_of_nonpos q hq, Matrix.cup_zero])


/-- The compact fundamental cup is a coevaluation on ℂ² exactly for positive real
parameters. The evaluation consequence is given by `IsSignedCup.iff_evaluation_eq`. -/
theorem compactFundamental_exactPairing_iff (q : ℝ) :
    (∃ P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))),
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
        (Matrix.compactFundamental q).cup) ↔ 0 < q := by
  constructor
  · rintro ⟨P, hη⟩
    by_contra hq
    exact compactFundamental_no_exactPairing_of_nonpositive q (le_of_not_gt hq) ⟨P, hη⟩
  · intro hq
    have hs := isSignedCup_compactFundamental_cup q hq
    exact ⟨hs.exactPairing, hs.exactPairing_coevaluation⟩

/-- The evaluation of any exact pairing with compact fundamental coevaluation is
its negative adjoint. -/
theorem compactFundamental_evaluation_eq (q : ℝ)
    (P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))))
    (hη : @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
      (Matrix.compactFundamental q).cup) :
    @ExactPairing.evaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
      -dagger (Matrix.compactFundamental q).cup := by
  have hq := (compactFundamental_exactPairing_iff q).mp ⟨P, hη⟩
  let : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
    (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) := P
  exact ((IsSignedCup.iff_evaluation_eq (s := (-1 : ℤˣ)) hη).mp
    (isSignedCup_compactFundamental_cup q hq)).trans (neg_one_zsmul _)

private theorem compactFundamental_standard_implies_one (q : ℝ) :
    let F := Matrix.compactFundamental q
    let X := FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))
    ∀ P : ExactPairing X X,
      @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ X X P = F.cup →
      P.IsStandard → q = 1 := by
  let E := EuclideanSpace ℂ (Fin 2)
  let π : E →L[ℂ] E :=
    (Matrix.toEuclideanLin !![(1 : ℂ), 0; 0, 0]).toContinuousLinearMap
  let F := Matrix.compactFundamental q
  let X := FDHilbertCat.of ℂ E
  dsimp only
  intro P hη h
  have hq : 0 < q := (compactFundamental_exactPairing_iff q).mp ⟨P, hη⟩
  let : ExactPairing X X := P
  have hε := compactFundamental_evaluation_eq q P hη
  let f : X ⟶ X := ObjectProperty.homMk π
  have hc := (ExactPairing.isStandard_iff P).mp h f
  rw [hη, hε] at hc
  simp only [dagger_neg, dagger_dagger, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg] at hc
  have hv := congrArg (fun g : 𝟙_ (FDHilbertCat.{0, 0} ℂ) ⟶ 𝟙_ (FDHilbertCat.{0, 0} ℂ) =>
    (InducedCategory.Hom.hom g : ℂ →L[ℂ] ℂ) (1 : ℂ)) hc
  have hl := Matrix.cup_whiskerRight_dagger_cup_apply F π
  have hr := Matrix.cup_whiskerLeft_dagger_cup_apply F π
  rw [hl, hr] at hv
  -- Completing a finite-dimensional linear map to a continuous map keeps its action.
  change inner ℂ (Matrix.compactFundamental q).cupVector
      (TensorProduct.map (Matrix.toEuclideanLin !![1, 0; 0, 0]) LinearMap.id
        (Matrix.compactFundamental q).cupVector) =
    inner ℂ (Matrix.compactFundamental q).cupVector
      (TensorProduct.map LinearMap.id (Matrix.toEuclideanLin !![1, 0; 0, 0])
        (Matrix.compactFundamental q).cupVector) at hv
  rw [compactFundamental_left_trace q hq.le, compactFundamental_right_trace q hq.le] at hv
  have he : q⁻¹ = q := Complex.ofReal_injective (by simpa only [Complex.ofReal_inv] using hv)
  have hs : q * q = 1 := by
    calc
      q * q = q * q⁻¹ := by rw [he]
      _ = 1 := mul_inv_cancel₀ hq.ne'
  nlinarith [sq_nonneg (q - 1)]

/-- Any exact pairing on ℂ² whose coevaluation is the compact fundamental cup
is standard exactly when `q = 1`. -/
theorem compactFundamental_isStandard_iff (q : ℝ)
    (P : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
      (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))))
    (hη : @ExactPairing.coevaluation (FDHilbertCat.{0, 0} ℂ) _ _ _ _ P =
      (Matrix.compactFundamental q).cup) : P.IsStandard ↔ q = 1 := by
  constructor
  · exact compactFundamental_standard_implies_one q P hη
  · intro h
    subst q
    let : ExactPairing (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)))
        (FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) := P
    have hε := compactFundamental_evaluation_eq 1 P hη
    apply (ExactPairing.isStandard_iff P).mpr
    intro f
    rw [hη, hε]
    simp only [dagger_neg, dagger_dagger, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    ext
    have hl := Matrix.cup_whiskerRight_dagger_cup_apply (Matrix.compactFundamental 1)
      (InducedCategory.Hom.hom f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    have hr := Matrix.cup_whiskerLeft_dagger_cup_apply (Matrix.compactFundamental 1)
      (InducedCategory.Hom.hom f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    have hf : (ObjectProperty.homMk (InducedCategory.Hom.hom f :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
        FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2)) ⟶
          FDHilbertCat.of ℂ (EuclideanSpace ℂ (Fin 2))) = f := by
      ext1
      rfl
    rw [hf] at hl hr
    rw [hl, hr]
    exact compactFundamental_closures_one
      (InducedCategory.Hom.hom f : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))

end TauCeti
