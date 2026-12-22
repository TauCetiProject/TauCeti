/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine
public import Mathlib.Algebra.MvPolynomial.Supported
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.RealMatrix
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.PolynomialVector

/-!
# The real terms along a line on positive polynomial vectors

Let `A` split `S′` over `S` along `p` and `X` split `T′` over `T` along `q`, both base-adapted, and
let `α` be a `q × p` matrix over the infinite adeles. The real terms along the line `λ^ℝ₊(α)`
(`TauCeti.IsotropicSplitting.realLineTerm`) and `λ^ℝ₋(α)`
(`TauCeti.IsotropicSplitting.realDualLineTerm`) go through different intermediate spaces. On the
Fock vector `v_P` of a polynomial `P` in the variables of positive sign they agree: the value of
either at `u` is the value of `v_P` at the point with the component
`ι_X u_w ιCoord_A - (k_X α_w kCoord_A + l_X α_w lCoord_A)` at the infinite place `w`.

## Main definitions

* `TauCeti.IsotropicSplitting.realLinePoint`: this point.

## Main results

* `TauCeti.IsotropicSplitting.realLineTerm_polyVector_apply`,
  `TauCeti.IsotropicSplitting.realDualLineTerm_polyVector_apply`: the values of `λ^ℝ₊(α) v_P` and
  `λ^ℝ₋(α) v_P`.

## References

Ported from `New.framePoint_lineTermSplitting_apply` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
The source treats one line in each space (`p = q = Unit`) and one slice of the composite splitting;
here the frames have any rank and the terms are composites of a slice and a zero term.
-/

public section
noncomputable section

open Matrix MvPolynomial NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p q : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram q)
  {Φ : CMType E} (W : WeilData Φ) {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

variable [DecidableEq (InfinitePlace E)]

/-- The point at which the real terms along the line read a positive polynomial vector: at the
infinite place `w` it is the `m' × n'` matrix `ι_X u_w ιCoord_A - (k_X α_w kCoord_A +
l_X α_w lCoord_A)`, with `α_w` the matrix `α` in the real coordinates at `w` and the frames of `X`
and coordinates of `A` read in `ℂ` through `Φ_w`. -/
def realLinePoint (α : Matrix q p (InfiniteAdeleRing E)) (u : InfinitePlace E × m × n → ℂ) :
    InfinitePlace E × m' × n' → ℂ := fun x ↦
  let φ := Φ.infiniteAdeleToComplex x.1
  (X.infiniteSplitting.ι.map φ * of (fun i j ↦ u (x.1, i, j)) * A.infiniteSplitting.ιCoord.map φ -
    (X.infiniteSplitting.k.map φ * ((W.realScale x.1 : ℂ)⁻¹ • α.map φ) *
        A.infiniteSplitting.kCoord.map φ +
      X.infiniteSplitting.l.map φ * ((W.realScale x.1 : ℂ)⁻¹ • α.map φ) *
        A.infiniteSplitting.lCoord.map φ)) x.2.1 x.2.2

omit [DecidableEq (InfinitePlace E)] in
theorem realLinePoint_apply (α : Matrix q p (InfiniteAdeleRing E))
    (u : InfinitePlace E × m × n → ℂ) (w : InfinitePlace E) (i : m') (j : n') :
    A.realLinePoint X W α u (w, i, j) =
      (X.infiniteSplitting.ι.map (Φ.infiniteAdeleToComplex w) * of (fun i j ↦ u (w, i, j)) *
          A.infiniteSplitting.ιCoord.map (Φ.infiniteAdeleToComplex w) -
        (X.infiniteSplitting.k.map (Φ.infiniteAdeleToComplex w) *
            ((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w)) *
            A.infiniteSplitting.kCoord.map (Φ.infiniteAdeleToComplex w) +
          X.infiniteSplitting.l.map (Φ.infiniteAdeleToComplex w) *
            ((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w)) *
            A.infiniteSplitting.lCoord.map (Φ.infiniteAdeleToComplex w))) i j := (rfl)

/-- The point at which a slice followed by a zero term reads a polynomial vector, for frames
`L ⊗ L'`, `K ⊗ K'`, `I ⊗ I'` of the slice and core frame `J ⊗ J'` of the zero term: at the infinite
place `w` it is the matrix `I_w (J_w u_w J'_wᵀ) I'_wᵀ - (L_w Z_w L'_wᵀ + K_w Z_w K'_wᵀ)`, with the
matrix `Z` in the real coordinates at `w`. -/
private theorem realMatrix_kronecker_mulVec_sub_add_apply {a a' b b' c c' d d' : Type*} [Fintype b]
    [Fintype b'] [Fintype c] [Fintype c'] [Fintype d] [Fintype d']
    (I : Matrix a b (InfiniteAdeleRing E)) (I' : Matrix a' b' (InfiniteAdeleRing E))
    (J : Matrix b c (InfiniteAdeleRing E)) (J' : Matrix b' c' (InfiniteAdeleRing E))
    (L K : Matrix a d (InfiniteAdeleRing E)) (L' K' : Matrix a' d' (InfiniteAdeleRing E))
    (Z : Matrix d d' (InfiniteAdeleRing E)) (u : InfinitePlace E × c × c' → ℂ)
    (w : InfinitePlace E) (i : a) (j : a') :
    (Φ.realMatrix (I ⊗ₖ I') *ᵥ (Φ.realMatrix (J ⊗ₖ J') *ᵥ u) -
        (Φ.realMatrix (L ⊗ₖ L') *ᵥ W.realCoord.symm (vec Zᵀ) +
          Φ.realMatrix (K ⊗ₖ K') *ᵥ W.realCoord.symm (vec Zᵀ))) (w, i, j) =
      (I.map (Φ.infiniteAdeleToComplex w) * (J.map (Φ.infiniteAdeleToComplex w) *
            of (fun i j ↦ u (w, i, j)) * J'ᵀ.map (Φ.infiniteAdeleToComplex w)) *
          I'ᵀ.map (Φ.infiniteAdeleToComplex w) -
        (L.map (Φ.infiniteAdeleToComplex w) *
            ((W.realScale w : ℂ)⁻¹ • Z.map (Φ.infiniteAdeleToComplex w)) *
            L'ᵀ.map (Φ.infiniteAdeleToComplex w) +
          K.map (Φ.infiniteAdeleToComplex w) *
            ((W.realScale w : ℂ)⁻¹ • Z.map (Φ.infiniteAdeleToComplex w)) *
            K'ᵀ.map (Φ.infiniteAdeleToComplex w))) i j := by
  rw [← transpose_transpose I', ← transpose_transpose J', ← transpose_transpose L',
    ← transpose_transpose K', Pi.sub_apply, Pi.add_apply,
    CMType.realMatrix_kronecker_transpose_mulVec_apply,
    CMType.realMatrix_kronecker_transpose_mulVec_apply,
    CMType.realMatrix_kronecker_transpose_mulVec_apply,
    CMType.of_realMatrix_kronecker_transpose_mulVec]
  simp only [of_realCoord_symm_vec_transpose, transpose_transpose, Matrix.sub_apply,
    Matrix.add_apply]

variable (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)

/-- **The real term along the line on positive polynomial vectors.** Let `P` be a polynomial in the
variables of positive sign. The value of `λ^ℝ₊(α) v_P` at `u` is the value of `v_P` at
`TauCeti.IsotropicSplitting.realLinePoint`. -/
theorem realLineTerm_polyVector_apply
    {T₁ : ((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    {T₂ : ((q × n → InfiniteAdeleRing E) × (q × n → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)
    (α : Matrix q p (InfiniteAdeleRing E)) {P : MvPolynomial (InfinitePlace E × m' × n') ℂ}
    (hP : P ∈ supported ℂ {i | Fock.blockSign (InfinitePlace E) (pairSigns t' s') i = 1})
    (u : InfinitePlace E × m × n → ℂ) :
    A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 α (Fock.polyVector _ P) u =
      Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns t' s')) P
        (A.realLinePoint X W α u) := by
  rw [realLineTerm_def, IsAdapted.realSliceZeroTerm_polyVector_apply W h₄ h₇ _ _ _ _ _ _ _ hP]
  congr 1
  ext ⟨w, i, j⟩
  have hl := congrArg (·.map (Φ.infiniteAdeleToComplex w)) hX.diagonal_mul_infiniteSplitting_k
  simp only [Matrix.map_mul] at hl
  rw [realLinePoint_apply, CMType.realMatrixL, CMType.realMatrixK, CMType.realMatrixI,
    CMType.realMatrixI, adelicFramesAt_homSource_one_homScaling_fst_submatrix_inl_inl,
    adelicFramesAt_homSource_one_homScaling_fst_submatrix_inl_inr,
    adelicFramesAt_homSource_one_homScaling_fst_submatrix_inr,
    adelicFramesAt_homTarget_one_homTargetScaling_fst_submatrix_inr,
    realMatrix_kronecker_mulVec_sub_add_apply]
  simp only [transpose_transpose, transpose_one, Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one, ← hl,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

/-- **The real dual term along the line on positive polynomial vectors.** Let `P` be a polynomial
in the variables of positive sign. The value of `λ^ℝ₋(α) v_P` at `u` is the value of `v_P` at
`TauCeti.IsotropicSplitting.realLinePoint`, the same point as for `λ^ℝ₊(α)`. -/
theorem realDualLineTerm_polyVector_apply
    {T₃ : ((q × n' → InfiniteAdeleRing E) × (q × n' → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
    {T₄ : ((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)
    (α : Matrix q p (InfiniteAdeleRing E)) {P : MvPolynomial (InfinitePlace E × m' × n') ℂ}
    (hP : P ∈ supported ℂ {i | Fock.blockSign (InfinitePlace E) (pairSigns t' s') i = 1})
    (u : InfinitePlace E × m × n → ℂ) :
    A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 α (Fock.polyVector _ P) u =
      Fock.polyVector (Fock.blockSign (InfinitePlace E) (pairSigns t' s')) P
        (A.realLinePoint X W α u) := by
  rw [realDualLineTerm_def, IsAdapted.realSliceZeroTerm_polyVector_apply W h₄ h₇ _ _ _ _ _ _ _ hP]
  congr 1
  ext ⟨w, i, j⟩
  have hk := congrArg (·.map (Φ.infiniteAdeleToComplex w)) hA.infiniteSplitting_lCoord_mul_diagonal
  simp only [Matrix.map_mul] at hk
  rw [realLinePoint_apply, CMType.realMatrixL, CMType.realMatrixK, CMType.realMatrixI,
    CMType.realMatrixI, adelicFramesAt_homTarget_one_homTargetScaling_fst_submatrix_inl_inl,
    adelicFramesAt_homTarget_one_homTargetScaling_fst_submatrix_inl_inr,
    adelicFramesAt_homTarget_one_homTargetScaling_fst_submatrix_inr,
    adelicFramesAt_homSource_one_homScaling_fst_submatrix_inr,
    realMatrix_kronecker_mulVec_sub_add_apply]
  simp only [transpose_transpose, transpose_one, diagonal_transpose, Matrix.map_mul,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul, Matrix.mul_one, ← hk,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [add_comm]

end IsotropicSplitting

end TauCeti
