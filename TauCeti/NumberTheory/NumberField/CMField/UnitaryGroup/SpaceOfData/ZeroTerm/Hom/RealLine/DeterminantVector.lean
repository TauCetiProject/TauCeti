/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.DeterminantVector
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Hom.RealLine.PolynomialVector
import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.DeterminantVector.Frames

/-!
# The real terms along a line on determinant vectors

Let `A` split `S′` over `S` and `X` split `T′` over `T`, both base-adapted and along the same type
`p`. A family `F` of `n × m` matrices over the infinite places has a lift `G`, with
`G_w = ι_A F_w ι_Xᴴ - (l_A l_Xᴴ + k_A k_Xᴴ)` in the frames read at `w`. Both real terms along the
line at `α` send the determinant vector of `G` to a multiple of that of `F`, with the same
exponents. With `α_w` the matrix `α` in the real coordinates at `w`, the scalar is
`exp (-∑_w tr (α_wᴴ α_w))` times the conjugate of `∏_{w,σ} det (α_w) ^ e w σ`.

## Main definitions

* `TauCeti.IsotropicSplitting.liftFrame`: the lift `G` of `F`.

## Main results

* `TauCeti.IsotropicSplitting.realLineTerm_detVector`,
  `TauCeti.IsotropicSplitting.realDualLineTerm_detVector`: the real terms along the line on the
  determinant vector of the lift.

## References

Ported from `New.liftFrame`, `New.posCoordMatrix_liftFrame` and `New.lineTermReal_detVector` in
`src/Lib/SiegelWeil/Tower/TestVector.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
The source treats one line in each space (`p = Unit`), where `α_w` is a complex number.
-/

public section
noncomputable section

open Matrix MvPolynomial NumberField
open scoped ComplexConjugate NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

open WeilData FramedHermitianSpace

section Frames

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  {D : IsotropicSplitting V.gram V₀.gram p} (Φ : CMType E) (w : InfinitePlace E)

/-- The frames `(l, k, ι)` of a splitting at the infinite place `w`, read in `ℂ` through `Φ_w`. -/
private abbrev complexFrame (D : IsotropicSplitting V.gram V₀.gram p) :
    Matrix n ((p ⊕ p) ⊕ n₀) ℂ :=
  (fromCols (fromCols D.infiniteSplitting.l D.infiniteSplitting.k) D.infiniteSplitting.ι).map
    (Φ.infiniteAdeleToComplex w)

private theorem complexFrame_eq : complexFrame Φ w D =
    (D.adelicFramesAt 1 1).1.map (Φ.infiniteAdeleToComplex w) := by
  rw [adelicFramesAt_one_one, adelicFrames_fst_eq_fromCols_infiniteSplitting]

private theorem conjTranspose_complexFrame : (complexFrame Φ w D)ᴴ =
    (D.adelicFramesAt 1 1).1ᴴ.map (Φ.infiniteAdeleToComplex w) := by
  rw [complexFrame_eq]
  exact (conjTranspose_map _ (Φ.infiniteAdeleToComplex_star w)).symm

variable (hD : IsBaseAdapted V V₀ D)
include hD

private theorem conjTranspose_complexFrame_mul_self :
    (complexFrame Φ w D)ᴴ * complexFrame Φ w D = 1 := by
  rw [conjTranspose_complexFrame, complexFrame_eq, ← Matrix.map_mul,
    (isAdapted_iff.1 (D.isAdapted_one_one_iff.2 hD)).conjTranspose_mul_self,
    Matrix.map_one _ (map_zero _) (map_one _)]

private theorem complexFrame_mul_conjTranspose_self :
    complexFrame Φ w D * (complexFrame Φ w D)ᴴ = 1 := by
  rw [conjTranspose_complexFrame, complexFrame_eq, ← Matrix.map_mul,
    (D.isAdapted_one_one_iff.2 hD).adelicFramesAt_fst_mul_conjTranspose_self,
    Matrix.map_one _ (map_zero _) (map_one _)]

private theorem signMatrix_mul_complexFrame :
    Fock.signMatrix s * complexFrame Φ w D = complexFrame Φ w D *
      fromBlocks (LieAlgebra.Orthogonal.JD p ℂ) 0 0 (Fock.signMatrix s₀) := by
  have h := congrArg (·.map (Φ.infiniteAdeleToComplex w))
    (D.isAdapted_one_one_iff.2 hD).diagonal_mul_adelicFramesAt_fst
  simp only [Matrix.map_mul, ← complexFrame_eq] at h
  simpa [Fock.signMatrix_eq_diagonal, LieAlgebra.Orthogonal.JD, fromBlocks_map, diagonal_map,
    Matrix.map_one _ (map_zero (Φ.infiniteAdeleToComplex w)) (map_one _), Matrix.map_zero] using h

/-- For a base-adapted splitting the coordinates are the conjugate transposes of the frames. -/
private theorem fromRows_coord_eq_conjTranspose_complexFrame :
    (fromRows (fromRows D.infiniteSplitting.lCoord D.infiniteSplitting.kCoord)
      D.infiniteSplitting.ιCoord).map (Φ.infiniteAdeleToComplex w) = (complexFrame Φ w D)ᴴ := by
  have h_dual : (fromRows (fromRows D.infiniteSplitting.lCoord D.infiniteSplitting.kCoord)
      D.infiniteSplitting.ιCoord).map (Φ.infiniteAdeleToComplex w) * complexFrame Φ w D = 1 := by
    rw [complexFrame, ← Matrix.map_mul, fromRows_mul_fromCols, fromRows_mul_fromCols,
      fromRows_mul, Matrix.mul_fromCols, lCoord_mul_l, lCoord_mul_k, kCoord_mul_l, kCoord_mul_k,
      lCoord_mul_ι, kCoord_mul_ι, ιCoord_mul_l, ιCoord_mul_k, ιCoord_mul_ι, fromBlocks_one,
      fromRows_zero, fromCols_zero, fromBlocks_one, Matrix.map_one _ (map_zero _) (map_one _)]
  generalize (fromRows (fromRows D.infiniteSplitting.lCoord D.infiniteSplitting.kCoord)
    D.infiniteSplitting.ιCoord).map (Φ.infiniteAdeleToComplex w) = K at h_dual ⊢
  calc K = K * (complexFrame Φ w D * (complexFrame Φ w D)ᴴ) := by
        rw [complexFrame_mul_conjTranspose_self Φ w hD, Matrix.mul_one]
    _ = (complexFrame Φ w D)ᴴ := by rw [← Matrix.mul_assoc, h_dual, Matrix.one_mul]

end Frames

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' m m' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype m] [DecidableEq m] [Fintype m']
  [DecidableEq m'] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s' : n' → ℤˣ} {t : m → ℤˣ} {t' : m' → ℤˣ} {S : FramedHermitianSpace E s}
  {S' : FramedHermitianSpace E s'} {T : FramedHermitianSpace E t}
  {T' : FramedHermitianSpace E t'} (A : IsotropicSplitting S'.gram S.gram p)
  (X : IsotropicSplitting T'.gram T.gram p)

/-- The **lift** of a family `F` of `n × m` matrices along `A` and `X`: at the infinite place `w`
the `n' × m'` matrix `ι_A F_w ι_Xᴴ - (l_A l_Xᴴ + k_A k_Xᴴ)`, the frames being read in `ℂ` through
`Φ_w`. -/
def liftFrame (Φ : CMType E) (F : InfinitePlace E → Matrix n m ℂ) (w : InfinitePlace E) :
    Matrix n' m' ℂ :=
  A.infiniteSplitting.ι.map (Φ.infiniteAdeleToComplex w) * F w *
      (X.infiniteSplitting.ι.map (Φ.infiniteAdeleToComplex w))ᴴ -
    (A.infiniteSplitting.l.map (Φ.infiniteAdeleToComplex w) *
        (X.infiniteSplitting.l.map (Φ.infiniteAdeleToComplex w))ᴴ +
      A.infiniteSplitting.k.map (Φ.infiniteAdeleToComplex w) *
        (X.infiniteSplitting.k.map (Φ.infiniteAdeleToComplex w))ᴴ)

theorem liftFrame_def (Φ : CMType E) (F : InfinitePlace E → Matrix n m ℂ) (w : InfinitePlace E) :
    A.liftFrame X Φ F w =
      A.infiniteSplitting.ι.map (Φ.infiniteAdeleToComplex w) * F w *
          (X.infiniteSplitting.ι.map (Φ.infiniteAdeleToComplex w))ᴴ -
        (A.infiniteSplitting.l.map (Φ.infiniteAdeleToComplex w) *
            (X.infiniteSplitting.l.map (Φ.infiniteAdeleToComplex w))ᴴ +
          A.infiniteSplitting.k.map (Φ.infiniteAdeleToComplex w) *
            (X.infiniteSplitting.k.map (Φ.infiniteAdeleToComplex w))ᴴ) := (rfl)

private theorem liftFrame_eq_mul (Φ : CMType E) (F : InfinitePlace E → Matrix n m ℂ)
    (w : InfinitePlace E) : A.liftFrame X Φ F w =
      complexFrame Φ w A * fromBlocks (-1) 0 0 (F w) * (complexFrame Φ w X)ᴴ := by
  rw [liftFrame_def, complexFrame, complexFrame, fromCols_map, fromCols_map, fromCols_map,
    fromCols_map, conjTranspose_fromCols_eq_fromRows_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [Matrix.mul_neg, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
    fromCols_mul_fromRows]
  abel

variable {A X} {Φ : CMType E} (W : WeilData Φ)

private theorem of_realLinePoint (hA : IsBaseAdapted S' S A) (α : Matrix p p (InfiniteAdeleRing E))
    (u : InfinitePlace E × m × n → ℂ) (w : InfinitePlace E) :
    of (fun i j ↦ A.realLinePoint X W α u (w, i, j)) = complexFrame Φ w X *
      fromBlocks (-(fromBlocks ((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w)) 0 0
        ((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w)))) 0 0
        (of fun i j ↦ u (w, i, j)) * (complexFrame Φ w A)ᴴ := by
  rw [← fromRows_coord_eq_conjTranspose_complexFrame Φ w hA, complexFrame, fromCols_map,
    fromCols_map, fromRows_map, fromRows_map, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext i j
  rw [of_apply, realLinePoint_apply]
  simp only [Matrix.mul_neg, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.sub_apply, Matrix.add_apply,
    Matrix.neg_apply]
  ring

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq m] in
/-- The square norm of a family of matrices is the sum of the traces of `x_wᴴ x_w`. -/
private theorem star_dotProduct_self_eq_sum_trace [Fintype (InfinitePlace E)]
    (x : InfinitePlace E × m × n → ℂ) :
    star x ⬝ᵥ x = ∑ w, ((of fun i j ↦ x (w, i, j))ᴴ * of fun i j ↦ x (w, i, j)).trace := by
  simp only [dotProduct, Fintype.sum_prod_type, trace, diag_apply, Matrix.mul_apply,
    conjTranspose_apply, of_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private theorem gaussian_realLinePoint (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)
    (α : Matrix p p (InfiniteAdeleRing E)) (u : InfinitePlace E × m × n → ℂ) :
    Fock.gaussian _ (A.realLinePoint X W α u) =
      Complex.exp (-∑ w, (((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w))ᴴ *
        ((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w))).trace) *
        Fock.gaussian _ u := by
  -- The trace of `(P D Qᴴ)ᴴ (P D Qᴴ)` is that of `Dᴴ D`, as `P` and `Q` are unitary.
  have h_tr (w : InfinitePlace E) (M : Matrix ((p ⊕ p) ⊕ m) ((p ⊕ p) ⊕ n) ℂ) :
      ((complexFrame Φ w X * M * (complexFrame Φ w A)ᴴ)ᴴ *
        (complexFrame Φ w X * M * (complexFrame Φ w A)ᴴ)).trace = (Mᴴ * M).trace := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [conjTranspose_complexFrame_mul_self Φ w hA, Matrix.mul_one,
      ← Matrix.mul_assoc _ᴴ (complexFrame Φ w X), conjTranspose_complexFrame_mul_self Φ w hX,
      Matrix.one_mul]
  rw [Fock.gaussian_eq_exp_star_dotProduct, Fock.gaussian_eq_exp_star_dotProduct,
    ← Complex.exp_add, star_dotProduct_self_eq_sum_trace, star_dotProduct_self_eq_sum_trace]
  simp only [of_realLinePoint W hA, h_tr, fromBlocks_conjTranspose, fromBlocks_multiply,
    conjTranspose_neg, conjTranspose_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_fromBlocks,
    Finset.sum_add_distrib]
  congr 1
  ring

/-- The value at the point of the real terms along the line of the determinant vector of a lift. -/
private theorem detVector_liftFrame_realLinePoint [DecidableEq (InfinitePlace E)]
    (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X) (α : Matrix p p (InfiniteAdeleRing E))
    (e : InfinitePlace E → ℤˣ → ℕ) (F : InfinitePlace E → Matrix n m ℂ)
    (u : InfinitePlace E × m × n → ℂ) :
    Fock.detVector t' s' e (A.liftFrame X Φ F) (A.realLinePoint X W α u) =
      (Complex.exp (-∑ w, (((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w))ᴴ *
          ((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w))).trace) *
        conj (∏ w, ∏ σ, ((W.realScale w : ℂ)⁻¹ •
          α.map (Φ.infiniteAdeleToComplex w)).det ^ e w σ)) * Fock.detVector t s e F u := by
  have h_det (w : InfinitePlace E) (σ : ℤˣ) := Fock.det_toBlock_mul_toBlock_of_frames
    (complexFrame_mul_conjTranspose_self Φ w hX) (conjTranspose_complexFrame_mul_self Φ w hX)
    (signMatrix_mul_complexFrame Φ w hX) (K := (complexFrame Φ w A)ᴴ) (s := s) (s' := s')
    (by simpa [conjTranspose_mul, fromBlocks_conjTranspose, LieAlgebra.Orthogonal.JD] using
      congrArg conjTranspose (signMatrix_mul_complexFrame Φ w hA))
    (conjTranspose_complexFrame_mul_self Φ w hA)
    ((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w)) (of fun i j ↦ u (w, i, j))
    (F w) σ
  simp only [Fock.detVector_apply, of_realLinePoint W hA, liftFrame_eq_mul, h_det, mul_pow,
    Finset.prod_mul_distrib, map_mul, gaussian_realLinePoint W hA hX]
  ring

variable {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] (hA : IsBaseAdapted S' S A) (hX : IsBaseAdapted T' T X)

/-- **The real term along the line on the determinant vector of a lift.** With `α_w` the matrix `α`
in the real coordinates at `w`, `λ^ℝ₊(α)` sends the determinant vector of the lift of `F` to
`exp (-∑_w tr (α_wᴴ α_w)) conj (∏_{w,σ} det (α_w) ^ e w σ)` times that of `F`. -/
theorem realLineTerm_detVector
    {T₁ : ((m' × p → InfiniteAdeleRing E) × (m' × p → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t' s)}
    {T₂ : ((p × n → InfiniteAdeleRing E) × (p × n → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s) →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₁ : (A.homSource T').IsMixedLaw W T₁) (hT₁0 : T₁ 0 ≠ 0)
    (hT₂ : (X.homTarget S).IsMixedLaw W T₂) (hT₂0 : T₂ 0 ≠ 0)
    (α : Matrix p p (InfiniteAdeleRing E)) (e : InfinitePlace E → ℤˣ → ℕ)
    (F : InfinitePlace E → Matrix n m ℂ) :
    A.realLineTerm X W h₄ h₇ hA hX hT₁ hT₁0 hT₂ hT₂0 α
        (Fock.detVector t' s' e (A.liftFrame X Φ F)) =
      (Complex.exp (-∑ w, (((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w))ᴴ *
          ((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w))).trace) *
        conj (∏ w, ∏ σ, ((W.realScale w : ℂ)⁻¹ •
          α.map (Φ.infiniteAdeleToComplex w)).det ^ e w σ)) • Fock.detVector t s e F := by
  ext u
  rw [ReproducingModel.smul_apply, ← detVector_liftFrame_realLinePoint W hA hX, Fock.detVector_def,
    realLineTerm_polyVector_apply _ _ _ _ _ _ _ _ _ _ _ _ (Fock.detPoly_mem_supported _ _ _ _)]

/-- **The real dual term along the line on the determinant vector of a lift.** `λ^ℝ₋(α)` sends the
determinant vector of the lift of `F` to the same multiple of that of `F` as `λ^ℝ₊(α)`. -/
theorem realDualLineTerm_detVector
    {T₃ : ((p × n' → InfiniteAdeleRing E) × (p × n' → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t' s') →L[ℂ] W.spaceOfData (pairSigns t s')}
    {T₄ : ((m × p → InfiniteAdeleRing E) × (m × p → 𝔸ᶠ[E])) →
      W.spaceOfData (pairSigns t s') →L[ℂ] W.spaceOfData (pairSigns t s)}
    (hT₃ : (X.homTarget S').IsMixedLaw W T₃) (hT₃0 : T₃ 0 ≠ 0)
    (hT₄ : (A.homSource T).IsMixedLaw W T₄) (hT₄0 : T₄ 0 ≠ 0)
    (α : Matrix p p (InfiniteAdeleRing E)) (e : InfinitePlace E → ℤˣ → ℕ)
    (F : InfinitePlace E → Matrix n m ℂ) :
    A.realDualLineTerm X W h₄ h₇ hA hX hT₃ hT₃0 hT₄ hT₄0 α
        (Fock.detVector t' s' e (A.liftFrame X Φ F)) =
      (Complex.exp (-∑ w, (((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w))ᴴ *
          ((W.realScale w : ℂ)⁻¹ • α.map (Φ.infiniteAdeleToComplex w))).trace) *
        conj (∏ w, ∏ σ, ((W.realScale w : ℂ)⁻¹ •
          α.map (Φ.infiniteAdeleToComplex w)).det ^ e w σ)) • Fock.detVector t s e F := by
  ext u
  rw [ReproducingModel.smul_apply, ← detVector_liftFrame_realLinePoint W hA hX, Fock.detVector_def,
    realDualLineTerm_polyVector_apply _ _ _ _ _ _ _ _ _ _ _ _
      (Fock.detPoly_mem_supported _ _ _ _)]

end IsotropicSplitting

end TauCeti
