/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.KroneckerTarget
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.Hom
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.IsotropicSplitting

/-!
# The splitting of maps into a split framed hermitian space

For a splitting `D` of `V` over `V₀` and a framed hermitian space `T`, the induced splitting
`TauCeti.IsotropicSplitting.homTarget` of `Hom(T, V)` has core `Hom(T, V₀)`. In matrices its
frames are `Z ↦ k Z J_T` and `Z ↦ l Z`, and its core embedding sends `Y` to `ι Y`.

At the infinite and finite places the frame of the space of maps is `x_V ⊗ (x_T⁻¹)ᵀ`.
Reading the first frame through its inverse introduces the factor `J_T x_T` on the right,
and reading the opposite frame introduces `x_T`. In the core embedding the two source
frames cancel. These are the frames for the target side of the mixed model in
`New.Space.Splitting.homTarget` in
[grh-lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/DualPair/MixedModel.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Matrix NumberField
open scoped Kronecker NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p m : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀]
  [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {t : m → ℤˣ}
  {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p) (T : FramedHermitianSpace E t)

/-- The splitting of `Hom(T, V)` over `Hom(T, V₀)` induced by a splitting of the target.
Its slice indices are matrices with one row per isotropic direction and one column per
source coordinate. -/
def homTarget : IsotropicSplitting (T.hom V).gram (T.hom V₀).gram (p × m) :=
  (D.kroneckerTarget T.isHermitian_gram T.isUnit_gram).copy (T.gram_hom V) (T.gram_hom V₀)

/-- The first frame of the induced splitting uses the Gram matrix of `T` on the right. -/
@[simp] theorem homTarget_k : (D.homTarget T).k = D.k ⊗ₖ T.gramᵀ := by
  rw [homTarget, copy_k, kroneckerTarget_k]

/-- The opposite frame of the induced splitting acts on each column by `D.l`. -/
@[simp] theorem homTarget_l : (D.homTarget T).l = D.l ⊗ₖ 1 := by
  rw [homTarget, copy_l, kroneckerTarget_l]

/-- The induced core embedding acts on each column by `D.ι`. -/
@[simp] theorem homTarget_ι : (D.homTarget T).ι = D.ι ⊗ₖ 1 := by
  rw [homTarget, copy_ι, kroneckerTarget_ι]

/-- The first coordinate multiplies the projected matrix on the right by `T.gram⁻¹`. -/
@[simp] theorem homTarget_kCoord : (D.homTarget T).kCoord = D.kCoord ⊗ₖ T.gram⁻¹ᵀ := by
  rw [kCoord_def, homTarget_l, T.gram_hom,
    ← kroneckerTarget_l D T.isHermitian_gram T.isUnit_gram, ← kCoord_def, kroneckerTarget_kCoord]

/-- The opposite coordinate reads the slice index column by column. -/
@[simp] theorem homTarget_lCoord : (D.homTarget T).lCoord = D.lCoord ⊗ₖ 1 := by
  rw [lCoord_def, homTarget_k, T.gram_hom,
    ← kroneckerTarget_k D T.isHermitian_gram T.isUnit_gram, ← lCoord_def, kroneckerTarget_lCoord]

/-- The core projection projects each column onto the core of `V`. -/
@[simp] theorem homTarget_ιCoord : (D.homTarget T).ιCoord = D.ιCoord ⊗ₖ 1 := by
  rw [ιCoord_def, homTarget_ι, T.gram_hom, T.gram_hom,
    ← kroneckerTarget_ι D T.isHermitian_gram T.isUnit_gram, ← ιCoord_def, kroneckerTarget_ιCoord]

section

variable {R S a b c : Type*} [CommSemiring R] [CommSemiring S]
  [Fintype a] [Fintype c] (f : R →+* S)

private theorem mappedFrame (P : Matrix a a S) (X : Matrix a b R)
    (Q : Matrix c c S) (Y : Matrix c c R) :
    (P ⊗ₖ Qᵀ) * (X ⊗ₖ Y).map f = (P * X.map f) ⊗ₖ (Yᵀ.map f * Q)ᵀ := by
  rw [map_kronecker, ← mul_kronecker_mul, transpose_map, transpose_mul, transpose_transpose]

private theorem mappedCore [Fintype b] [DecidableEq c]
    (P : Matrix a a S) (X : Matrix a b R) (Q : GL c S) (Z : Matrix b b S) :
    (P ⊗ₖ (Q : Matrix c c S)ᵀ) *
      ((X ⊗ₖ (1 : Matrix c c R)).map f * (Z ⊗ₖ (Q⁻¹ : GL c S).valᵀ)) =
      (P * (X.map f * Z)) ⊗ₖ 1 := by
  rw [← Matrix.mul_assoc, mappedFrame, transpose_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, ← mul_kronecker_mul, ← transpose_mul, Units.inv_mul, transpose_one,
    Matrix.mul_assoc]

end

-- The general adelic-frame rules already simplify these projections. The explicit formulas
-- below expose their Kronecker factors for rewrites before expanding the frames.
/-- The first frame at the infinite places, with the factor `J_T x_T` on the right. -/
theorem homTarget_infiniteSplitting_k :
    (D.homTarget T).infiniteSplitting.k = D.infiniteSplitting.k ⊗ₖ
      (T.gram.map (algebraMap E (InfiniteAdeleRing E)) * (T.frame.1 : Matrix m m _))ᵀ := by
  rw [infiniteSplitting_k, homTarget_k, ← GeneralLinearGroup.coe_inv (T.hom V).frame.1,
    T.coe_inv_frame_fst_hom, GeneralLinearGroup.coe_inv V.frame.1,
    mappedFrame, transpose_transpose, infiniteSplitting_k]

/-- The first frame at the finite places, with the factor `J_T x_T` on the right. -/
theorem homTarget_finiteSplitting_k :
    (D.homTarget T).finiteSplitting.k = D.finiteSplitting.k ⊗ₖ
      (T.gram.map (algebraMap E 𝔸ᶠ[E]) * (T.frame.2 : Matrix m m _))ᵀ := by
  rw [finiteSplitting_k, homTarget_k, ← GeneralLinearGroup.coe_inv (T.hom V).frame.2,
    T.coe_inv_frame_snd_hom, GeneralLinearGroup.coe_inv V.frame.2,
    mappedFrame, transpose_transpose, finiteSplitting_k]

/-- The opposite frame at the infinite places lifts a slice index `Z` to `l_∞ Z x_{T,∞}`. -/
theorem homTarget_infiniteSplitting_l :
    (D.homTarget T).infiniteSplitting.l =
      D.infiniteSplitting.l ⊗ₖ (T.frame.1 : Matrix m m (InfiniteAdeleRing E))ᵀ := by
  rw [infiniteSplitting_l, homTarget_l, ← GeneralLinearGroup.coe_inv (T.hom V).frame.1,
    T.coe_inv_frame_fst_hom, GeneralLinearGroup.coe_inv V.frame.1,
    mappedFrame, transpose_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, infiniteSplitting_l]

/-- The opposite frame at the finite places lifts a slice index `Z` to `l_f Z x_{T,f}`. -/
theorem homTarget_finiteSplitting_l :
    (D.homTarget T).finiteSplitting.l =
      D.finiteSplitting.l ⊗ₖ (T.frame.2 : Matrix m m 𝔸ᶠ[E])ᵀ := by
  rw [finiteSplitting_l, homTarget_l, ← GeneralLinearGroup.coe_inv (T.hom V).frame.2,
    T.coe_inv_frame_snd_hom, GeneralLinearGroup.coe_inv V.frame.2,
    mappedFrame, transpose_one, Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, finiteSplitting_l]

/-- At the infinite places the core embedding acts on columns by the core embedding of `D`. -/
theorem homTarget_infiniteSplitting_ι :
    (D.homTarget T).infiniteSplitting.ι = D.infiniteSplitting.ι ⊗ₖ 1 := by
  rw [infiniteSplitting_ι, homTarget_ι, ← GeneralLinearGroup.coe_inv (T.hom V).frame.1,
    T.coe_inv_frame_fst_hom, GeneralLinearGroup.coe_inv V.frame.1,
    T.coe_frame_fst_hom, mappedCore, infiniteSplitting_ι]

/-- At the finite places the core embedding acts on columns by the core embedding of `D`. -/
theorem homTarget_finiteSplitting_ι :
    (D.homTarget T).finiteSplitting.ι = D.finiteSplitting.ι ⊗ₖ 1 := by
  rw [finiteSplitting_ι, homTarget_ι, ← GeneralLinearGroup.coe_inv (T.hom V).frame.2,
    T.coe_inv_frame_snd_hom, GeneralLinearGroup.coe_inv V.frame.2,
    T.coe_frame_snd_hom, mappedCore, finiteSplitting_ι]

end TauCeti.IsotropicSplitting
