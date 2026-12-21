/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix
public import Mathlib.Algebra.Lie.Classical

/-!
# The signs in the frames of an adapted point

Let `D` split a framed hermitian space `V` with signs `s` over `V₀` with signs `s₀`, and let `g` be
adapted to `t`. At the infinite places the frames `F = (F_l, F_k, F_ι)` of `D` seen from `g` and
scaled by `t` are a unitary matrix, and the matrix of the signs `s` exchanges `F_l` and `F_k` and
acts on `F_ι` through the signs `s₀`. So in the real coordinates, every vector fixed by the
signs is `Φ(F_l) c + Φ(F_ι) w + Φ(F_k) c` with `w` fixed by the signs `s₀`.

## Main results

* `TauCeti.IsotropicSplitting.IsAdapted.diagonal_mul_adelicFramesAt_fst`:
  `diag(s) F = F diag((0 1; 1 0), diag(s₀))`.
* `TauCeti.IsotropicSplitting.IsAdapted.signMatrix_mulVec_realFrame`,
  `TauCeti.IsotropicSplitting.IsAdapted.star_realFrame_dotProduct`: the signs and the inner product
  on the vectors `Φ(F_l) a + Φ(F_ι) u + Φ(F_k) b`.
* `TauCeti.IsotropicSplitting.IsAdapted.exists_eq_realFrame_of_signMatrix_mulVec_eq`: the
  coordinates of a vector fixed by the signs.
* `TauCeti.IsotropicSplitting.IsBaseAdapted.diagonal_mul_infiniteSplitting_k`,
  `TauCeti.IsotropicSplitting.IsBaseAdapted.infiniteSplitting_lCoord_mul_diagonal`: for a
  base-adapted splitting `diag(s) k = l` and `lCoord diag(s) = kCoord`.

## References

Ported from `New.frameAt_real_mul_conjTranspose`, `New.signMatrix_mul_frameAt_real`,
`New.signMatrix_mulVec_framePoint`, `New.star_framePoint_dotProduct` and
`New.exists_framePoint_eq_of_posProj_eq` in `src/Lib/SiegelWeil/Tower/TestVector.lean` of the
community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
The source treats the point `1`, and names `Φ(F_l) a + Φ(F_ι) u + Φ(F_k) b` in the real mixed model.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n₀ p : Type*} [Fintype n] [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p]
  [DecidableEq p] {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s}
  {V₀ : FramedHermitianSpace E s₀} {D : IsotropicSplitting V.gram V₀.gram p}
  {g : adelicUnitaryGroup E s} {t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E]}

/-- At an adapted point the rows of the frames at the infinite places are orthonormal. -/
theorem IsAdapted.adelicFramesAt_fst_mul_conjTranspose_self (hg : D.IsAdapted g t) :
    (D.adelicFramesAt g t).1 * (D.adelicFramesAt g t).1ᴴ = 1 := by
  have h_card : Fintype.card ((p ⊕ p) ⊕ n₀) = Fintype.card n := by
    rw [D.card_eq, Fintype.card_sum, Fintype.card_sum]
    ring
  exact (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h_card)).1
    (isAdapted_iff.1 hg).conjTranspose_mul_self

/-- Let `g` be adapted to `t`. At the infinite places the matrix of the signs of `V` exchanges the
blocks `F_l` and `F_k` of the frames `F` seen from `g` and scaled by `t`, and acts on the core block
through the signs of `V₀`: `diag(s) F = F diag((0 1; 1 0), diag(s₀))`. -/
theorem IsAdapted.diagonal_mul_adelicFramesAt_fst (hg : D.IsAdapted g t) :
    diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * (D.adelicFramesAt g t).1 =
      (D.adelicFramesAt g t).1 * fromBlocks (LieAlgebra.Orthogonal.JD p _) 0 0
        (diagonal fun i ↦ ((s₀ i : ℤ) : InfiniteAdeleRing E)) := by
  rw [← D.conjTranspose_mul_mul_adelicFramesAt_fst g t, Matrix.mul_assoc _ᴴ, ← Matrix.mul_assoc,
    hg.adelicFramesAt_fst_mul_conjTranspose_self, Matrix.one_mul]

variable (Φ : CMType E) [DecidableEq (InfinitePlace E)]

/-- At an adapted point the matrix of the signs exchanges the real matrices of the blocks `F_l` and
`F_k` of the frames, and acts on that of the core block through the signs of the core. -/
theorem IsAdapted.signMatrix_mulVec_realFrame (hg : D.IsAdapted g t)
    (a b : InfinitePlace E × p → ℂ) (u : InfinitePlace E × n₀ → ℂ) :
    Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) *ᵥ
        (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a +
          Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ b) =
      Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ b +
        Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ
          (Fock.signMatrix (Fock.blockSign (InfinitePlace E) s₀) *ᵥ u) +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ a := by
  have h := hg.diagonal_mul_adelicFramesAt_fst
  generalize (D.adelicFramesAt g t).1 = M at h
  -- Read `diag(s) M = M diag((0 1; 1 0), diag(s₀))` on the three blocks of columns.
  have hL : Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) * Φ.realMatrixL M =
      Φ.realMatrixK M := by
    rw [← Φ.realMatrix_diagonal_intCast, ← CMType.realMatrix_mul]
    congr 1
    ext1 i j
    simpa [Matrix.mul_apply, diagonal_apply, Fintype.sum_sum_type, LieAlgebra.Orthogonal.JD,
      Matrix.one_apply] using congrFun₂ h i (Sum.inl (Sum.inl j))
  have hK : Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) * Φ.realMatrixK M =
      Φ.realMatrixL M := by
    rw [← hL, ← Matrix.mul_assoc, Fock.signMatrix_mul_signMatrix, Matrix.one_mul]
  have hI : Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) * Φ.realMatrixI M =
      Φ.realMatrixI M * Fock.signMatrix (Fock.blockSign (InfinitePlace E) s₀) := by
    rw [← Φ.realMatrix_diagonal_intCast, ← Φ.realMatrix_diagonal_intCast,
      ← CMType.realMatrix_mul, ← CMType.realMatrix_mul]
    congr 1
    ext1 i j
    simpa [Matrix.mul_apply, diagonal_apply, Fintype.sum_sum_type] using
      congrFun₂ h i (Sum.inr j)
  rw [mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hL, hK, hI,
    ← mulVec_mulVec]
  abel

/-- At an adapted point the three blocks of the frames have orthonormal columns, orthogonal to each
other: the inner product of `Φ(F_l) a + Φ(F_ι) u + Φ(F_k) b` and
`Φ(F_l) a' + Φ(F_ι) u' + Φ(F_k) b'` is `⟨a, a'⟩ + ⟨u, u'⟩ + ⟨b, b'⟩`. -/
theorem IsAdapted.star_realFrame_dotProduct (hg : D.IsAdapted g t)
    (a b a' b' : InfinitePlace E × p → ℂ) (u u' : InfinitePlace E × n₀ → ℂ) :
    star (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a +
          Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ b) ⬝ᵥ
        (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a' +
          Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u' +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ b') =
      star a ⬝ᵥ a' + star u ⬝ᵥ u' + star b ⬝ᵥ b' := by
  have h := Φ.conjTranspose_realMatrix_mul_self (isAdapted_iff.1 hg).conjTranspose_mul_self
  generalize (D.adelicFramesAt g t).1 = M at h
  -- The combination of the three blocks is `Φ(M)` applied to the three vectors side by side.
  let join (a b : InfinitePlace E × p → ℂ) (u : InfinitePlace E × n₀ → ℂ) :
      InfinitePlace E × ((p ⊕ p) ⊕ n₀) → ℂ := fun x ↦
    Sum.elim (Sum.elim (fun i ↦ a (x.1, i)) fun i ↦ b (x.1, i)) (fun i ↦ u (x.1, i)) x.2
  have h_join (a b u) : Φ.realMatrixL M *ᵥ a + Φ.realMatrixI M *ᵥ u + Φ.realMatrixK M *ᵥ b =
      Φ.realMatrix M *ᵥ join a b u := by
    ext ⟨w, i⟩
    simp only [Pi.add_apply, CMType.realMatrix_mulVec_apply, Fintype.sum_sum_type, join,
      submatrix_apply, id, Function.comp_apply, Sum.elim_inl, Sum.elim_inr]
    ring
  rw [h_join, h_join, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h, vecMul_one]
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type, join, Pi.star_apply,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]
  ring

/-- At an adapted point, a vector `y` fixed by the matrix of the signs is
`Φ(F_l) c + Φ(F_ι) w + Φ(F_k) c`, with `w` fixed by the matrix of the signs of the core. -/
theorem IsAdapted.exists_eq_realFrame_of_signMatrix_mulVec_eq (hg : D.IsAdapted g t)
    {y : InfinitePlace E × n → ℂ}
    (hy : Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) *ᵥ y = y) :
    ∃ (c : InfinitePlace E × p → ℂ) (w : InfinitePlace E × n₀ → ℂ),
      Fock.signMatrix (Fock.blockSign (InfinitePlace E) s₀) *ᵥ w = w ∧
        Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ c +
          Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ w +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ c = y := by
  have h_mul := hg.adelicFramesAt_fst_mul_conjTranspose_self
  have h_span : ∃ a b u, Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a +
      Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u +
        Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ b = y := by
    generalize (D.adelicFramesAt g t).1 = M at h_mul
    let x := (Φ.realMatrix M)ᴴ *ᵥ y
    refine ⟨fun i ↦ x (i.1, .inl (.inl i.2)), fun i ↦ x (i.1, .inl (.inr i.2)),
      fun i ↦ x (i.1, .inr i.2), ?_⟩
    have hx : Φ.realMatrix M *ᵥ x = y := by
      rw [mulVec_mulVec, CMType.conjTranspose_realMatrix, ← CMType.realMatrix_mul, h_mul,
        CMType.realMatrix_one, one_mulVec]
    conv_rhs => rw [← hx]
    ext ⟨w, i⟩
    simp only [Pi.add_apply, CMType.realMatrix_mulVec_apply, Fintype.sum_sum_type,
      submatrix_apply, id, Function.comp_apply]
    ring
  obtain ⟨a, b, u, h⟩ := h_span
  -- Average `y` with its image under the matrix of the signs.
  have h' := hg.signMatrix_mulVec_realFrame Φ a b u
  rw [h, hy] at h'
  refine ⟨(2⁻¹ : ℂ) • (a + b),
    (2⁻¹ : ℂ) • (u + Fock.signMatrix (Fock.blockSign (InfinitePlace E) s₀) *ᵥ u), ?_, ?_⟩
  · rw [mulVec_smul, mulVec_add, mulVec_mulVec, Fock.signMatrix_mul_signMatrix, one_mulVec,
      add_comm u]
  · have h_two : y = (2⁻¹ : ℂ) • (y + y) := by
      rw [← two_smul ℂ y, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [h_two]
    conv_rhs => enter [2]; rw [← h]; enter [2]; rw [h, h']
    simp only [mulVec_smul, mulVec_add]
    module

omit [DecidableEq (InfinitePlace E)] in
/-- For a base-adapted splitting, the matrix of the signs exchanges the frames `l` and `k` at the
infinite places: `diag(s) k = l`. -/
theorem IsBaseAdapted.diagonal_mul_infiniteSplitting_k (hD : IsBaseAdapted V V₀ D) :
    diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) * D.infiniteSplitting.k =
      D.infiniteSplitting.l := by
  have h := ((D.isAdapted_one_one_iff).2 hD).diagonal_mul_adelicFramesAt_fst
  rw [adelicFramesAt_one_one, adelicFrames_fst_eq_fromCols_infiniteSplitting] at h
  ext1 i j
  simpa [-infiniteSplitting_k, -infiniteSplitting_l, Matrix.mul_apply, diagonal_apply,
    Fintype.sum_sum_type, LieAlgebra.Orthogonal.JD, Matrix.one_apply] using
    congrFun₂ h i (Sum.inl (Sum.inr j))

omit [DecidableEq (InfinitePlace E)] in
/-- For a base-adapted splitting, the matrix of the signs exchanges the coordinates along `l` and
`k` at the infinite places: `lCoord diag(s) = kCoord`. -/
theorem IsBaseAdapted.infiniteSplitting_lCoord_mul_diagonal (hD : IsBaseAdapted V V₀ D) :
    D.infiniteSplitting.lCoord * diagonal (fun i ↦ ((s i : ℤ) : InfiniteAdeleRing E)) =
      D.infiniteSplitting.kCoord := by
  rw [kCoord_def, ← hD.diagonal_mul_infiniteSplitting_k, conjTranspose_mul,
    D.infiniteSplitting.isHermitian.eq, lCoord_def]

end IsotropicSplitting

end TauCeti
