/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix

/-!
# The signs in the frames of an adapted point

Let `D` split a framed hermitian space `V` with signs `s` over `V₀` with signs `s₀`, and let `g` be
adapted to `t`. At the infinite places the frames `F = (F_l, F_k, F_ι)` of `D` seen from `g` and
scaled by `t` are a unitary matrix, and the matrix of the signs `s` exchanges `F_l` and `F_k` and
acts on `F_ι` through the signs `s₀`. So in the real coordinates, every vector fixed by the
signs is `Φ(F_l) c + Φ(F_ι) w + Φ(F_k) c` with `w` fixed by the signs `s₀`.

## Main results

In the namespace `TauCeti.IsotropicSplitting.IsAdapted`:

* `signMatrix_mulVec_realMatrixL_add_realMatrixI_add_realMatrixK`,
  `star_realMatrixL_add_realMatrixI_add_realMatrixK_dotProduct`: the signs and the inner product on
  the vectors `Φ(F_l) a + Φ(F_ι) u + Φ(F_k) b`.
* `exists_realMatrixL_add_realMatrixI_add_realMatrixK_eq`: the coordinates of a vector fixed by the
  signs.

## References

Ported from `New.signMatrix_mulVec_framePoint`, `New.star_framePoint_dotProduct` and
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

variable (Φ : CMType E) [DecidableEq (InfinitePlace E)]

/-- At an adapted point the matrix of the signs exchanges the real matrices of the blocks `F_l` and
`F_k` of the frames, and acts on that of the core block through the signs of the core. -/
theorem IsAdapted.signMatrix_mulVec_realMatrixL_add_realMatrixI_add_realMatrixK
    (hg : D.IsAdapted g t) (a b : InfinitePlace E × p → ℂ) (u : InfinitePlace E × n₀ → ℂ) :
    Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) *ᵥ
        (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a +
          Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ b) =
      Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ b +
        Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ
          (Fock.signMatrix (Fock.blockSign (InfinitePlace E) s₀) *ᵥ u) +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ a := by
  have hL : Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) *
      Φ.realMatrixL (D.adelicFramesAt g t).1 = Φ.realMatrixK (D.adelicFramesAt g t).1 := by
    rw [← Φ.realMatrix_diagonal_intCast, ← CMType.realMatrix_mul,
      hg.diagonal_mul_adelicFramesAt_fst_submatrix_inl_inl]
  have hK : Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) *
      Φ.realMatrixK (D.adelicFramesAt g t).1 = Φ.realMatrixL (D.adelicFramesAt g t).1 := by
    rw [← Φ.realMatrix_diagonal_intCast, ← CMType.realMatrix_mul,
      hg.diagonal_mul_adelicFramesAt_fst_submatrix_inl_inr]
  have hI : Fock.signMatrix (Fock.blockSign (InfinitePlace E) s) *
      Φ.realMatrixI (D.adelicFramesAt g t).1 = Φ.realMatrixI (D.adelicFramesAt g t).1 *
        Fock.signMatrix (Fock.blockSign (InfinitePlace E) s₀) := by
    rw [← Φ.realMatrix_diagonal_intCast, ← Φ.realMatrix_diagonal_intCast, ← CMType.realMatrix_mul,
      hg.diagonal_mul_adelicFramesAt_fst_submatrix_inr, CMType.realMatrix_mul]
  rw [mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hL, hK, hI,
    ← mulVec_mulVec]
  abel

/-- At an adapted point the three blocks of the frames have orthonormal columns, orthogonal to each
other: the inner product of `Φ(F_l) a + Φ(F_ι) u + Φ(F_k) b` and
`Φ(F_l) a' + Φ(F_ι) u' + Φ(F_k) b'` is `⟨a, a'⟩ + ⟨u, u'⟩ + ⟨b, b'⟩`. -/
theorem IsAdapted.star_realMatrixL_add_realMatrixI_add_realMatrixK_dotProduct (hg : D.IsAdapted g t)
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
theorem IsAdapted.exists_realMatrixL_add_realMatrixI_add_realMatrixK_eq (hg : D.IsAdapted g t)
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
  have h' := hg.signMatrix_mulVec_realMatrixL_add_realMatrixI_add_realMatrixK Φ a b u
  rw [h, hy] at h'
  refine ⟨(2⁻¹ : ℂ) • (a + b),
    (2⁻¹ : ℂ) • (u + Fock.signMatrix (Fock.blockSign (InfinitePlace E) s₀) *ᵥ u), ?_, ?_⟩
  · rw [mulVec_smul, mulVec_add, mulVec_mulVec, Fock.signMatrix_mul_signMatrix, one_mulVec,
      add_comm u]
  · have h_avg : y = (2⁻¹ : ℂ) •
        ((Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ a +
            Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ u +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ b) +
          (Φ.realMatrixL (D.adelicFramesAt g t).1 *ᵥ b +
            Φ.realMatrixI (D.adelicFramesAt g t).1 *ᵥ
              (Fock.signMatrix (Fock.blockSign (InfinitePlace E) s₀) *ᵥ u) +
            Φ.realMatrixK (D.adelicFramesAt g t).1 *ᵥ a)) := by
      rw [h, ← h']
      module
    rw [h_avg]
    simp only [mulVec_smul, mulVec_add]
    module

end IsotropicSplitting

end TauCeti
