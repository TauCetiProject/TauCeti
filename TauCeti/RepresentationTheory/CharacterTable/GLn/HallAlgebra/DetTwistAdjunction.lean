/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist

import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius

/-!
# Determinant twisting, cuspidality, and Hall-algebra adjunction

For a multiplicative character `χ : MulChar k ℂ` of a finite field `k`, the determinant-twisting
`ℂ`-algebra endomorphism `χ.detTwist` of `TauCeti.HallAlgebra k` interacts cleanly with
Harish-Chandra restriction (`blockAverage`), cuspidality (`IsCuspidal`), the rank inner product
(`rankInner`), and the multiplication adjoint (`mulAdjoint`):

* `MulChar.detChar_ne_zero`: `χ.detChar ≠ 0`.
* `MulChar.detTwist_mul`, `MulChar.detTwist_constOne`: composition law
  `(χ₁ * χ₂).detTwist F = χ₁.detTwist (χ₂.detTwist F)` and `χ.detTwist constOne = χ.detChar`.
* `TauCeti.HallAlgebra.blockAverage_detTwist`, `TauCeti.HallAlgebra.blockAverage_detChar`:
  `blockAverage (χ.detTwist F) a = χ.detChar a • χ.detTwist (blockAverage F a)` and
  `blockAverage χ.detChar a = χ.detChar a • χ.detChar`.
* `TauCeti.HallAlgebra.IsCuspidal.detTwist`: determinant twisting preserves cuspidality.
* `TauCeti.HallAlgebra.rankInner_detTwist_left`, `TauCeti.HallAlgebra.rankInner_detTwist_right`,
  `TauCeti.HallAlgebra.rankInner_detTwist`: `χ.detTwist` is unitary for `rankInner n` with adjoint
  `χ⁻¹.detTwist`.
* `TauCeti.HallAlgebra.mulAdjoint_detTwist`: equivariance
  `mulAdjoint d (χ.detTwist f) (χ.detTwist F) = χ.detTwist (mulAdjoint d f F)`.
* `TauCeti.HallAlgebra.mulAdjoint_detChar`, `TauCeti.HallAlgebra.mulAdjoint_detChar_eq_zero_iff`:
  `mulAdjoint d f χ.detChar = rankInner d f χ.detChar • χ.detChar`, generalizing
  `mulAdjoint_constOne` to arbitrary determinant characters.

## References

* J. A. Green, *The characters of the finite general linear groups*, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  files `src/Lib/LocalGL/Green/TauFunctions.lean` (`New.detChar`) and
  `src/Lib/LocalGL/Green/LabelCharacters.lean` (`New.evalGL_labelChar_mul_det`,
  `New.skew_detChar_labelChar_eq_zero`), extending `MulChar.detTwist` to its compatibility with
  block averages, cuspidality, rank inner products, and multiplication adjoints.
-/

public section

open ComplexConjugate TauCeti TauCeti.HallAlgebra TauCeti.SimilarityClass

namespace MulChar

/-- Every determinant character `χ.detChar` is nonzero (it equals `1` on the rank-`0` class). -/
theorem detChar_ne_zero {k : Type*} [Field k] (χ : MulChar k ℂ) : χ.detChar ≠ 0 := by
  intro h
  have h0 : χ.detChar (ofEnd (0 : Module.End k (Fin 0 → k))) = 1 :=
    detChar_eq_one_of_dim_eq_zero χ (by simp)
  rw [h] at h0
  exact zero_ne_one h0

section Finite

variable {k : Type*} [Field k] [Finite k]

/-- Twisting by a product of characters is the composition of the individual determinant twists. -/
theorem detTwist_mul (χ₁ χ₂ : MulChar k ℂ) (F : HallAlgebra k) :
    (χ₁ * χ₂).detTwist F = χ₁.detTwist (χ₂.detTwist F) := by
  ext c
  simp [detTwist_apply, detChar_apply, mul_assoc]

/-- Twisting the constant function `𝟙` by `χ` yields the determinant character `χ.detChar`. -/
@[simp]
theorem detTwist_constOne (χ : MulChar k ℂ) : χ.detTwist constOne = χ.detChar := by
  ext c
  simp [detTwist_apply, constOne_apply]

end Finite

end MulChar

namespace TauCeti.HallAlgebra

section BlockAverage

variable {k : Type*} [Field k] [Fintype k]

/-- Determinant twisting pulls out of `blockAverage` via multiplicativity of the determinant on
block upper triangular matrices. -/
theorem blockAverage_detTwist (χ : MulChar k ℂ) (F : HallAlgebra k) (a : SimilarityClass k) :
    blockAverage (χ.detTwist F) a = χ.detChar a • χ.detTwist (blockAverage F a) := by
  ext b
  rw [← ofEnd_rep a, ← ofEnd_rep b, ← Matrix.toLin'_toMatrix' a.rep,
    ← Matrix.toLin'_toMatrix' b.rep]
  simp only [smul_apply, MulChar.detTwist_apply, blockAverage_toLin', MulChar.detChar_ofEnd,
    LinearMap.det_toLin', Matrix.det_fromBlocks_zero₂₁, map_mul, mul_assoc, Finset.mul_expect]

/-- The block average of `χ.detChar` at `a` is `χ.detChar a • χ.detChar`. -/
@[simp]
theorem blockAverage_detChar (χ : MulChar k ℂ) (a : SimilarityClass k) :
    blockAverage χ.detChar a = χ.detChar a • χ.detChar := by
  rw [← MulChar.detTwist_constOne χ, blockAverage_detTwist, blockAverage_constOne,
    MulChar.detTwist_constOne]

/-- Determinant twisting preserves cuspidality in the Hall algebra. -/
theorem IsCuspidal.detTwist {F : HallAlgebra k} (hF : F.IsCuspidal) (χ : MulChar k ℂ) :
    (χ.detTwist F).IsCuspidal :=
  isCuspidal_iff.mpr fun a b ha hb ↦ by
    rw [blockAverage_detTwist, smul_apply, MulChar.detTwist_apply, hF.blockAverage_eq_zero ha hb,
      mul_zero, mul_zero]

end BlockAverage

section Adjunction

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- Moving a determinant twist from the left to the right argument of `rankInner` replaces `χ` by
`χ⁻¹`. -/
theorem rankInner_detTwist_left (n : ℕ) (χ : MulChar k ℂ) (F H : HallAlgebra k) :
    rankInner n (χ.detTwist F) H = rankInner n F (χ⁻¹.detTwist H) := by
  simp only [rankInner_def]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  have hnorm : ‖χ (g : Matrix (Fin n) (Fin n) k).det‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one
      (by rw [← map_pow, ← Matrix.GeneralLinearGroup.val_det_apply, ← Units.val_pow_eq_pow_val,
        pow_card_eq_one, Units.val_one, map_one])
      Fintype.card_ne_zero
  simp only [MulChar.detTwist_apply, MulChar.detChar_ofEnd, LinearMap.det_toLin', map_mul,
    ← Complex.inv_eq_conj hnorm, ← MulChar.inv_apply_eq_inv']
  ring

/-- Moving a determinant twist from the right to the left argument of `rankInner` replaces `χ` by
`χ⁻¹`. -/
theorem rankInner_detTwist_right (n : ℕ) (χ : MulChar k ℂ) (F H : HallAlgebra k) :
    rankInner n F (χ.detTwist H) = rankInner n (χ⁻¹.detTwist F) H := by
  rw [rankInner_detTwist_left, inv_inv]

/-- Determinant twisting is unitary for the rank inner product `rankInner n`. -/
@[simp]
theorem rankInner_detTwist (n : ℕ) (χ : MulChar k ℂ) (F H : HallAlgebra k) :
    rankInner n (χ.detTwist F) (χ.detTwist H) = rankInner n F H := by
  rw [rankInner_detTwist_left, ← MulChar.detTwist_mul, inv_mul_cancel]
  simp only [rankInner_def]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  simp only [MulChar.detTwist_apply, MulChar.detChar_ofEnd, LinearMap.det_toLin',
    MulChar.one_apply (Matrix.GeneralLinearGroup.val_det_apply g ▸ g.det.isUnit), one_mul]

/-- The multiplication adjoint `mulAdjoint` is equivariant under simultaneous determinant twisting
of both arguments. -/
theorem mulAdjoint_detTwist (d : ℕ) (χ : MulChar k ℂ) (f F : HallAlgebra k) :
    mulAdjoint d (χ.detTwist f) (χ.detTwist F) = χ.detTwist (mulAdjoint d f F) := by
  ext a
  rw [mulAdjoint_apply, blockAverage_detTwist, rankInner_smul_right, rankInner_detTwist,
    MulChar.detTwist_apply, mulAdjoint_apply]

/-- The multiplication adjoint `∂_{d,f}` acts on `χ.detChar` by the scalar `⟨f, χ.detChar⟩_d`. -/
theorem mulAdjoint_detChar (d : ℕ) (f : HallAlgebra k) (χ : MulChar k ℂ) :
    mulAdjoint d f χ.detChar = rankInner d f χ.detChar • χ.detChar := by
  ext a
  rw [mulAdjoint_apply, blockAverage_detChar, rankInner_smul_right, smul_apply, mul_comm]

/-- `∂_{d,f} χ.detChar` vanishes if and only if `f` is orthogonal to `χ.detChar` in rank `d`. -/
theorem mulAdjoint_detChar_eq_zero_iff (d : ℕ) (f : HallAlgebra k) (χ : MulChar k ℂ) :
    mulAdjoint d f χ.detChar = 0 ↔ rankInner d f χ.detChar = 0 := by
  rw [mulAdjoint_detChar, smul_eq_zero_iff_left χ.detChar_ne_zero]

end Adjunction

end TauCeti.HallAlgebra
