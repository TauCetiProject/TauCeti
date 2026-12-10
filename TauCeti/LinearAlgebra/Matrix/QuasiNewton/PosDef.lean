/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Inverse

/-!
# Positive definiteness of the BFGS and DFP updates

The DFP update `B₊ = (1 - ρ y sᵀ) B (1 - ρ s yᵀ) + ρ y yᵀ`, with `ρ = (yᵀ s)⁻¹`, of a positive
definite matrix `B` along a step `s` with gradient change `y` is positive definite exactly when
the curvature condition `0 < sᵀ y` holds, provided `sᵀ y ≠ 0`. The same holds for the BFGS
update: its inverse is the DFP update of `B⁻¹` with `s` and `y` interchanged
(`Matrix.inv_bfgsUpdate`), and a matrix is positive definite exactly when its inverse is.
Positive definiteness is
Mathlib's `Matrix.PosDef`. The statement holds over any linearly ordered field with a star
operation, such as `ℝ`; a positive definite matrix forces the star to be trivial
(`Matrix.PosDef.trivialStar`).

## Main results

* `Matrix.dfpUpdate_posDef_iff`: for `B` positive definite and `sᵀ y ≠ 0`, the DFP update is
  positive definite if and only if `0 < sᵀ y`.
* `Matrix.bfgsUpdate_posDef_iff`: for `B` positive definite and `sᵀ y ≠ 0`, the BFGS update is
  positive definite if and only if `0 < sᵀ y`.

## References

* J. E. Dennis and J. J. Moré, *Quasi-Newton methods, motivation and theory*, SIAM Review 19
  (1977), 46-89: Theorems 7.7 and 7.8.
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [StarRing 𝕜]
  [Fintype ι] [DecidableEq ι]

/-- **Hereditary positive definiteness of the DFP update.** If `B` is positive definite and
`sᵀ y ≠ 0`, the DFP update `dfpUpdate B s y` is positive definite if and only if `0 < sᵀ y`. -/
theorem dfpUpdate_posDef_iff {B : Matrix ι ι 𝕜} (hB : B.PosDef) {s y : ι → 𝕜}
    (hsy : s ⬝ᵥ y ≠ 0) : (dfpUpdate B s y).PosDef ↔ 0 < s ⬝ᵥ y := by
  -- `sᵀ y ≠ 0` makes `ι` nonempty, and then `B` forces the star of `𝕜` to be trivial.
  have : Nonempty ι := not_isEmpty_iff.1 fun _ ↦ hsy (by simp [dotProduct])
  have := hB.trivialStar
  refine ⟨fun h ↦ ?_, fun hpos ↦ ?_⟩
  · have hs : s ≠ 0 := by
      rintro rfl
      simp at hsy
    simpa [dfpUpdate_mulVec B hsy] using h.dotProduct_mulVec_pos hs
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.2 (hB.isHermitian.isSymm.dfpUpdate s y)) fun x hx ↦ ?_
  have hρ : 0 < (y ⬝ᵥ s)⁻¹ := inv_pos.2 (dotProduct_comm s y ▸ hpos)
  rw [star_trivial, dotProduct_dfpUpdate_mulVec]
  set z := x - ((y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x)) • s with hz
  rcases eq_or_ne z 0 with h0 | h0
  · -- `z = 0` makes `x` a multiple of `s`, so `yᵀ x ≠ 0` because `x ≠ 0`.
    have hyx : y ⬝ᵥ x ≠ 0 := by
      intro h
      rw [hz] at h0
      exact hx (by simpa [h] using h0)
    simpa [h0] using mul_pos hρ (sq_pos_iff.2 hyx)
  · have hBz : 0 < z ⬝ᵥ (B *ᵥ z) := by simpa using hB.dotProduct_mulVec_pos h0
    exact add_pos_of_pos_of_nonneg hBz (mul_nonneg hρ.le (sq_nonneg _))

omit [DecidableEq ι] in
/-- **Hereditary positive definiteness of the BFGS update.** If `B` is positive definite and
`sᵀ y ≠ 0`, the BFGS update `bfgsUpdate B s y` is positive definite if and only if `0 < sᵀ y`. -/
theorem bfgsUpdate_posDef_iff {B : Matrix ι ι 𝕜} (hB : B.PosDef) {s y : ι → 𝕜}
    (hsy : s ⬝ᵥ y ≠ 0) : (bfgsUpdate B s y).PosDef ↔ 0 < s ⬝ᵥ y := by
  classical
  -- `sᵀ y ≠ 0` makes `ι` nonempty, and then `B` forces the star of `𝕜` to be trivial.
  have : Nonempty ι := not_isEmpty_iff.1 fun _ ↦ hsy (by simp [dotProduct])
  have := hB.trivialStar
  have hs : s ≠ 0 := by
    rintro rfl
    simp at hsy
  have hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0 := by simpa using (hB.dotProduct_mulVec_pos hs).ne'
  have hys : y ⬝ᵥ s ≠ 0 := by rwa [dotProduct_comm]
  -- The inverse of the BFGS update of `B` is the DFP update of `B⁻¹` with `s` and `y`
  -- interchanged, and `B⁻¹` is positive definite.
  rw [← posDef_inv_iff, inv_bfgsUpdate (B.isUnit_iff_isUnit_det.1 hB.isUnit) hsy hsBs,
    bfgsInvUpdate_eq_dfpUpdate, dfpUpdate_posDef_iff hB.inv hys, dotProduct_comm]

end Matrix
