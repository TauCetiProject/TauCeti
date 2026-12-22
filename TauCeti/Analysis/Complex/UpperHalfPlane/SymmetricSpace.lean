/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Analysis.Matrix.Cartan.Closed.SymmetricSpace.Conformal
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.Analysis.Complex.UpperHalfPlane.UpperLowerHalfPlane

/-!
# The upper half-plane as the symmetric space of `GL(2, ℝ)`

The symmetric space of `GL₂` over `ℚ`, with the positive scalars `A = ℝ_{>0} · 1` of the split
centre removed, is `GL(2, ℝ) ⧸ K A` for `K = O(2)`, and `K A = ℝ^× · O(2)` is the group of
orthogonal similitudes (`TauCeti.FiniteCartanMatrixModel.conformalCompactSubgroup` for the model
`TauCeti.FiniteCartanMatrixModel.generalLinear 2`). This file identifies it with the upper
half-plane `ℍ` under Mathlib's action `UpperHalfPlane.glAction`, in which a matrix of negative
determinant acts by a Möbius transformation followed by complex conjugation.

The stabilizer of `i` under this action is exactly `ℝ^× · O(2)`: a matrix of positive determinant
fixes `i` when it has the form `!![a, b; -b, a]`, one of negative determinant when it has the form
`!![a, b; b, -a]`, and these are the `g` with `gᵀ g` a nonzero scalar matrix. Since the action is
transitive, with the continuous section `x + i y ↦ !![y, x; 0, 1]`, the orbit map `g ↦ g • i`
induces a `GL(2, ℝ)`-equivariant homeomorphism `GL(2, ℝ) ⧸ ℝ^× · O(2) ≃ₜ ℍ`.

The positive determinant part of `ℝ^× · O(2)` is `ℝ^× · SO(2)`, so the negative determinant
matrices of `ℝ^× · O(2)`, such as `diag(-1, 1)` acting by `z ↦ -conj z`, reverse the
orientation of `ℍ`. Keeping them in the stabilizer is what makes the quotient `ℍ` rather than
the two-sheeted `ℍ^± = GL(2, ℝ) ⧸ ℝ^× · SO(2)` of `TauCeti.UpperLowerHalfPlane`.

## Main declarations

* `TauCeti.UpperHalfPlane.stabilizer_I_eq_conformalCompactSubgroup`: the stabilizer of `i` is
  `ℝ^× · O(2)`.
* `TauCeti.UpperHalfPlane.symmetricSpaceHomeomorph`: the equivariant homeomorphism
  `GL(2, ℝ) ⧸ ℝ^× · O(2) ≃ₜ ℍ`, `g ↦ g • i`.

## References

* J. Newton and J. A. Thorne, *Torsion Galois representations over CM fields and Hecke algebras
  in the derived category*, Forum Math. Sigma 4 (2016), e21, §3.1.
-/

public section

noncomputable section

open Matrix UpperHalfPlane TauCeti.FiniteCartanMatrixModel

namespace TauCeti.UpperHalfPlane

/-- The entries of `gᵀ g` for a `2 × 2` matrix `g = !![a, b; c, d]`: it is the scalar `u` exactly
when `a² + c² = u`, `ab + cd = 0` and `b² + d² = u`. -/
private theorem transpose_mul_self_eq_smul_one_iff (g : Matrix (Fin 2) (Fin 2) ℝ) (u : ℝ) :
    gᵀ * g = u • 1 ↔ g 0 0 * g 0 0 + g 1 0 * g 1 0 = u ∧ g 0 0 * g 0 1 + g 1 0 * g 1 1 = 0 ∧
      g 0 1 * g 0 1 + g 1 1 * g 1 1 = u := by
  constructor
  · intro h
    have e (i j : Fin 2) : (gᵀ * g) i j = (u • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := by rw [h]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 0
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 0 1
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using e 1 1
  · rintro ⟨h₀₀, h₀₁, h₁₁⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- **The stabilizer of `i` in `GL(2, ℝ)` is `ℝ^× · O(2)`**, the group of orthogonal similitudes
`K A` of the model `GL(2, ℝ)`: `g` fixes `i` exactly when `gᵀ g` is a nonzero scalar matrix. -/
theorem stabilizer_I_eq_conformalCompactSubgroup :
    MulAction.stabilizer (GL (Fin 2) ℝ) UpperHalfPlane.I =
      (generalLinear 2).conformalCompactSubgroup := by
  ext g
  rw [MulAction.mem_stabilizer_iff, mem_generalLinear_conformalCompactSubgroup_iff]
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℝ).det = g 0 0 * g 1 1 - g 0 1 * g 1 0 :=
    det_fin_two _
  -- the identity `(ad - bc)² = (a² + c²)(b² + d²) - (ab + cd)²` for `g = !![a, b; c, d]`
  have hL : (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 =
      (g 0 0 * g 0 0 + g 1 0 * g 1 0) * (g 0 1 * g 0 1 + g 1 1 * g 1 1) -
        (g 0 0 * g 0 1 + g 1 0 * g 1 1) ^ 2 := by ring
  rcases g.det_ne_zero.lt_or_gt with hneg | hpos
  · rw [gl_smul_I_eq_I_iff_of_neg hneg]
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨Units.mk0 (g 0 0 * g 0 0 + g 1 0 * g 1 0) ?_, ?_⟩, ?_⟩
    · -- `det g = -(a² + c²)` is nonzero
      refine fun h ↦ g.det_ne_zero ?_
      rw [hdet]
      linear_combination -h + g 0 0 * ha - g 1 0 * hb
    · rw [Units.val_mk0, transpose_mul_self_eq_smul_one_iff]
      refine ⟨rfl, ?_, ?_⟩ <;> rw [ha, hb] <;> ring
    · rintro ⟨u, hu⟩
      obtain ⟨h₀₀, h₀₁, h₁₁⟩ := (transpose_mul_self_eq_smul_one_iff _ _).1 hu
      -- `det g = -u`, so `(a + d)² + (b - c)² = 2u + 2 det g = 0`
      have hdu : g 0 0 * g 1 1 - g 0 1 * g 1 0 = -u := by
        rw [h₀₀, h₀₁, h₁₁, sq (0 : ℝ), mul_zero, sub_zero, ← sq] at hL
        rw [hdet] at hneg
        nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
      have h₁ : (g 0 0 + g 1 1) ^ 2 + (g 0 1 - g 1 0) ^ 2 = 0 := by
        linear_combination h₀₀ + h₁₁ + 2 * hdu
      constructor <;> nlinarith [h₁, sq_nonneg (g 0 0 + g 1 1), sq_nonneg (g 0 1 - g 1 0)]
  · rw [gl_smul_I_eq_I_iff_of_pos hpos]
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨Units.mk0 (g 0 0 * g 0 0 + g 1 0 * g 1 0) ?_, ?_⟩, ?_⟩
    · -- `det g = a² + c²` is nonzero
      refine fun h ↦ g.det_ne_zero ?_
      rw [hdet]
      linear_combination h - g 0 0 * ha - g 1 0 * hb
    · rw [Units.val_mk0, transpose_mul_self_eq_smul_one_iff]
      refine ⟨rfl, ?_, ?_⟩ <;> rw [ha, hb] <;> ring
    · rintro ⟨u, hu⟩
      obtain ⟨h₀₀, h₀₁, h₁₁⟩ := (transpose_mul_self_eq_smul_one_iff _ _).1 hu
      -- `det g = u`, so `(a - d)² + (b + c)² = 2u - 2 det g = 0`
      have hdu : g 0 0 * g 1 1 - g 0 1 * g 1 0 = u := by
        rw [h₀₀, h₀₁, h₁₁, sq (0 : ℝ), mul_zero, sub_zero, ← sq] at hL
        rw [hdet] at hpos
        nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
      have h₁ : (g 0 0 - g 1 1) ^ 2 + (g 0 1 + g 1 0) ^ 2 = 0 := by
        linear_combination h₀₀ + h₁₁ - 2 * hdu
      constructor <;> nlinarith [h₁, sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 + g 1 0)]

/-- The continuous section `x + i y ↦ !![y, x; 0, 1]` of the orbit map `g ↦ g • i` on `ℍ`. -/
private theorem sectionGL_ofUpperHalfPlane_smul_I (z : ℍ) :
    UpperLowerHalfPlane.sectionGL (UpperLowerHalfPlane.ofUpperHalfPlane z) • UpperHalfPlane.I =
      z := by
  have hpos : 0 < (UpperLowerHalfPlane.sectionGL (UpperLowerHalfPlane.ofUpperHalfPlane z)).det.val
    := by simpa [UpperLowerHalfPlane.det_sectionGL] using z.im_pos
  refine UpperLowerHalfPlane.ofUpperHalfPlane_injective ?_
  have hI : UpperLowerHalfPlane.ofUpperHalfPlane UpperHalfPlane.I = UpperLowerHalfPlane.I :=
    UpperLowerHalfPlane.ext <| by
      rw [UpperLowerHalfPlane.coe_ofUpperHalfPlane, UpperLowerHalfPlane.coe_I, UpperHalfPlane.coe_I]
  rw [UpperLowerHalfPlane.ofUpperHalfPlane_smul_of_det_pos hpos, hI]
  exact UpperLowerHalfPlane.sectionGL_smul_I _

/-- **The upper half-plane is the symmetric space of `GL(2, ℝ)`**: the orbit map `g ↦ g • i` of
`UpperHalfPlane.glAction` induces a homeomorphism `GL(2, ℝ) ⧸ ℝ^× · O(2) ≃ₜ ℍ`. -/
def symmetricSpaceHomeomorph :
    GL (Fin 2) ℝ ⧸ (generalLinear 2).conformalCompactSubgroup ≃ₜ ℍ where
  toFun := Quotient.lift (fun g ↦ g • UpperHalfPlane.I) fun a b hab ↦ by
    have h : a⁻¹ * b ∈ MulAction.stabilizer (GL (Fin 2) ℝ) UpperHalfPlane.I := by
      rw [stabilizer_I_eq_conformalCompactSubgroup]
      exact QuotientGroup.leftRel_apply.1 hab
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h
    exact h.symm
  invFun z :=
    QuotientGroup.mk (UpperLowerHalfPlane.sectionGL (UpperLowerHalfPlane.ofUpperHalfPlane z))
  left_inv q := by
    induction q using QuotientGroup.induction_on with | H g => ?_
    refine QuotientGroup.eq.2 <| (SetLike.ext_iff.1 stabilizer_I_eq_conformalCompactSubgroup _).1 ?_
    rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    -- the lift evaluates on the class of `g` to `g • i`
    exact (sectionGL_ofUpperHalfPlane_smul_I (g • UpperHalfPlane.I)).symm
  right_inv z := sectionGL_ofUpperHalfPlane_smul_I z
  continuous_toFun := (continuous_id.smul continuous_const).quotient_lift _
  continuous_invFun := continuous_quot_mk.comp <| UpperLowerHalfPlane.continuous_sectionGL.comp <|
    UpperLowerHalfPlane.isEmbedding_coe.continuous_iff.2 <| by
      simpa only [Function.comp_def, UpperLowerHalfPlane.coe_ofUpperHalfPlane] using
        UpperHalfPlane.continuous_coe

/-- The class of `g` corresponds to `g • i`. -/
@[simp]
theorem symmetricSpaceHomeomorph_mk (g : GL (Fin 2) ℝ) :
    symmetricSpaceHomeomorph (QuotientGroup.mk g) = g • UpperHalfPlane.I :=
  (rfl)

/-- The homeomorphism `GL(2, ℝ) ⧸ ℝ^× · O(2) ≃ₜ ℍ` is `GL(2, ℝ)`-equivariant. -/
theorem symmetricSpaceHomeomorph_smul (g : GL (Fin 2) ℝ)
    (q : GL (Fin 2) ℝ ⧸ (generalLinear 2).conformalCompactSubgroup) :
    symmetricSpaceHomeomorph (g • q) = g • symmetricSpaceHomeomorph q := by
  induction q using QuotientGroup.induction_on with | H h => ?_
  rw [MulAction.Quotient.smul_mk, symmetricSpaceHomeomorph_mk, symmetricSpaceHomeomorph_mk,
    smul_eq_mul, mul_smul]

end TauCeti.UpperHalfPlane
