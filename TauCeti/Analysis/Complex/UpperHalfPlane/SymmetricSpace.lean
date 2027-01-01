/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.UpperLowerHalfPlane
public import TauCeti.Analysis.Matrix.Cartan.Closed.SymmetricSpace.Conformal
import TauCeti.Topology.Algebra.Group.Quotient.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.GroupAction.Transitive
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo

/-!
# The upper half-plane as the symmetric space of `GL(2, ℝ)`

The symmetric space of `GL₂` over `ℚ`, with the positive scalars `A = ℝ_{>0} · 1` of the split
centre removed, is `GL(2, ℝ) ⧸ K A` for `K = O(2)`, and `K A = ℝ^× · O(2)` is the group of
orthogonal similitudes (`TauCeti.FiniteCartanMatrixModel.similitudeSubgroup` for the model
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

* `TauCeti.UpperHalfPlane.stabilizer_I_eq_similitudeSubgroup`: the stabilizer of `i` is
  `ℝ^× · O(2)`; `TauCeti.UpperHalfPlane.mem_stabilizer_I_iff_exists_orthogonalGroup` is the same
  with Mathlib's group `Matrix.orthogonalGroup (Fin 2) ℝ`.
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

/-- **The stabilizer of `i` in `GL(2, ℝ)` is `ℝ^× · O(2)`**, the group of orthogonal similitudes
`K A` of the model `GL(2, ℝ)`: `g` fixes `i` exactly when `gᵀ g` is a nonzero scalar matrix. -/
theorem stabilizer_I_eq_similitudeSubgroup :
    MulAction.stabilizer (GL (Fin 2) ℝ) UpperHalfPlane.I =
      (generalLinear 2).similitudeSubgroup := by
  ext g
  rw [MulAction.mem_stabilizer_iff, mem_generalLinear_similitudeSubgroup_iff]
  -- for a sign `ε = ±1` with `ε det g > 0`, the fixed-point criterion `a = ε d`, `b = -ε c` for
  -- `g = !![a, b; c, d]` holds exactly when `gᵀ g` is a nonzero scalar, necessarily `ε det g`
  have key (ε : ℝ) (hε : ε * ε = 1) (hdet : 0 < ε * (g : Matrix (Fin 2) (Fin 2) ℝ).det) :
      (g 0 0 = ε * g 1 1 ∧ g 0 1 = -(ε * g 1 0)) ↔
        ∃ u : ℝˣ, (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * g = (u : ℝ) • 1 := by
    rw [det_fin_two] at hdet
    refine ⟨fun ⟨ha, hb⟩ ↦ ⟨Units.mk0 _ hdet.ne', ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
    · rw [Units.val_mk0, transpose_mul_self_eq_smul_one_iff_fin_two]
      refine ⟨?_, ?_, ?_⟩
      · linear_combination g 0 0 * ha + ε * g 1 0 * hb - g 1 0 * g 1 0 * hε
      · linear_combination g 0 0 * hb - ε * g 1 0 * ha - g 1 0 * g 1 1 * hε
      · linear_combination g 0 1 * hb - ε * g 1 1 * ha - g 1 1 * g 1 1 * hε
    · obtain ⟨h₀₀, h₀₁, h₁₁⟩ := (transpose_mul_self_eq_smul_one_iff_fin_two _).1 hu
      -- `(ε det g)² = det g ² = (a² + c²)(b² + d²) - (ab + cd)² = u²` with `ε det g, u > 0`
      have hsq : (ε * (g 0 0 * g 1 1 - g 0 1 * g 1 0) - u) *
          (ε * (g 0 0 * g 1 1 - g 0 1 * g 1 0) + u) = 0 := by
        linear_combination (g 0 0 * g 1 1 - g 0 1 * g 1 0) ^ 2 * hε +
          (g 0 1 * g 0 1 + g 1 1 * g 1 1) * h₀₀ + u * h₁₁ - (g 0 0 * g 0 1 + g 1 0 * g 1 1) * h₀₁
      have hdu := sub_eq_zero.1 <| (mul_eq_zero.1 hsq).resolve_right <| ne_of_gt <|
        add_pos_of_pos_of_nonneg hdet (h₀₀ ▸ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
      -- hence `(a - ε d)² + (b + ε c)² = 2u - 2ε det g = 0`
      have h₁ : (g 0 0 - ε * g 1 1) ^ 2 + (g 0 1 + ε * g 1 0) ^ 2 = 0 := by
        linear_combination h₀₀ + h₁₁ - 2 * hdu + (g 1 0 * g 1 0 + g 1 1 * g 1 1) * hε
      constructor <;> nlinarith [sq_nonneg (g 0 0 - ε * g 1 1), sq_nonneg (g 0 1 + ε * g 1 0)]
  rcases g.det_ne_zero.lt_or_gt with hneg | hpos
  · rw [gl_smul_I_eq_I_iff_of_neg hneg]
    simpa using key (-1) (by norm_num) (by linarith)
  · rw [gl_smul_I_eq_I_iff_of_pos hpos]
    simpa using key 1 (by norm_num) (by linarith)

/-- The stabilizer of `i` in `GL(2, ℝ)` is `ℝ^× · O(2)`, with `O(2)` Mathlib's
`Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem mem_stabilizer_I_iff_exists_orthogonalGroup {g : GL (Fin 2) ℝ} :
    g ∈ MulAction.stabilizer (GL (Fin 2) ℝ) UpperHalfPlane.I ↔
      ∃ r : ℝˣ, ∃ k ∈ orthogonalGroup (Fin 2) ℝ,
        (g : Matrix (Fin 2) (Fin 2) ℝ) = (r : ℝ) • k := by
  rw [stabilizer_I_eq_similitudeSubgroup,
    mem_generalLinear_similitudeSubgroup_iff_exists_orthogonalGroup]

/-- **The upper half-plane is the symmetric space of `GL(2, ℝ)`**: the orbit map `g ↦ g • i` of
`UpperHalfPlane.glAction` induces a homeomorphism `GL(2, ℝ) ⧸ ℝ^× · O(2) ≃ₜ ℍ`. It is the
orbit-stabilizer homeomorphism `TauCeti.quotientStabilizerHomeomorphOfSigmaCompact` at `i`, the
stabilizer of `i` being `ℝ^× · O(2)`. -/
def symmetricSpaceHomeomorph :
    GL (Fin 2) ℝ ⧸ (generalLinear 2).similitudeSubgroup ≃ₜ ℍ :=
  -- `GL(2, ℝ)` is σ-compact, as the matrices `Fin 2 → Fin 2 → ℝ` are
  have : SigmaCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SigmaCompactSpace (Fin 2 → Fin 2 → ℝ))
  (Subgroup.quotientHomeomorphOfEq stabilizer_I_eq_similitudeSubgroup.symm).trans
    (quotientStabilizerHomeomorphOfSigmaCompact (GL (Fin 2) ℝ) UpperHalfPlane.I)

/-- The class of `g` corresponds to `g • i`. -/
@[simp]
theorem symmetricSpaceHomeomorph_mk (g : GL (Fin 2) ℝ) :
    symmetricSpaceHomeomorph (QuotientGroup.mk g) = g • UpperHalfPlane.I := by
  have : SigmaCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SigmaCompactSpace (Fin 2 → Fin 2 → ℝ))
  rw [symmetricSpaceHomeomorph, Homeomorph.trans_apply, Subgroup.quotientHomeomorphOfEq_mk]
  exact quotientStabilizerHomeomorphOfSigmaCompact_mk _ _ g

/-- The point `z` corresponds to the class of `x + i y ↦ !![y, x; 0, 1]` at `z`. -/
@[simp]
theorem symmetricSpaceHomeomorph_symm_apply (z : ℍ) :
    symmetricSpaceHomeomorph.symm z =
      QuotientGroup.mk (UpperLowerHalfPlane.sectionGL (UpperLowerHalfPlane.ofUpperHalfPlane z)) :=
  symmetricSpaceHomeomorph.symm_apply_eq.2 <| by
    rw [symmetricSpaceHomeomorph_mk, UpperLowerHalfPlane.sectionGL_ofUpperHalfPlane_smul_I]

/-- The homeomorphism `GL(2, ℝ) ⧸ ℝ^× · O(2) ≃ₜ ℍ` is `GL(2, ℝ)`-equivariant. -/
theorem symmetricSpaceHomeomorph_smul (g : GL (Fin 2) ℝ)
    (q : GL (Fin 2) ℝ ⧸ (generalLinear 2).similitudeSubgroup) :
    symmetricSpaceHomeomorph (g • q) = g • symmetricSpaceHomeomorph q := by
  induction q using QuotientGroup.induction_on with | H h => ?_
  rw [MulAction.Quotient.smul_mk, symmetricSpaceHomeomorph_mk, symmetricSpaceHomeomorph_mk,
    smul_eq_mul, mul_smul]

end TauCeti.UpperHalfPlane
