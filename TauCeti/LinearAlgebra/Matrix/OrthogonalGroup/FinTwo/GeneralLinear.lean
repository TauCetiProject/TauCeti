/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.FinTwo.Circle
public import TauCeti.RepresentationTheory.ClassicalGroups.Orthogonal
import TauCeti.Topology.Algebra.Matrix.OrthogonalGroup.GeneralLinearGroup

/-!
# The rotations in `GL₂(ℝ)`

The rotations form a compact subgroup `SO(2)` of `GL₂(ℝ)`. Every element of `GL₂(ℝ)` is a product
`n(x) diag(t₀, t₁) k` with `n(x) = !![1, x; 0, 1]` and a rotation `k`. In contrast to the Iwasawa
decomposition with the full orthogonal group and a positive diagonal factor
(`TauCeti.iwasawaHomeomorph`), the diagonal factor is arbitrary here, and the factors are not
unique.

## Main definitions

* `TauCeti.GL2.rotationSubgroup`: the group `SO(2)` of rotations in `GL₂(ℝ)`.

## Main results

* `TauCeti.GL2.exists_eq_upperRightHom_mul_diagonal_mul_rotation`: the Iwasawa decomposition.
-/

public section

open Matrix
open Matrix.GeneralLinearGroup (upperRightHom)

namespace TauCeti.GL2

/-- The subgroup `SO(2)` of `GL₂(ℝ)`: the image of the circle under `TauCeti.circleRotation`. -/
noncomputable def rotationSubgroup : Subgroup (GL (Fin 2) ℝ) :=
  ((orthogonalGroupToGL ℝ 2).comp circleRotation).range

theorem mem_rotationSubgroup {g : GL (Fin 2) ℝ} :
    g ∈ rotationSubgroup ↔ ∃ z : Circle, orthogonalGroupToGL ℝ 2 (circleRotation z) = g := .rfl

instance : CompactSpace rotationSubgroup :=
  isCompact_iff_compactSpace.1 <| by
    rw [rotationSubgroup, MonoidHom.coe_range]
    exact isCompact_range ((continuous_orthogonalGroupToGL ℝ 2).comp continuous_circleRotation)

/-- **The Iwasawa decomposition of `GL₂(ℝ)`**, with an arbitrary diagonal factor and a rotation:
`g = n(x) diag(t₀, t₁) k`. -/
theorem exists_eq_upperRightHom_mul_diagonal_mul_rotation (g : GL (Fin 2) ℝ) :
    ∃ (x : ℝ) (t : Fin 2 → ℝˣ) (k : rotationSubgroup),
      g = upperRightHom x * GeneralLinearGroup.diagonal t * k := by
  -- Rotate the lower row `(c, d)` of `g` to `(0, r)`.
  let z : ℂ := ⟨g 1 1, -g 1 0⟩
  let w : Circle := Circle.exp z.arg
  have hw : (‖z‖ : ℂ) * w = z := by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hr : ‖z‖ * (w : ℂ).re = g 1 1 := by simpa using congrArg Complex.re hw
  have hi : -(‖z‖ * (w : ℂ).im) = g 1 0 := by
    rw [neg_eq_iff_eq_neg]
    simpa using congrArg Complex.im hw
  let k : rotationSubgroup := ⟨_, w, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin 2) ℝ, u = g * (k : GL (Fin 2) ℝ)⁻¹ := ⟨_, rfl⟩
  have h10 : u 1 0 = 0 := by
    simp only [hu, k, MonoidHom.comp_apply, ← map_inv, Units.val_mul, orthogonalGroupToGL_coe,
      coe_circleRotation, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val_zero,
      cons_val_one, Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, ← hr, ← hi]
    ring
  have h00 := GeneralLinearGroup.a_ne_zero_of_c_eq_zero h10
  have h11 := GeneralLinearGroup.d_ne_zero_of_c_eq_zero h10
  refine ⟨u 0 1 / u 1 1, ![Units.mk0 _ h00, Units.mk0 _ h11], k, ?_⟩
  rw [← mul_inv_eq_iff_eq_mul, ← hu]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperRightHom, h10, h11]

end TauCeti.GL2
