/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Basic
public import TauCeti.Analysis.Matrix.Exponential.Frobenius

/-!
# Frobenius displacement of the polar unitary factor

The distance to the polar unitary factor is bounded by the displacement under the
Cartan involution `g ↦ (g⁻¹)ᴴ`.
-/

public section

open NormedSpace
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace Matrix.GeneralLinearGroup

/-- The Frobenius distance from an invertible matrix to its polar unitary factor is at most
its distance to the conjugate transpose of its inverse. -/
theorem frobenius_norm_sub_polarUnitary_le_norm_sub_star_inv
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (g : GL n 𝕜) :
    ‖(g : Matrix n n 𝕜) - (g.polarUnitary : Matrix n n 𝕜)‖ ≤
      ‖(g : Matrix n n 𝕜) - star (↑g⁻¹ : Matrix n n 𝕜)‖ := by
  let p := (cartanHomeomorph n 𝕜).symm g
  let u : unitaryGroup n 𝕜 := p.1
  let X : Matrix n n 𝕜 := p.2
  have hg : (g : Matrix n n 𝕜) = u.val * exp X := by
    simpa only [p, Homeomorph.apply_symm_apply] using val_cartanHomeomorph_apply p
  have hu : u = g.polarUnitary := cartanHomeomorph_symm_apply_fst g
  have hs : star X = X := p.2.property
  have hX : X.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr p.2.property
  have hi : star (↑g⁻¹ : Matrix n n 𝕜) = u.val * exp (-X) := by
    rw [← Units.coe_star_inv]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [Units.coe_star, hg, star_mul, star_exp, hs, Matrix.mul_assoc,
      ← Matrix.mul_assoc (star u.val), Unitary.star_mul_self_of_mem u.property, Matrix.one_mul,
      ← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right, add_neg_cancel, exp_zero]
  have hsub : u.val * exp X - u.val = u.val * (exp X - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one]
  rw [← hu, hi, hg, hsub, ← Matrix.mul_sub,
    UnitaryGroup.frobenius_norm_mul_left, UnitaryGroup.frobenius_norm_mul_left]
  exact hX.frobenius_norm_exp_sub_one_le_norm_exp_sub_exp_neg

end Matrix.GeneralLinearGroup
