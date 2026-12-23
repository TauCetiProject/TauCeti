/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Basic
public import TauCeti.Analysis.Matrix.Exponential.Frobenius
import TauCeti.Analysis.Matrix.GramFactorization.Uniqueness

/-!
# Frobenius displacement of the polar unitary factor

The distance to the polar unitary factor is bounded by the displacement under the
Cartan involution `g ↦ (g⁻¹)ᴴ`. A square matrix `a`, invertible or not, is brought within
`‖aᴴ a - 1‖` of the identity by a unitary matrix.

## Main results

* `Matrix.GeneralLinearGroup.frobenius_norm_sub_polarUnitary_le_norm_sub_star_inv`: the distance
  from `g` to its polar unitary factor is at most `‖g - (g⁻¹)ᴴ‖`.
* `Matrix.exists_unitary_frobenius_norm_star_mul_sub_one_le`: `‖w* a - 1‖ ≤ ‖aᴴ a - 1‖` for some
  unitary `w`.

## Attribution

The second result is adapted from https://github.com/leanprover-community/riemann-hypothesis at
commit bc0e48a9c6 (Apache 2.0), file `src/New/Appendix/DiscreteSeries/Localization.lean`,
declaration `New.DiscreteSeries.exists_unitary_mul_norm_sub_one_le`. That project descends from
grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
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

namespace Matrix

/-- For every square matrix `a` there is a unitary matrix `w` such that `w* a` is within
`‖aᴴ a - 1‖` of the identity in Frobenius norm. So a matrix that is nearly unitary is near a unitary
matrix. -/
theorem exists_unitary_frobenius_norm_star_mul_sub_one_le
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (a : Matrix n n 𝕜) :
    ∃ w : unitaryGroup n 𝕜, ‖star w.val * a - 1‖ ≤ ‖aᴴ * a - 1‖ := by
  -- `a = w z` for the positive semidefinite square root `z` of `aᴴ a`
  let z : Matrix n n 𝕜 := CFC.sqrt (aᴴ * a)
  have hz : z.PosSemidef := nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg _)
  have h_sq : z * z = aᴴ * a :=
    CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self a).nonneg
  obtain ⟨w, hw⟩ := TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul.1
    (show zᴴ * z = aᴴ * a by rw [hz.isHermitian.eq, h_sq])
  refine ⟨w, ?_⟩
  have h_star : star w.val * a = z := by
    rw [hw, ← Matrix.mul_assoc, Unitary.star_mul_self_of_mem w.property, Matrix.one_mul]
  rw [h_star, ← h_sq]
  exact hz.frobenius_norm_sub_one_le_norm_mul_self_sub_one

end Matrix
