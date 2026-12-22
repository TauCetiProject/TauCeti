/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Basic
public import TauCeti.Analysis.Matrix.Exponential.Frobenius
import TauCeti.Analysis.Matrix.Polar

/-!
# Frobenius displacement of the polar unitary factor

The distance to the polar unitary factor is bounded by the displacement under the
Cartan involution `g ↦ (g⁻¹)ᴴ`, and by `‖gᴴ g - 1‖`, which measures how far `g` is from being
unitary.

## Main results

* `Matrix.GeneralLinearGroup.frobenius_norm_sub_polarUnitary_le_norm_sub_star_inv`: the bound by
  the displacement `‖g - (g⁻¹)ᴴ‖`.
* `Matrix.GeneralLinearGroup.frobenius_norm_sub_polarUnitary_le_norm_star_mul_self_sub_one`: the
  bound by `‖gᴴ g - 1‖`.
* `Matrix.exists_unitary_frobenius_norm_star_mul_sub_one_le`: if `‖aᴴ a - 1‖ < 1`, then `w* a` is
  within `‖aᴴ a - 1‖` of `1` for some unitary `w`.

## Attribution

The last two results are adapted from https://github.com/leanprover-community/riemann-hypothesis at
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

/-- The Frobenius distance from an invertible matrix `g` to its polar unitary factor is at most
`‖gᴴ g - 1‖`: a matrix that is nearly unitary is near a unitary matrix. -/
theorem frobenius_norm_sub_polarUnitary_le_norm_star_mul_self_sub_one
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] (g : GL n 𝕜) :
    ‖(g : Matrix n n 𝕜) - (g.polarUnitary : Matrix n n 𝕜)‖ ≤
      ‖star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜) - 1‖ := by
  set z := CFC.sqrt (star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜))
  have hz : z.PosSemidef := (posDef_sqrt_star_mul g).posSemidef
  have h_sq : z * z = star (g : Matrix n n 𝕜) * (g : Matrix n n 𝕜) :=
    CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg _)
  have h_sub : (g : Matrix n n 𝕜) - (g.polarUnitary : Matrix n n 𝕜) =
      (g.polarUnitary : Matrix n n 𝕜) * (z - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Units.polarUnitary_mul_sqrt_star_mul]
  rw [h_sub, UnitaryGroup.frobenius_norm_mul_left, ← h_sq]
  exact hz.frobenius_norm_sub_one_le_norm_mul_self_sub_one

end Matrix.GeneralLinearGroup

namespace Matrix

/-- A square matrix `a` with `‖aᴴ a - 1‖ < 1` is within `‖aᴴ a - 1‖` of the identity in Frobenius
norm, after multiplication by a unitary matrix. -/
theorem exists_unitary_frobenius_norm_star_mul_sub_one_le
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {a : Matrix n n 𝕜}
    (ha : ‖aᴴ * a - 1‖ < 1) :
    ∃ w : unitaryGroup n 𝕜, ‖star w.val * a - 1‖ ≤ ‖aᴴ * a - 1‖ := by
  have h_unit : IsUnit a := by
    refine isUnit_of_mul_isUnit_right (x := aᴴ) ?_
    rw [← sub_sub_cancel 1 (aᴴ * a)]
    exact isUnit_one_sub_of_norm_lt_one (by rwa [norm_sub_rev])
  obtain ⟨g, rfl⟩ : ∃ g : GL n 𝕜, g.val = a := h_unit
  -- `w` is the polar unitary factor of `a`
  let w : unitaryGroup n 𝕜 := g.polarUnitary
  have h_star : star w.val * w.val = 1 := Unitary.star_mul_self_of_mem w.property
  refine ⟨w, ?_⟩
  calc ‖star w.val * g.val - 1‖ = ‖((star w : unitaryGroup n 𝕜) : Matrix n n 𝕜) * (g - w.val)‖ := by
        rw [Unitary.coe_star, Matrix.mul_sub, h_star]
    _ = ‖g.val - w.val‖ := UnitaryGroup.frobenius_norm_mul_left _ _
    _ ≤ ‖g.valᴴ * g.val - 1‖ :=
        GeneralLinearGroup.frobenius_norm_sub_polarUnitary_le_norm_star_mul_self_sub_one g

end Matrix
