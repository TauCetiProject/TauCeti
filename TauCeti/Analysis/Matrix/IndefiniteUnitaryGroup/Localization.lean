/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
public import TauCeti.Analysis.Matrix.Polar.Frobenius
import TauCeti.Algebra.Ring.Int.Units

/-!
# Frobenius distance to the compact part of an indefinite unitary group

For a matrix preserving an involution `J`, its Frobenius distance to its polar unitary
factor is bounded by the norm of `g - J g J`. For a diagonal sign matrix, this is twice the
norm of the entries crossing the two sign spaces. Thus a small crossing block allows one to
move a group element close to the identity by a compact factor.

This supplies the polar-decomposition estimate in the localization argument of
`New.DiscreteSeries.IsLaplaceDatum.exists_laplaceIntegrand_eq_and_norm_subOnePair_le` in
`grh/src/New/Appendix/DiscreteSeries/Localization.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (revision `72fead1`).
-/

public section

open NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

/-- Retain the entries of a matrix between opposite sign spaces and zero the others. -/
def signNoncompactPart {n R : Type*} [Zero R] (G : Matrix n n R) (ε : n → ℤˣ) : Matrix n n R :=
  of fun i j ↦ if ε i = ε j then 0 else G i j

/-- The entries of the sign noncompact part are the opposite-sign entries of the matrix. -/
@[simp]
theorem signNoncompactPart_apply {n R : Type*} [Zero R] (G : Matrix n n R) (ε : n → ℤˣ)
    (i j : n) : G.signNoncompactPart ε i j = if ε i = ε j then 0 else G i j := by
  simp [signNoncompactPart]

end Matrix

namespace TauCeti.Matrix.unitaryGroupOf

open _root_.Matrix

/-- For `J² = 1`, the Frobenius distance from a `J`-isometry to its polar unitary factor
is at most `‖g - J * g * J‖`. No smallness assumption on `g` is required. -/
theorem frobenius_norm_sub_polarUnitary_le
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {J : Matrix n n 𝕜} (g : _root_.Matrix.unitaryGroupOf J) (hJ : J * J = 1) :
    ‖((g : GL n 𝕜) : Matrix n n 𝕜) - ((g : GL n 𝕜).polarUnitary : Matrix n n 𝕜)‖ ≤
      ‖((g : GL n 𝕜) : Matrix n n 𝕜) - J * ((g : GL n 𝕜) : Matrix n n 𝕜) * J‖ := by
  have hi : star (↑((g : GL n 𝕜)⁻¹) : Matrix n n 𝕜) = J * ((g : GL n 𝕜) : Matrix n n 𝕜) * J := by
    rw [← Units.coe_star_inv]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [Units.coe_star, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mem_unitaryGroupOf_iff.mp g.property, hJ]
  rw [← hi]
  exact (g : GL n 𝕜).frobenius_norm_sub_polarUnitary_le_norm_sub_star_inv

/-- For a diagonal sign form, only entries between the opposite sign spaces contribute to the
bound on the Frobenius distance to the polar unitary factor. -/
theorem frobenius_norm_sub_polarUnitary_le_of_sign
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {ε : n → ℤˣ}
    (g : _root_.Matrix.unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : 𝕜))) :
    let G := ((g : GL n 𝕜) : Matrix n n 𝕜)
    ‖G - ((g : GL n 𝕜).polarUnitary : Matrix n n 𝕜)‖ ≤
      2 * ‖G.signNoncompactPart ε‖ := by
  intro G
  let J := diagonal fun i ↦ ((ε i : ℤ) : 𝕜)
  have hJ : J * J = 1 := by
    simp only [J, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact Int.cast_units_mul_self (ε i)
  have hmask : G - J * G * J = (2 : ℝ) • G.signNoncompactPart ε := by
    ext i j
    simp only [J, Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply,
      signNoncompactPart_apply]
    rw [mul_right_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_eq_ite]
    by_cases h : ε i = ε j <;> simp [h, two_smul, sub_neg_eq_add]
  calc
    _ ≤ ‖G - J * G * J‖ := frobenius_norm_sub_polarUnitary_le g hJ
    _ = _ := by rw [hmask, norm_smul, Real.norm_of_nonneg (by norm_num)]

end TauCeti.Matrix.unitaryGroupOf
