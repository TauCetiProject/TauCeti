/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Polar
public import TauCeti.Analysis.Matrix.Exponential.Frobenius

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

namespace Matrix.unitaryGroupOf

/-- For `J² = 1`, the Frobenius distance from a `J`-isometry to its polar unitary factor
is at most `‖g - J * g * J‖`. No smallness assumption on `g` is required. -/
theorem frobenius_norm_sub_polarUnitary_le
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {J : Matrix n n 𝕜} (g : unitaryGroupOf J) (hJ : J * J = 1) :
    ‖((g : GL n 𝕜) : Matrix n n 𝕜) - ((g : GL n 𝕜).polarUnitary : Matrix n n 𝕜)‖ ≤
      ‖((g : GL n 𝕜) : Matrix n n 𝕜) - J * ((g : GL n 𝕜) : Matrix n n 𝕜) * J‖ := by
  let p := (cartanHomeomorph hJ).symm g
  let u : unitaryGroup n 𝕜 := p.1.val
  let X : Matrix n n 𝕜 := p.2.val.val
  have hg : ((g : GL n 𝕜) : Matrix n n 𝕜) = (u : Matrix n n 𝕜) * exp X := by
    simpa only [p, Homeomorph.apply_symm_apply] using val_cartanHomeomorph_apply hJ p
  have hu : u = (g : GL n 𝕜).polarUnitary := coe_cartanHomeomorph_symm_apply_fst hJ g
  have hpres : star (u : Matrix n n 𝕜) * J * u = J := by
    simpa only [Unitary.val_toUnits_apply] using mem_unitaryGroupOf_iff.mp p.1.property
  have huJ : J * (u : Matrix n n 𝕜) = (u : Matrix n n 𝕜) * J := by
    simpa only [← Matrix.mul_assoc, Unitary.mul_star_self_of_mem u.property, Matrix.one_mul]
      using congrArg ((u : Matrix n n 𝕜) * ·) hpres
  have hanti : SemiconjBy J X (-X) := by
    rw [SemiconjBy, neg_mul, ← add_eq_zero_iff_eq_neg]
    exact p.2.property
  have hflip : J * exp X * J = exp (-X) := by
    have he : J * exp X = exp (-X) * J := hanti.exp_right
    rw [he, Matrix.mul_assoc, hJ, Matrix.mul_one]
  have hnorm (A : Matrix n n 𝕜) : ‖(u : Matrix n n 𝕜) * A‖ = ‖A‖ := by
    have hsq := UnitaryGroup.frobenius_real_inner_mul_left u A A
    simp only [real_inner_self_eq_norm_sq] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hX : X.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr p.2.val.property
  have hsub : (u : Matrix n n 𝕜) * exp X - u = u.val * (exp X - 1) := by
    simp only [Matrix.mul_sub, Matrix.mul_one]
  rw [← hu, hg, hsub, hnorm]
  have hcross : J * ((u : Matrix n n 𝕜) * exp X) * J = (u : Matrix n n 𝕜) * exp (-X) := by
    calc
      _ = (J * (u : Matrix n n 𝕜)) * exp X * J := by simp only [Matrix.mul_assoc]
      _ = (u : Matrix n n 𝕜) * (J * exp X * J) := by rw [huJ]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hflip]
  rw [hcross, ← Matrix.mul_sub, hnorm]
  exact hX.frobenius_norm_exp_sub_one_le_norm_exp_sub_exp_neg

/-- For a diagonal sign form, only entries between the opposite sign spaces contribute to the
bound on the Frobenius distance to the polar unitary factor. -/
theorem frobenius_norm_sub_polarUnitary_le_of_sign
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {ε : n → ℤˣ}
    (g : unitaryGroupOf (diagonal fun i ↦ ((ε i : ℤ) : 𝕜))) :
    let G := ((g : GL n 𝕜) : Matrix n n 𝕜)
    ‖G - ((g : GL n 𝕜).polarUnitary : Matrix n n 𝕜)‖ ≤
      2 * ‖(of fun i j ↦ if ε i = ε j then 0 else G i j : Matrix n n 𝕜)‖ := by
  intro G
  let J := diagonal fun i ↦ ((ε i : ℤ) : 𝕜)
  have hJ : J * J = 1 := by
    simp only [J, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  have hmask : G - J * G * J =
      (2 : ℝ) • (of fun i j ↦ if ε i = ε j then 0 else G i j : Matrix n n 𝕜) := by
    ext i j
    simp only [J, Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, of_apply]
    rcases Int.units_eq_one_or (ε i) with hi | hi <;>
      rcases Int.units_eq_one_or (ε j) with hj | hj <;>
      simp [hi, hj, two_smul, sub_neg_eq_add]
  calc
    _ ≤ ‖G - J * G * J‖ := frobenius_norm_sub_polarUnitary_le g hJ
    _ = _ := by rw [hmask, norm_smul, Real.norm_of_nonneg (by norm_num)]

end Matrix.unitaryGroupOf
