/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Moduli
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.SemidirectProduct

/-!
# Checks for the complex uniformisation: normalizations and automorphisms

The lattice invariants of `Λ_z = ℤ z + ℤ` are `g₂(Λ_z) = (4 π⁴ / 3) E₄(z)` and
`g₃(Λ_z) = (8 π⁶ / 27) E₆(z)` (`UpperHalfPlane.g₂_periodPair`, `UpperHalfPlane.g₃_periodPair`), and
for `N ≥ 1`, `z ↦ (E_z, 1 / N)` identifies `Γ₁(N) \ ℍ` with the isomorphism classes of pairs
`(E, P)` of a complex elliptic curve and a point of exact order `N`
(`TauCeti.gamma1QuotientEquivExactOrder`). These checks evaluate both at the places where a wrong
constant or convention would show. The theta function of the Tate curve is checked against the
calibration of the Weil pairing at `N = 3` in
`TauCeti/Examples/AlgebraicGeometry/EllipticCurve/TateCurve/Theta.lean`.

The checks that hold at every `z` belong to the library. The model of `E_z` adapted to `du` has
`c₄ = 16 π⁴ E₄(z)`, and the model adapted to `2 π i du` has `c₄ = E₄(z)` and discriminant `Δ(z)`,
with no powers of `π` (`UpperHalfPlane.weierstrassCurve_c₄_periodPair`,
`UpperHalfPlane.weierstrassCurve_c₄_two_pi_I_smul_periodPair`,
`UpperHalfPlane.weierstrassCurve_Δ_two_pi_I_smul_periodPair`). The constants `2 ζ(2m)` give
`1728 g₂³ / (g₂³ - 27 g₃²) = E₄³ / Δ = j` (`UpperHalfPlane.weierstrassCurve_j_periodPair`). The
automorphism `-1` of `E_z` fixes `1 / N` exactly for `N ≤ 2`
(`UpperHalfPlane.neg_weierstrassPoint_inv_natCast_eq_iff`). For `N ≥ 1` this matches `-I ∈ Γ₁(N)`,
which holds exactly when `N ∣ 2` (`CongruenceSubgroup.neg_one_mem_Gamma1_iff`).

## Main results

* **Without the constants `2 ζ(2m)` there is no pole** (`tendsto_unnormalized_j_atImInfty`). With
  `g₂ = 60 E₄` and `g₃ = 140 E₆`, `1728 g₂³ / (g₂³ - 27 g₃²)` tends to
  `1728 · 216000 / (216000 - 529200)` at the cusp, while `j` has a simple pole there
  (`TauCeti.ModularForm.orderTop_laurentQExpansion_j`).
* **An automorphism of order `3` at `N = 3`** (`coe_z₀`, `coe_γ₀`, `γ₀_mem_Gamma1`,
  `denom_γ₀_z₀`, `γ₀_smul_z₀`, `smul_pointedWeierstrassCurve_z₀`, `orderOf_variableChange_inv_ρ`).
  The point `z₀ = 1 / 2 + i √3 / 6 = (ρ + 2) / 3` is fixed by `γ₀ = (1, -1; 3, -2) ∈ Γ₁(3)`, with
  `3 z₀ - 2 = ρ`. So the change of variables `u = ρ⁻¹`, of order `3`, is an automorphism of
  `(E_{z₀}, 1 / 3)`, and the threshold `N ≥ 4` for pairs `(E, P)` with `P` of exact order `N` to
  have no automorphism besides the identity is sharp.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Theorem 1.5.1.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.3 and §VI.5.
-/

public section

open Complex UpperHalfPlane ModularForm CongruenceSubgroup WeierstrassCurve Filter Topology

open scoped Real MatrixGroups

namespace TauCeti.Examples.ComplexUniformization

/-! ### Without the constants `2 ζ(2m)` there is no pole -/

/-- **Without the constants `2 ζ(2m)` there is no pole**: with `g₂ = 60 E₄` and `g₃ = 140 E₆`,
`1728 g₂³ / (g₂³ - 27 g₃²)` tends to `1728 · 216000 / (216000 - 529200)` at the cusp. The correct
constants give `j = E₄³ / Δ` (`UpperHalfPlane.weierstrassCurve_j_periodPair`), whose Laurent
expansion starts in degree `-1` (`TauCeti.ModularForm.orderTop_laurentQExpansion_j`). -/
theorem tendsto_unnormalized_j_atImInfty :
    Tendsto (fun z : ℍ ↦
        1728 * (60 * E₄ z) ^ 3 / ((60 * E₄ z) ^ 3 - 27 * (140 * E₆ z) ^ 2)) atImInfty
      (𝓝 (1728 * 216000 / (216000 - 529200))) := by
  have h4 : Tendsto (fun z : ℍ ↦ 60 * E₄ z) atImInfty (𝓝 60) := by
    simpa using (EisensteinSeries.tendsto_E_atImInfty (k := 4)).const_mul (60 : ℂ)
  have h6 : Tendsto (fun z : ℍ ↦ 140 * E₆ z) atImInfty (𝓝 140) := by
    simpa using (EisensteinSeries.tendsto_E_atImInfty (k := 6)).const_mul (140 : ℂ)
  have e : (1728 : ℂ) * 60 ^ 3 / (60 ^ 3 - 27 * 140 ^ 2) = 1728 * 216000 / (216000 - 529200) := by
    norm_num
  rw [← e]
  exact ((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub ((h6.pow 2).const_mul 27)) (by norm_num)

/-! ### An automorphism of order `3` at `N = 3` -/

/-- The point `z₀ = 1 / 2 + i √3 / 6` of the upper half-plane. -/
noncomputable def z₀ : ℍ := ⟨1 / 2 + √3 / 6 * I, by simp⟩

/-- The matrix `γ₀ = (1, -1; 3, -2)` of `SL(2, ℤ)`. -/
def γ₀ : SL(2, ℤ) := ⟨!![1, -1; 3, -2], by norm_num [Matrix.det_fin_two_of]⟩

/-- `z₀ = (ρ + 2) / 3`, as `ρ = -1 / 2 + i √3 / 2`. -/
theorem coe_z₀ : (z₀ : ℂ) = (ρ + 2) / 3 := by
  norm_num [Complex.ext_iff, z₀, ρ, div_div]

/-- The entries of `γ₀`. -/
theorem coe_γ₀ : (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -1; 3, -2] :=
  (rfl)

/-- `γ₀ = (1, -1; 3, -2)` lies in `Γ₁(3)`. -/
theorem γ₀_mem_Gamma1 : γ₀ ∈ Gamma1 3 := by
  rw [Gamma1_mem]
  decide

/-- **The automorphy factor of `γ₀` at `z₀` is `ρ`**: `3 z₀ - 2 = ρ`. -/
theorem denom_γ₀_z₀ : denom γ₀ z₀ = ρ := by
  have h₁₀ : (γ₀ 1 0 : ℂ) = 3 := by simp [coe_γ₀]
  have h₁₁ : (γ₀ 1 1 : ℂ) = -2 := by simp [coe_γ₀]
  rw [ModularGroup.denom_apply, h₁₀, h₁₁, coe_z₀]
  ring

/-- **`z₀` is the fixed point of `γ₀`**: `γ₀ z₀ = (z₀ - 1) / ρ`, and `z₀ - 1 = ρ z₀` because
`3 z₀ = ρ + 2` and `ρ² + ρ + 1 = 0`. -/
theorem γ₀_smul_z₀ : γ₀ • z₀ = z₀ := by
  have hnum : (algebraMap ℤ ℝ (γ₀ 0 0) : ℂ) * z₀ + (algebraMap ℤ ℝ (γ₀ 0 1) : ℂ) = z₀ - 1 := by
    simp [coe_γ₀, sub_eq_add_neg]
  have hden : (algebraMap ℤ ℝ (γ₀ 1 0) : ℂ) * z₀ + (algebraMap ℤ ℝ (γ₀ 1 1) : ℂ) = ρ := by
    simpa [ModularGroup.denom_apply] using denom_γ₀_z₀
  ext1
  rw [coe_specialLinearGroup_apply, hnum, hden, div_eq_iff (ne_zero ρ), coe_z₀]
  linear_combination (-1 / 3 : ℂ) * ρ_sq

/-- **`(E_{z₀}, 1 / 3)` has the automorphism `u = ρ⁻¹`.** Since `γ₀ ∈ Γ₁(3)` fixes `z₀` with
automorphy factor `ρ`, the change of variables `u = ρ⁻¹`, multiplication by `ρ⁻¹` on
`ℂ / Λ_{z₀}`, carries `(E_{z₀}, 1 / 3)` to itself
(`UpperHalfPlane.smul_pointedWeierstrassCurve_of_mem_Gamma1`). -/
theorem smul_pointedWeierstrassCurve_z₀ :
    (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        z₀.pointedWeierstrassCurve 3 = z₀.pointedWeierstrassCurve 3 := by
  have hC : (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) =
      ⟨(Units.mk0 _ (denom_ne_zero γ₀ z₀))⁻¹, 0, 0, 0⟩ :=
    congrArg (fun u : ℂˣ ↦ (⟨u⁻¹, 0, 0, 0⟩ : VariableChange ℂ)) (Units.ext denom_γ₀_z₀.symm)
  rw [hC, smul_pointedWeierstrassCurve_of_mem_Gamma1 γ₀_mem_Gamma1, γ₀_smul_z₀]

/-- **The automorphism `u = ρ⁻¹` has order `3`**: the changes of variables `(u, 0, 0, 0)` form a
copy of `ℂˣ` (`WeierstrassCurve.VariableChange.scaling`), in which `ρ` has order `3`, since
`ρ³ = 1` and `ρ ≠ 1`. -/
theorem orderOf_variableChange_inv_ρ :
    orderOf (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) = 3 := by
  have hρ3 : (ρ : ℂ) ^ 3 = 1 := by linear_combination ((ρ : ℂ) - 1) * ρ_sq
  have hρ1 : (ρ : ℂ) ≠ 1 := fun h ↦ ρ.im_pos.ne' (by rw [← coe_im, h, one_im])
  rw [← VariableChange.scaling_apply, orderOf_injective _
      (Function.LeftInverse.injective (g := VariableChange.scalingHom ℂ) fun _ ↦ by simp),
    orderOf_inv, ← orderOf_units, Units.val_mk0]
  exact orderOf_eq_prime hρ3 hρ1

end TauCeti.Examples.ComplexUniformization
