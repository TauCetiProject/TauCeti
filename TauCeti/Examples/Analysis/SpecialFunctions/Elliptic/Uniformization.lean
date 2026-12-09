/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Theta.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Moduli
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion

/-!
# Checks for the complex uniformisation: normalizations, automorphisms and theta

The lattice invariants of `Λ_z = ℤ z + ℤ` are `g₂(Λ_z) = (4 π⁴ / 3) E₄(z)` and
`g₃(Λ_z) = (8 π⁶ / 27) E₆(z)` (`UpperHalfPlane.g₂_periodPair`, `UpperHalfPlane.g₃_periodPair`), and
`z ↦ (E_z, 1 / N)` identifies `Γ₁(N) \ ℍ` with the pairs `(E, P)` of a complex elliptic curve and a
point of exact order `N` (`TauCeti.gamma1QuotientEquivExactOrder`). These checks evaluate both at
the places where a wrong constant or convention would show, and test the theta function of the
Tate curve against the calibration of the Weil pairing at `N = 3`.

The checks that hold at every `z` belong to the library. The model of `E_z` adapted to `du` has
`c₄ = 16 π⁴ E₄(z)`, and the model adapted to `2 π i du` has `c₄ = E₄(z)` and discriminant `Δ(z)`,
with no powers of `π` (`UpperHalfPlane.weierstrassCurve_c₄_periodPair`,
`UpperHalfPlane.weierstrassCurve_c₄_two_pi_I_smul_periodPair`,
`UpperHalfPlane.weierstrassCurve_Δ_two_pi_I_smul_periodPair`). The constants `2 ζ(2m)` give
`1728 g₂³ / (g₂³ - 27 g₃²) = E₄³ / Δ = j` (`UpperHalfPlane.weierstrassCurve_j_periodPair`). The
automorphism `-1` of `E_z` fixes `1 / N` exactly for `N ≤ 2`
(`UpperHalfPlane.neg_weierstrassPoint_one_div_eq_iff`), matching `-I ∈ Γ₁(N)`, which for `N ≥ 1`
holds exactly when `N ∣ 2` (`CongruenceSubgroup.neg_one_mem_Gamma1_iff`).

## Main results

* **Without the constants `2 ζ(2m)` there is no pole** (`tendsto_unnormalized_j_atImInfty`). With
  `g₂ = 60 E₄` and `g₃ = 140 E₆`, `1728 g₂³ / (g₂³ - 27 g₃²)` tends to
  `1728 · 216000 / (216000 - 529200)` at the cusp, while `j` has a simple pole there
  (`TauCeti.ModularForm.orderTop_laurentQExpansion_j`).
* **An automorphism of order `3` at `N = 3`** (`γ₀_mem_Gamma1`, `denom_γ₀_z₀`, `γ₀_smul_z₀`,
  `smul_pointedWeierstrassCurve_z₀`, `orderOf_variableChange_inv_ρ`). The point
  `z₀ = 1 / 2 + i √3 / 6` is fixed by `γ₀ = (1, -1; 3, -2) ∈ Γ₁(3)`, with `3 z₀ - 2 = ρ`, and
  `ρ / 3 - 1 / 3 = z₀ - 1 ∈ Λ_{z₀}`. So the change of variables `u = ρ⁻¹`, of order `3`, is an
  automorphism of `(E_{z₀}, 1 / 3)`, and the threshold `N ≥ 4` for pairs `(E, P)` with `P` of
  exact order `N` to have no automorphism besides the identity is sharp.
* **The theta calibration at `N = 3`** (`thetaRatio_q₃_mul`, `thetaRatio_q₃_pow_three_mul`,
  `thetaRatio_ζ_mul`, `thetaRatioCubeRoot_q₃_mul`, `thetaRatioCubeRoot_ζ_mul`,
  `thetaRatioCubeRoot_ζ_mul_ne`). Let `θ` be the theta function of the Tate curve `Kˣ / q^ℤ` with
  `q = q₃³` (`TauCeti.tateTheta`) and `ζ` a cube root of unity. The function
  `g_T(t) = θ(t³ / ζ) / θ(t³)` of the point `T = ζ` satisfies `g_T(q₃ t) = ζ g_T(t)`, and so
  `g_T(q t) = g_T(t)`. Exchanging the two points, the function `g_S(t) = t⁻¹ θ(t³ / q₃) / θ(t³)`
  of the point `S = q₃` satisfies `g_S(ζ t) = ζ⁻¹ g_S(t)`, and for `ζ ≠ 1` this is not `ζ g_S(t)`
  wherever `g_S(t) ≠ 0`. For `S = T` the factor is `1`: `g_T(ζ t) = g_T(t)` and
  `g_S(q₃ t) = g_S(t)`.

## References

* [F. Diamond and J. Shurman, *A first course in modular forms*][diamondshurman2005],
  Theorem 1.5.1.
* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Graduate Texts in Mathematics
  106, Springer, 2009, §VI.3 and §VI.5.
* J. Tate, *A review of non-Archimedean elliptic functions*, in *Elliptic curves, modular forms,
  & Fermat's last theorem* (Hong Kong, 1993), International Press (1995), 162–184.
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
  have h4 := (EisensteinSeries.tendsto_E_atImInfty (k := 4)).const_mul (60 : ℂ)
  have h6 := (EisensteinSeries.tendsto_E_atImInfty (k := 6)).const_mul (140 : ℂ)
  convert ((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub ((h6.pow 2).const_mul 27))
    (by norm_num) using 2
  norm_num

/-! ### An automorphism of order `3` at `N = 3` -/

/-- The point `z₀ = 1 / 2 + i √3 / 6` of the upper half-plane. -/
noncomputable def z₀ : ℍ := ⟨1 / 2 + √3 / 6 * I, by simp⟩

/-- The matrix `γ₀ = (1, -1; 3, -2)` of `SL(2, ℤ)`. -/
def γ₀ : SL(2, ℤ) := ⟨!![1, -1; 3, -2], by norm_num [Matrix.det_fin_two_of]⟩

/-- `z₀ = (ρ + 2) / 3`, as `ρ = -1 / 2 + i √3 / 2`. -/
private theorem coe_z₀ : (z₀ : ℂ) = (ρ + 2) / 3 := by
  apply Complex.ext <;> simp [z₀, ρ] <;> ring

/-- `γ₀ = (1, -1; 3, -2)` lies in `Γ₁(3)`. -/
theorem γ₀_mem_Gamma1 : γ₀ ∈ Gamma1 3 := by
  rw [Gamma1_mem]
  decide

/-- **The automorphy factor of `γ₀` at `z₀` is `ρ`**: `3 z₀ - 2 = ρ`. -/
theorem denom_γ₀_z₀ : denom γ₀ z₀ = ρ := by
  rw [ModularGroup.denom_apply, coe_z₀]
  simp [γ₀]
  ring

/-- **`z₀` is the fixed point of `γ₀`**: `γ₀ z₀ = (z₀ - 1) / ρ`, and `z₀ - 1 = ρ z₀` because
`3 z₀ = ρ + 2` and `ρ² + ρ + 1 = 0`. -/
theorem γ₀_smul_z₀ : γ₀ • z₀ = z₀ := by
  ext1
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast]
  rw [← ModularGroup.denom_apply, denom_γ₀_z₀, div_eq_iff (ne_zero ρ), coe_z₀]
  simp [γ₀]
  linear_combination (-1 / 3 : ℂ) * ρ_sq

/-- **`(E_{z₀}, 1 / 3)` has the automorphism `u = ρ⁻¹`.** Since `γ₀ ∈ Γ₁(3)` fixes `z₀` with
automorphy factor `ρ`, the change of variables `u = ρ⁻¹`, multiplication by `ρ⁻¹` on
`ℂ / Λ_{z₀}`, carries `(E_{z₀}, ρ / 3)` to `(E_{z₀}, 1 / 3)`
(`UpperHalfPlane.smul_mk_weierstrassPoint_denom_div`); and `ρ / 3 ≡ 1 / 3` modulo `Λ_{z₀}`, since
`(ρ - 1) / 3 = z₀ - 1`. -/
theorem smul_pointedWeierstrassCurve_z₀ :
    (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        z₀.pointedWeierstrassCurve 3 = z₀.pointedWeierstrassCurve 3 := by
  have h := smul_mk_weierstrassPoint_denom_div 3 γ₀ z₀
  rw [γ₀_smul_z₀] at h
  have hC : (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) =
      ⟨(Units.mk0 _ (denom_ne_zero γ₀ z₀))⁻¹, 0, 0, 0⟩ := by
    congr 2
    exact Units.ext denom_γ₀_z₀.symm
  have hP : z₀.pointedWeierstrassCurve 3 =
      ⟨z₀.periodPair.weierstrassCurve,
        z₀.periodPair.weierstrassPoint (denom γ₀ z₀ / (3 : ℕ))⟩ := by
    rw [pointedWeierstrassCurve_def, denom_γ₀_z₀]
    congr 1
    rw [PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff]
    refine PeriodPair.mem_lattice.mpr ⟨-1, 1, ?_⟩
    simp only [periodPair_ω₁, periodPair_ω₂, coe_z₀]
    push_cast
    ring
  conv_lhs => rw [hC, hP]
  exact h

/-- **The automorphism `u = ρ⁻¹` has order `3`**, since `ρ³ = 1` and `ρ ≠ 1`. -/
theorem orderOf_variableChange_inv_ρ :
    orderOf (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) = 3 := by
  have hρ3 : (ρ : ℂ) ^ 3 = 1 := by linear_combination ((ρ : ℂ) - 1) * ρ_sq
  refine orderOf_eq_prime ?_ fun h ↦ ?_
  · rw [pow_three]
    ext
    · simp only [VariableChange.mul_def, VariableChange.one_def, Units.val_mul, Units.val_one,
        Units.val_inv_eq_inv_val, Units.val_mk0]
      field_simp
      linear_combination -hρ3
    all_goals simp [VariableChange.mul_def, VariableChange.one_def]
  · have hu := congrArg (fun C : VariableChange ℂ ↦ (C.u : ℂ)) h
    simp only [VariableChange.one_def, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one,
      inv_eq_one] at hu
    exact ρ.im_pos.ne' (by rw [← coe_im, hu, one_im])

/-! ### The theta calibration at `N = 3` -/

section Theta

variable {K : Type*} [NormedField K]

/-- The function `g_T(t) = θ(t³ / ζ) / θ(t³)` of the theta calibration at `N = 3`, for the point
`T = ζ` of the Tate curve `Kˣ / q^ℤ` with `q = q₃³`, whose theta function is `θ`
(`TauCeti.tateTheta`). As a quotient in `K`, it is `0` where `θ(t³) = 0`. -/
noncomputable def thetaRatio (q₃ ζ t : Kˣ) : K :=
  tateTheta (q₃ ^ 3) (t ^ 3 * ζ⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3)

/-- The function `g_S(t) = t⁻¹ θ(t³ / q₃) / θ(t³)` of the theta calibration at `N = 3`, for the
point `S = q₃ = q^(1/3)` of the Tate curve `Kˣ / q^ℤ` with `q = q₃³`. As a quotient in `K`, it is
`0` where `θ(t³) = 0`. -/
noncomputable def thetaRatioCubeRoot (q₃ t : Kˣ) : K :=
  (t : K)⁻¹ * (tateTheta (q₃ ^ 3) (t ^ 3 * q₃⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3))

/-- A cube root of unity of `Kˣ` is a cube root of unity of `K`. -/
private theorem val_pow_three_eq_one {ζ : Kˣ} (hζ : ζ ^ 3 = 1) : (ζ : K) ^ 3 = 1 := by
  rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]

/-- Translation by `q₃` multiplies `θ(t³ a) / θ(t³)` by `a⁻¹`: with `q = q₃³`, `(q₃ t)³ = q t³`
and `θ(q u) = -u⁻¹ θ(u)` (`TauCeti.tateTheta_self_mul`). -/
private theorem tateTheta_div_tateTheta_q₃_mul (q₃ t a : Kˣ) :
    tateTheta (q₃ ^ 3) ((q₃ * t) ^ 3 * a) / tateTheta (q₃ ^ 3) ((q₃ * t) ^ 3) =
      (a : K)⁻¹ * (tateTheta (q₃ ^ 3) (t ^ 3 * a) / tateTheta (q₃ ^ 3) (t ^ 3)) := by
  rw [mul_pow, mul_assoc, tateTheta_self_mul, tateTheta_self_mul, mul_div_mul_comm]
  congr 1
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  field_simp

/-- **The theta calibration at `N = 3`: `g_T(q₃ t) = ζ g_T(t)`.** Translation by the point
`S = q₃` multiplies `g_T(t) = θ(t³ / ζ) / θ(t³)` by `ζ`, for every unit `ζ`; where `g_T(t) ≠ 0`
this is `τ_S^* g_T / g_T = ζ`. -/
theorem thetaRatio_q₃_mul (q₃ ζ t : Kˣ) : thetaRatio q₃ ζ (q₃ * t) = ζ * thetaRatio q₃ ζ t := by
  rw [thetaRatio, thetaRatio, tateTheta_div_tateTheta_q₃_mul, Units.val_inv_eq_inv_val, inv_inv]

/-- **`g_T` is a function on the Tate curve**: for a cube root of unity `ζ`, translation by `q₃`
three times multiplies `g_T` by `ζ³ = 1`, so `g_T(q t) = g_T(t)` with `q = q₃³`. -/
theorem thetaRatio_q₃_pow_three_mul (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatio q₃ ζ (q₃ ^ 3 * t) = thetaRatio q₃ ζ t := by
  rw [pow_three, mul_assoc, mul_assoc, thetaRatio_q₃_mul, thetaRatio_q₃_mul, thetaRatio_q₃_mul]
  linear_combination thetaRatio q₃ ζ t * val_pow_three_eq_one hζ

/-- **Translation by `T = ζ` fixes `g_T`**: `g_T(ζ t) = g_T(t)`, since `(ζ t)³ = t³` for a cube
root of unity `ζ`. -/
theorem thetaRatio_ζ_mul (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatio q₃ ζ (ζ * t) = thetaRatio q₃ ζ t := by
  rw [thetaRatio, thetaRatio, mul_pow, hζ, one_mul]

/-- **Translation by `S = q₃` fixes `g_S`**: `g_S(q₃ t) = g_S(t)`, so in particular
`g_S(q t) = g_S(t)` and `g_S` is a function on the Tate curve. -/
theorem thetaRatioCubeRoot_q₃_mul (q₃ t : Kˣ) :
    thetaRatioCubeRoot q₃ (q₃ * t) = thetaRatioCubeRoot q₃ t := by
  rw [thetaRatioCubeRoot, thetaRatioCubeRoot, tateTheta_div_tateTheta_q₃_mul,
    Units.val_inv_eq_inv_val, inv_inv, Units.val_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel_left₀ q₃.ne_zero]

/-- **The exchanged theta calibration at `N = 3`: `g_S(ζ t) = ζ⁻¹ g_S(t)`.** Translation by the
point `T = ζ` multiplies `g_S(t) = t⁻¹ θ(t³ / q₃) / θ(t³)` by `ζ⁻¹`, since `(ζ t)³ = t³` for a
cube root of unity `ζ`; where `g_S(t) ≠ 0` this is `τ_T^* g_S / g_S = ζ⁻¹`. -/
theorem thetaRatioCubeRoot_ζ_mul (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatioCubeRoot q₃ (ζ * t) = (ζ : K)⁻¹ * thetaRatioCubeRoot q₃ t := by
  rw [thetaRatioCubeRoot, thetaRatioCubeRoot, mul_pow, hζ, one_mul, Units.val_mul, mul_inv,
    mul_assoc]

/-- **The exchanged value is a different one**: for a cube root of unity `ζ ≠ 1`, translation by
`T = ζ` does not multiply `g_S` by the factor `ζ` of `thetaRatio_q₃_mul`, at any `t` with
`g_S(t) ≠ 0`. Indeed `ζ⁻¹ = ζ` would give `ζ² = 1`, and then `ζ = ζ³ = 1`. -/
theorem thetaRatioCubeRoot_ζ_mul_ne (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) (hζ1 : ζ ≠ 1)
    (ht : thetaRatioCubeRoot q₃ t ≠ 0) :
    thetaRatioCubeRoot q₃ (ζ * t) ≠ ζ * thetaRatioCubeRoot q₃ t := by
  rw [thetaRatioCubeRoot_ζ_mul q₃ ζ t hζ]
  intro h
  have hinv : (ζ : K)⁻¹ = ζ := mul_right_cancel₀ ht h
  have h2 : (ζ : K) * ζ = 1 := by rw [← mul_inv_cancel₀ ζ.ne_zero, hinv]
  exact hζ1 (Units.val_eq_one.mp
    (by linear_combination val_pow_three_eq_one hζ - (ζ : K) * h2))

end Theta

end TauCeti.Examples.ComplexUniformization
