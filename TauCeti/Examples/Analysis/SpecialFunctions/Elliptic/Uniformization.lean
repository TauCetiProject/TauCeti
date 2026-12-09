/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Theta.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.Moduli
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Checks for the complex uniformisation: normalizations, automorphisms and theta

The lattice invariants of `Λ_z = ℤ z + ℤ` are `g₂(Λ_z) = (4 π⁴ / 3) E₄(z)` and
`g₃(Λ_z) = (8 π⁶ / 27) E₆(z)` (`UpperHalfPlane.g₂_periodPair`, `UpperHalfPlane.g₃_periodPair`), and
`z ↦ (E_z, 1 / N)` identifies `Γ₁(N) \ ℍ` with the pairs `(E, P)` of a complex elliptic curve and a
point of exact order `N` (`TauCeti.gamma1QuotientEquivExactOrder`). These checks evaluate both at
the places where a wrong constant or convention would show, and test the theta function of the
Tate curve against the calibration of the Weil pairing at `N = 3`.

## Main results

* **The invariants of `(E_z, du)` and `(E_z, 2 π i du)`** (`weierstrassCurve_c₄_periodPair`,
  `weierstrassCurve_c₄_two_pi_I_smul_periodPair`, `weierstrassCurve_Δ_two_pi_I_smul_periodPair`).
  The Weierstrass model of `E_z` adapted to `du` has `c₄ = 12 g₂(Λ_z) = 16 π⁴ E₄(z)`. The model
  adapted to `2 π i du` is the curve of `2 π i Λ_z`; its `c₄` is `E₄(z)` and its discriminant is
  `Δ(z)`, with no powers of `π`.
* **Without the constants `2 ζ(2m)` there is no pole** (`tendsto_unnormalized_j_atImInfty`). With
  `g₂ = 60 E₄` and `g₃ = 140 E₆`, `1728 g₂³ / (g₂³ - 27 g₃²)` tends to
  `1728 · 216000 / (216000 - 529200)` at the cusp, while `j`, which the correct constants give
  (`UpperHalfPlane.weierstrassCurve_j_periodPair`), has a simple pole there.
* **`-1` fixes `1 / N` exactly for `N ≤ 2`** (`neg_weierstrassPoint_one_div_eq_iff`), matching
  `-I ∈ Γ₁(N)` exactly for `N ≤ 2`.
* **An automorphism of order `3` at `N = 3`** (`γ₀_mem_Gamma1_and_smul_z₀`,
  `smul_pointedWeierstrassCurve_z₀`). The point `z₀ = 1 / 2 + i √3 / 6` is fixed by
  `γ₀ = (1, -1; 3, -2) ∈ Γ₁(3)`, with `3 z₀ - 2 = ρ`, and `ρ / 3 - 1 / 3 = z₀ - 1 ∈ Λ_{z₀}`. So the
  change of variables `u = ρ⁻¹` is an automorphism of order `3` of `(E_{z₀}, 1 / 3)`, and the
  threshold `N ≥ 4` for pairs `(E, P)` with `P` of exact order `N` to have no automorphism
  besides the identity is sharp.
* **The theta calibration at `N = 3`** (`thetaRatio_three`, `thetaRatioCubeRoot_three`). Let `θ`
  be the theta function of the Tate curve `Kˣ / q^ℤ` with `q = q₃³` (`TauCeti.tateTheta`) and `ζ` a
  cube root of unity. The functions `g_T(t) = θ(t³ / ζ) / θ(t³)` of the point `T = ζ` and
  `g_S(t) = t⁻¹ θ(t³ / q₃) / θ(t³)` of the point `S = q₃` are invariant under `t ↦ q t`, with
  `g_T(q₃ t) = ζ g_T(t)` and, exchanging the two points, `g_S(ζ t) = ζ⁻¹ g_S(t)`, a different
  value for `ζ ≠ 1`. For `S = T` the ratio is `1`: `g_T(ζ t) = g_T(t)` and `g_S(q₃ t) = g_S(t)`.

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

/-! ### The invariants of `(E_z, du)` and `(E_z, 2 π i du)` -/

/-- **`c₄` of `(E_z, du)` is `16 π⁴ E₄(z)`**: the Weierstrass model of `E_z` adapted to `du` has
`c₄ = 12 g₂(Λ_z)`. -/
theorem weierstrassCurve_c₄_periodPair (z : ℍ) :
    z.periodPair.weierstrassCurve.c₄ = 16 * π ^ 4 * E₄ z := by
  rw [PeriodPair.weierstrassCurve_c₄, g₂_periodPair]
  ring

/-- **`c₄` of `(E_z, 2 π i du)` is `E₄(z)`**: the model adapted to `2 π i du` is the curve of
`2 π i Λ_z`, whose `c₄` is `12 g₂(Λ_z) / (2 π i)⁴`. -/
theorem weierstrassCurve_c₄_two_pi_I_smul_periodPair (z : ℍ) :
    (Units.mk0 (2 * π * I) two_pi_I_ne_zero • z.periodPair).weierstrassCurve.c₄ = E₄ z := by
  rw [PeriodPair.weierstrassCurve_c₄, PeriodPair.g₂_smul, g₂_periodPair, Units.val_mk0,
    mul_pow, I_pow_four]
  field_simp
  ring

/-- **The discriminant of `(E_z, 2 π i du)` is `Δ(z)`**: it is `(2 π)¹² Δ(z) / (2 π i)¹²`. -/
theorem weierstrassCurve_Δ_two_pi_I_smul_periodPair (z : ℍ) :
    (Units.mk0 (2 * π * I) two_pi_I_ne_zero • z.periodPair).weierstrassCurve.Δ =
      discriminant z := by
  have h := weierstrassCurve_Δ_periodPair z
  rw [PeriodPair.weierstrassCurve_Δ] at h
  have h12 : (2 * π * I : ℂ) ^ 12 = (2 * π) ^ 12 := by
    rw [mul_pow, show (12 : ℕ) = 4 * 3 from rfl, pow_mul I, I_pow_four, one_pow, mul_one]
  rw [PeriodPair.weierstrassCurve_Δ, PeriodPair.g₂_smul, PeriodPair.g₃_smul, Units.val_mk0,
    div_pow, div_pow, ← pow_mul, ← pow_mul, h12]
  field_simp
  linear_combination h

/-! ### Without the constants `2 ζ(2m)` there is no pole -/

/-- **Without the constants `2 ζ(2m)` there is no pole**: with `g₂ = 60 E₄` and `g₃ = 140 E₆`,
`1728 g₂³ / (g₂³ - 27 g₃²)` tends to `1728 · 216000 / (216000 - 529200)` at the cusp, while the
Laurent expansion of `j = E₄³ / Δ` starts in degree `-1`. -/
theorem tendsto_unnormalized_j_atImInfty :
    Tendsto (fun z : ℍ ↦
        1728 * (60 * E₄ z) ^ 3 / ((60 * E₄ z) ^ 3 - 27 * (140 * E₆ z) ^ 2)) atImInfty
      (𝓝 (1728 * 216000 / (216000 - 529200))) ∧
    (TauCeti.UpperHalfPlane.laurentQExpansion 1 TauCeti.ModularForm.j).orderTop = -1 := by
  refine ⟨?_, TauCeti.ModularForm.orderTop_laurentQExpansion_j⟩
  have h4 := (EisensteinSeries.tendsto_E_atImInfty (k := 4)).const_mul (60 : ℂ)
  have h6 := (EisensteinSeries.tendsto_E_atImInfty (k := 6)).const_mul (140 : ℂ)
  convert ((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub ((h6.pow 2).const_mul 27))
    (by norm_num) using 2
  norm_num

/-! ### `-1` fixes `1 / N` exactly for `N ≤ 2` -/

/-- **The automorphism `-1` of `E_z` fixes `1 / N` exactly for `N ≤ 2`**: `-1 / N ≡ 1 / N` modulo
`Λ_z` means `2 / N ∈ Λ_z`. This matches `-I ∈ Γ₁(N)` exactly for `N ≤ 2`. -/
theorem neg_weierstrassPoint_one_div_eq_iff (z : ℍ) (N : ℕ) [NeZero N] :
    (-z.periodPair.weierstrassPoint (1 / N) = z.periodPair.weierstrassPoint (1 / N) ↔ N ≤ 2) ∧
      ((-1 : SL(2, ℤ)) ∈ Gamma1 N ↔ N ≤ 2) := by
  have h2 : N ∣ 2 ↔ N ≤ 2 := by
    rw [Nat.dvd_prime Nat.prime_two]
    have := NeZero.ne N
    omega
  refine ⟨?_, neg_one_mem_Gamma1_iff.trans h2⟩
  have h := z.periodPair.weierstrassPoint_div_eq_weierstrassPoint_div_iff (N := N)
    (m := 0) (n := -1) (m' := 0) (n' := 1)
  simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
    periodPair_ω₂, true_and] at h
  rw [← PeriodPair.weierstrassPoint_neg, ← neg_div, h, ← Int.cast_one, ← Int.cast_neg,
    ZMod.intCast_eq_intCast_iff_dvd_sub, sub_neg_eq_add, one_add_one_eq_two, ← h2]
  exact_mod_cast Iff.rfl

/-! ### An automorphism of order `3` at `N = 3` -/

/-- The point `z₀ = 1 / 2 + i √3 / 6` of the upper half-plane. -/
noncomputable def z₀ : ℍ := ⟨1 / 2 + √3 / 6 * I, by simp⟩

/-- The matrix `γ₀ = (1, -1; 3, -2)` of `SL(2, ℤ)`. -/
def γ₀ : SL(2, ℤ) := ⟨!![1, -1; 3, -2], by norm_num [Matrix.det_fin_two_of]⟩

/-- The defining equation of `z₀`. -/
private theorem coe_z₀ : (z₀ : ℂ) = 1 / 2 + √3 / 6 * I := rfl

/-- `ρ = -1 / 2 + i √3 / 2`. -/
private theorem coe_ρ : (ρ : ℂ) = -1 / 2 + √3 / 2 * I := by
  simp [Complex.ext_iff, ρ]

/-- **`z₀` is the fixed point of `γ₀ ∈ Γ₁(3)`**, with automorphy factor `3 z₀ - 2 = ρ`. -/
theorem γ₀_mem_Gamma1_and_smul_z₀ :
    γ₀ ∈ Gamma1 3 ∧ γ₀ • z₀ = z₀ ∧ denom γ₀ z₀ = ρ := by
  have hden : denom γ₀ z₀ = ρ := by
    rw [ModularGroup.denom_apply, coe_z₀, coe_ρ]
    simp [γ₀]
    ring
  refine ⟨?_, ?_, hden⟩
  · rw [Gamma1_mem]
    decide
  · ext1
    rw [coe_specialLinearGroup_apply]
    have hd : (3 * (2⁻¹ + √3 / 6 * I) + -2 : ℂ) = ρ := by
      rw [coe_ρ]
      ring
    simp only [γ₀, coe_z₀, algebraMap_int_eq, eq_intCast, Int.reduceNeg, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_one, Int.cast_neg, Int.cast_ofNat, ofReal_one, ofReal_neg,
      ofReal_ofNat, one_mul, one_div]
    rw [hd, div_eq_iff (ne_zero ρ), coe_ρ]
    linear_combination (-I ^ 2 / 12) * sq_ofReal_sqrt_three - (1 / 4 : ℂ) * I_sq

/-- **`(E_{z₀}, 1 / 3)` has an automorphism of order `3`.** Since `γ₀ ∈ Γ₁(3)` fixes `z₀` with
automorphy factor `ρ`, the change of variables `u = ρ⁻¹`, multiplication by `ρ⁻¹` on
`ℂ / Λ_{z₀}`, carries `(E_{z₀}, ρ / 3)` to `(E_{z₀}, 1 / 3)`
(`UpperHalfPlane.smul_mk_weierstrassPoint_denom_div`); and `ρ / 3 ≡ 1 / 3` modulo `Λ_{z₀}`, since
`(ρ - 1) / 3 = z₀ - 1`. -/
theorem smul_pointedWeierstrassCurve_z₀ :
    (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) •
        z₀.pointedWeierstrassCurve 3 = z₀.pointedWeierstrassCurve 3 ∧
      orderOf (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) = 3 := by
  obtain ⟨-, hfix, hden⟩ := γ₀_mem_Gamma1_and_smul_z₀
  have hρ3 : (ρ : ℂ) ^ 3 = 1 := by linear_combination ((ρ : ℂ) - 1) * ρ_sq
  refine ⟨?_, orderOf_eq_prime ?_ ?_⟩
  · have h := smul_mk_weierstrassPoint_denom_div 3 γ₀ z₀
    rw [hfix] at h
    have hC : (⟨(Units.mk0 (ρ : ℂ) (ne_zero ρ))⁻¹, 0, 0, 0⟩ : VariableChange ℂ) =
        ⟨(Units.mk0 _ (denom_ne_zero γ₀ z₀))⁻¹, 0, 0, 0⟩ := by
      congr 2
      exact Units.ext hden.symm
    have hP : z₀.pointedWeierstrassCurve 3 =
        ⟨z₀.periodPair.weierstrassCurve,
          z₀.periodPair.weierstrassPoint (denom γ₀ z₀ / (3 : ℕ))⟩ := by
      rw [pointedWeierstrassCurve_def, hden]
      congr 1
      rw [PeriodPair.weierstrassPoint_eq_weierstrassPoint_iff]
      refine PeriodPair.mem_lattice.mpr ⟨-1, 1, ?_⟩
      simp only [periodPair_ω₁, periodPair_ω₂, coe_z₀, coe_ρ]
      push_cast
      ring
    conv_lhs => rw [hC, hP]
    exact h
  · rw [pow_three]
    ext
    · simp only [VariableChange.mul_def, VariableChange.one_def, Units.val_mul, Units.val_one,
        Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [← mul_inv, ← mul_inv, ← pow_three, hρ3, inv_one]
    all_goals simp [VariableChange.mul_def, VariableChange.one_def]
  · intro h
    have := congrArg (fun C : VariableChange ℂ ↦ (C.u : ℂ)) h
    simp [VariableChange.one_def] at this
    norm_num [coe_ρ, Complex.ext_iff] at this

/-! ### The theta calibration at `N = 3` -/

section Theta

variable {K : Type*} [NormedField K]

/-- The function `g_T(t) = θ(t³ / ζ) / θ(t³)` of the theta calibration at `N = 3`, for the point
`T = ζ` of the Tate curve `Kˣ / q^ℤ` with `q = q₃³`, whose theta function is `θ`
(`TauCeti.tateTheta`). -/
noncomputable def thetaRatio (q₃ ζ t : Kˣ) : K :=
  tateTheta (q₃ ^ 3) (t ^ 3 * ζ⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3)

/-- The function `g_S(t) = t⁻¹ θ(t³ / q₃) / θ(t³)` of the theta calibration at `N = 3`, for the
point `S = q₃ = q^(1/3)` of the Tate curve `Kˣ / q^ℤ` with `q = q₃³`. -/
noncomputable def thetaRatioCubeRoot (q₃ t : Kˣ) : K :=
  (t : K)⁻¹ * (tateTheta (q₃ ^ 3) (t ^ 3 * q₃⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3))

/-- **The theta calibration at `N = 3`: `τ_S^* g_T / g_T = ζ`.** Since `θ(q t) = -t⁻¹ θ(t)`,
translation by the point `S = q₃` multiplies `g_T(t) = θ(t³ / ζ) / θ(t³)` by `ζ`, for every unit
`ζ`. For a cube root of unity `ζ` this makes `g_T` invariant under `t ↦ q t`, a function on the
Tate curve, and translation by `T = ζ` itself leaves `g_T` unchanged. -/
theorem thetaRatio_three (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatio q₃ ζ (q₃ * t) = ζ * thetaRatio q₃ ζ t ∧
      thetaRatio q₃ ζ (q₃ ^ 3 * t) = thetaRatio q₃ ζ t ∧
      thetaRatio q₃ ζ (ζ * t) = thetaRatio q₃ ζ t := by
  have hS (t : Kˣ) : thetaRatio q₃ ζ (q₃ * t) = ζ * thetaRatio q₃ ζ t := by
    rw [thetaRatio, thetaRatio, mul_pow, mul_assoc, tateTheta_self_mul, tateTheta_self_mul]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp
  have h3 : (ζ : K) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
  refine ⟨hS t, ?_, by rw [thetaRatio, thetaRatio, mul_pow, hζ, one_mul]⟩
  rw [pow_three, mul_assoc, mul_assoc, hS, hS, hS, ← mul_assoc, ← mul_assoc, ← pow_three', h3,
    one_mul]

/-- **The exchanged theta calibration at `N = 3`: `τ_T^* g_S / g_S = ζ⁻¹`.** The function
`g_S(t) = t⁻¹ θ(t³ / q₃) / θ(t³)` of the point `S = q₃` is invariant under translation by `S`, so
in particular under `t ↦ q t`, and translation by the point `T = ζ` multiplies it by `ζ⁻¹`. For
`ζ ≠ 1` this differs from the value `ζ` of `thetaRatio_three`. -/
theorem thetaRatioCubeRoot_three (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatioCubeRoot q₃ (q₃ * t) = thetaRatioCubeRoot q₃ t ∧
      thetaRatioCubeRoot q₃ (ζ * t) = (ζ : K)⁻¹ * thetaRatioCubeRoot q₃ t ∧
      (ζ ≠ 1 → (ζ : K)⁻¹ ≠ ζ) := by
  refine ⟨?_, ?_, fun h1 h ↦ h1 ?_⟩
  · rw [thetaRatioCubeRoot, thetaRatioCubeRoot, mul_pow, mul_assoc, tateTheta_self_mul,
      tateTheta_self_mul]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp
  · rw [thetaRatioCubeRoot, thetaRatioCubeRoot, mul_pow, hζ, one_mul, Units.val_mul, mul_inv,
      mul_assoc]
  · ext
    have h3 : (ζ : K) ^ 3 = 1 := by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
    have h2 : (ζ : K) * ζ = 1 := by
      nth_rewrite 2 [← h]
      exact mul_inv_cancel₀ ζ.ne_zero
    calc (ζ : K) = ζ * (ζ * ζ) := by rw [h2, mul_one]
      _ = ζ ^ 3 := by ring
      _ = 1 := h3

end Theta

end TauCeti.Examples.ComplexUniformization
