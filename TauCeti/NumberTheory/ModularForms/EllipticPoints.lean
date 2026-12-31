/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.SlashInvariantForms
import TauCeti.Analysis.Complex.UpperHalfPlane.Rho
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Forced zeros at the elliptic points `i` and `ρ`

The matrix `S` fixes `i` and `S * T` fixes `ρ`, with automorphy factors `i` and `ρ + 1` there.
These are primitive fourth and sixth roots of unity, so the transformation law of a form of
weight `k` at the fixed point reads `f z = ζᵏ f z`. Hence a form invariant under `S` vanishes at
`i` unless `4 ∣ k`, and one invariant under `S * T` vanishes at `ρ` unless `6 ∣ k`.

The pointwise versions need the slash identity only at the fixed point, so they apply to functions
not bundled as forms.

## Main results

* `TauCeti.ModularForm.apply_eq_zero_of_slash_apply_eq`: a raw function satisfying a slash
  identity at a fixed point vanishes there when the corresponding automorphy factor has
  nontrivial `k`-th power.
* `TauCeti.ModularForm.apply_I_eq_zero_of_slash_apply_eq`: a raw function satisfying the slash
  identity at `i` vanishes there unless `4 ∣ k`.
* `TauCeti.ModularForm.apply_ρ_eq_zero_of_slash_apply_eq`: a raw function satisfying the slash
  identity at `ρ` vanishes there unless `6 ∣ k`.
* `TauCeti.ModularForm.apply_I_eq_zero_of_not_dvd`: a form of weight `k` for a group
  containing `S` vanishes at `i` unless `4 ∣ k`.
* `TauCeti.ModularForm.apply_ρ_eq_zero_of_not_dvd`: a form of weight `k` for a group
  containing `S * T` vanishes at `ρ` unless `6 ∣ k`.

## References

* J.-P. Serre, *A Course in Arithmetic*, VII.3.
-/

public section

open UpperHalfPlane ModularGroup MatrixGroups Matrix.SpecialLinearGroup
open UpperHalfPlane (I)
open scoped ModularForm

namespace TauCeti.ModularForm

/-- The automorphy factor of `S * T` at its fixed point `ρ` is `ρ + 1`. -/
private lemma denom_S_mul_T_ρ : denom (mapGL ℝ (S * T)) ρ = ρ + 1 := by
  simp [denom, coe_S, coe_T, mapGL_coe_matrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- A raw function with the weight-`k` slash identity at a fixed point vanishes there when the
corresponding automorphy factor to the `k`-th power is not one. -/
theorem apply_eq_zero_of_slash_apply_eq {k : ℤ} {f : ℍ → ℂ} {γ : SL(2, ℤ)} {z : ℍ}
    (hγ : γ • z = z) (h : (f ∣[k] γ) z = f z) (hk : denom γ z ^ k ≠ 1) : f z = 0 := by
  rw [ModularForm.SL_slash_apply, hγ] at h
  by_contra hf
  have hpow : denom γ z ^ (-k) = 1 := (mul_eq_left₀ hf).mp h
  rw [zpow_neg, inv_eq_one] at hpow
  exact hk hpow

/-- A raw function with the weight-`k` slash identity at `i` vanishes there unless `4 ∣ k`.
Only the identity at the fixed point is required. -/
theorem apply_I_eq_zero_of_slash_apply_eq {k : ℤ} {f : ℍ → ℂ}
    (h : (f ∣[k] S) I = f I) (hk : ¬ (4 : ℤ) ∣ k) : f I = 0 := by
  have hSI : S • I = I := stabilizer_I.mpr (by simp)
  apply apply_eq_zero_of_slash_apply_eq hSI h
  rw [ModularGroup.denom_S, coe_I]
  exact fun hpow ↦ hk ((Complex.isPrimitiveRoot_I.zpow_eq_one_iff_dvd k).mp hpow)

/-- A raw function with the weight-`k` slash identity at `ρ` vanishes there unless `6 ∣ k`.
Only the identity at the fixed point is required. -/
theorem apply_ρ_eq_zero_of_slash_apply_eq {k : ℤ} {f : ℍ → ℂ}
    (h : (f ∣[k] (S * T)) ρ = f ρ) (hk : ¬ (6 : ℤ) ∣ k) : f ρ = 0 := by
  have hSTρ : (S * T) • ρ = ρ := stabilizer_ρ.mpr (by simp)
  apply apply_eq_zero_of_slash_apply_eq hSTρ h
  rw [Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, denom_S_mul_T_ρ]
  exact fun hpow ↦ hk ((isPrimitiveRoot_ρ_add_one.zpow_eq_one_iff_dvd k).mp hpow)

/-- A form of weight `k` for a group containing `S` vanishes at the elliptic point `i` unless
`4 ∣ k`. -/
theorem apply_I_eq_zero_of_not_dvd {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)}
    {k : ℤ} [SlashInvariantFormClass F Γ k] (hS : mapGL ℝ S ∈ Γ) (f : F)
    (hk : ¬ (4 : ℤ) ∣ k) : f I = 0 := by
  apply apply_I_eq_zero_of_slash_apply_eq (hk := hk)
  rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  exact congrFun (SlashInvariantFormClass.slash_action_eq f _ hS) I

/-- A form of weight `k` for a group containing `S * T` vanishes at the elliptic point `ρ`
unless `6 ∣ k`. -/
theorem apply_ρ_eq_zero_of_not_dvd {F : Type*} [FunLike F ℍ ℂ] {Γ : Subgroup (GL (Fin 2) ℝ)}
    {k : ℤ} [SlashInvariantFormClass F Γ k] (hST : mapGL ℝ (S * T) ∈ Γ)
    (f : F) (hk : ¬ (6 : ℤ) ∣ k) : f ρ = 0 := by
  apply apply_ρ_eq_zero_of_slash_apply_eq (hk := hk)
  rw [ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
  exact congrFun (SlashInvariantFormClass.slash_action_eq f _ hST) ρ

end TauCeti.ModularForm
