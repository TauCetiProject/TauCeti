/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.Adelization.Nebentypus
import TauCeti.NumberTheory.ModularForms.AdelicComponentGroup
import TauCeti.NumberTheory.ModularForms.Parity
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Determinant

/-!
# Checks for the adelization of modular forms

* The discriminant `Δ` has exactly one adelic lift `φ` for the level `GL₂(Ô)`, the trivial character
  and the weight `12`; it is right `GL₂(Ô)`-invariant and `φ(diag(y, 1)) = y⁶ Δ(iy)` for `y > 0`.
* If the level character of `χ` is evaluated where `χ(d_u) = i`, right translation multiplies the
  lift by `-i`. So a nonzero lift is not `K₀(N)`-invariant.
* A sum of two functions with nebentypus `χ₁` and `χ₂` has a `K₁(N)`-invariant lift, whether or not
  `χ₁ = χ₂`.
* For the trivial character and odd weight, only the zero function has an adelic lift.
-/

public section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix
  Matrix.SpecialLinearGroup NumberField TauCeti.AdelicGL2
open scoped MatrixGroups ModularForm UpperHalfPlane

namespace TauCeti.Examples.Adelization

private theorem isOpen_integralGL : IsOpen ((integralGL ℚ (Fin 2) (R := ℤ)).range :
    Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) := by
  rw [← level0_top]
  exact isOpen_level0 ℚ top_ne_bot

private theorem integralUnits_le_map_det : integralUnits ℤ ℚ ≤
    (integralGL ℚ (Fin 2) (R := ℤ)).range.map GeneralLinearGroup.det := by
  rw [← level0_top, map_det_level0]

/-- `Δ` has exactly one adelic lift for the level `GL₂(Ô)` and the trivial character. -/
theorem existsUnique_isAdelicLift_discriminant :
    ∃! φ, IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 CuspForm.discriminant φ := by
  suffices h : (CuspForm.discriminant : ℍ → ℂ) ∈
      levelFunctions (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 from
    ⟨_, adelize_isAdelicLift h, fun _ hφ ↦
      hφ.eq_adelize isOpen_integralGL integralUnits_le_map_det⟩
  rw [mem_levelFunctions_iff]
  intro γ hγ h
  have hdet := AdelicExamples.GL2.det_eq_one_of_mem_componentGroup (g := 1)
    (level0_top (R := ℤ) ℚ ▸ isCompact_level0 ℚ ⊤)
    (AdelicExamples.GL2.mem_componentGroup_iff.mpr ⟨hγ, by simpa using h⟩)
  obtain ⟨δ, rfl⟩ := mem_range_mapGL_of_det_eq_one (R := ℤ) hdet fun i j ↦
    (mem_range_integralGL_iff.mp h).1 i j
  rw [map_mapGL, unitarySlash_eq_slash (by simp)]
  exact (CuspForm.discriminant.slash_action_eq' _ ⟨δ, rfl⟩).trans (by simp)

/-- An adelic lift of `Δ` of level `GL₂(Ô)` is right invariant under `GL₂(Ô)`. -/
theorem discriminant_mul_ofFinite {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 CuspForm.discriminant φ)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) (u : (integralGL ℚ (Fin 2) (R := ℤ)).range) :
    φ (x * ofFinite u) = φ x := by
  simpa using h.mul_ofFinite x u

/-- An adelic lift `φ` of `Δ` has `φ(diag(y, 1)) = y⁶ Δ(iy)` for `y > 0`. -/
theorem discriminant_diagonal {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 CuspForm.discriminant φ)
    {y : ℝˣ} (hy : 0 < (y : ℝ)) :
    φ (ofReal (GeneralLinearGroup.diagonal ![y, 1])) =
      (y : ℂ) ^ 6 * CuspForm.discriminant ⟨y * Complex.I, by simpa using hy⟩ := by
  have hdet : (GeneralLinearGroup.diagonal ![y, 1]).det.val = (y : ℝ) := by simp
  have hI : GeneralLinearGroup.diagonal ![y, 1] • UpperHalfPlane.I =
      ⟨y * Complex.I, by simpa using hy⟩ := by
    ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (hdet ▸ hy)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom]
  have hpow : (y : ℝ) ^ (((12 : ℤ) : ℝ) / 2) = (y : ℝ) ^ 6 := by
    rw [← Real.rpow_natCast]
    norm_num
  rw [h.apply_ofReal _ (hdet ▸ hy), hI, hdet, hpow]
  simp [UpperHalfPlane.denom]

/-- If `χ(d_u) = i`, right translation by `u ∈ K₀(N)` multiplies the adelic lift with nebentypus `χ`
by `-i`. -/
theorem mul_ofFinite_of_char_eq_I {N : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ} {f : ℍ → ℂ}
    {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N χ) k f φ)
    {u : level0 ℚ (Ideal.span {(N : ℤ)})} (hu : (χ (AdelicGL2.lowerRight N u) : ℂ) = Complex.I)
    (x : GL (Fin 2) (AdeleRing ℤ ℚ)) : φ (x * ofFinite u) = -Complex.I * φ x := by
  rw [h.mul_ofFinite, levelCharacter_apply, Units.val_inv_eq_inv_val, hu, Complex.inv_I]

/-- The sum of two functions with nebentypus `χ₁` and `χ₂` has an adelic lift for the level `K₁(N)`
and the trivial character. -/
theorem exists_isAdelicLift_add {N : ℕ} [NeZero N] {k : ℤ} {χ₁ χ₂ : (ZMod N)ˣ →* ℂˣ}
    {f₁ f₂ : ℍ → ℂ} (h₁ : f₁ ∈ functionCharSpace k χ₁) (h₂ : f₂ ∈ functionCharSpace k χ₂) :
    ∃ φ, IsAdelicLift (level1 ℚ (Ideal.span {(N : ℤ)})) 1 k (f₁ + f₂) φ := by
  rw [exists_isAdelicLift_iff]
  exact add_mem
    (mem_levelFunctions_level1_iff.mpr fun _ hδ ↦
      slash_mapGL_eq_self_of_mem_functionCharSpace_of_mem_Gamma1 h₁ hδ)
    (mem_levelFunctions_level1_iff.mpr fun _ hδ ↦
      slash_mapGL_eq_self_of_mem_functionCharSpace_of_mem_Gamma1 h₂ hδ)

/-- For the trivial character and odd weight, a function with an adelic lift is zero. -/
theorem eq_zero_of_isAdelicLift_of_odd {N : ℕ} [NeZero N] {k : ℤ} (hk : Odd k) {f : ℍ → ℂ}
    {φ : GL (Fin 2) (AdeleRing ℤ ℚ) → ℂ}
    (h : IsAdelicLift (level0 ℚ (Ideal.span {(N : ℤ)})) (levelCharacter N 1) k f φ) : f = 0 := by
  have hf := h.mem_levelFunctions
  rwa [levelFunctions_level0, functionCharSpace_eq_bot_of_char_neg_one_ne, Submodule.mem_bot] at hf
  rw [hk.neg_one_zpow]
  norm_num

end TauCeti.Examples.Adelization
