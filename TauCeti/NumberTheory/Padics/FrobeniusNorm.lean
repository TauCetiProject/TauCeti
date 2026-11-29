/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Frobenius congruences after clearing denominators

A Frobenius congruence modulo the rational prime `p` on an integral numerator gives a
norm bound for the original field element when the denominator is prime to `p`.
The denominator contributes no loss: its norm is one and its `p ^ n`th power is
congruent to itself modulo `p`.
-/

public section

open NumberField

namespace RingHom

/-- A congruence between the `p ^ n`th power and the image under `σ` of an integral numerator
persists in any ultrametric normed extension of `ℚ_[p]` after dividing by a rational denominator
prime to `p`. -/
theorem norm_pow_sub_apply_le_of_natCast_dvd {E F : Type*} [Field E] [NormedField F]
    {p n c : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (f : E →+* F) (σ : E ≃+* E) {x : E} {a : 𝓞 E}
    (ha : (c : E) * x = (a : E)) (hc : p.Coprime c)
    (h : (p : 𝓞 E) ∣ a ^ (p ^ n) - RingOfIntegers.mapRingEquiv σ a) :
    ‖f x ^ (p ^ n) - f (σ x)‖ ≤ (p : ℝ)⁻¹ := by
  have : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let g := f.comp (algebraMap (𝓞 E) E)
  let a' := RingOfIntegers.mapRingEquiv σ a
  have hnorm (z : 𝓞 E) : ‖g z‖ ≤ 1 :=
    IsUltrametricDist.norm_le_one_of_isIntegral (fun _ _ _ ↦ norm_pow _ _)
      (z.isIntegral_coe.map f.toIntAlgHom)
  have hcast (k : ℕ) : ‖(k : F)‖ = ‖(k : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap']
  have hcF : ‖(c : F)‖ = 1 := (hcast c).trans (Padic.norm_natCast_eq_one_iff.mpr hc)
  have hpF : ‖(p : F)‖ = (p : ℝ)⁻¹ := (hcast p).trans Padic.norm_p
  have ha₁ : (c : F) * f x = g a := by
    simpa only [g, comp_apply, map_mul, map_natCast, RingOfIntegers.coe_eq_algebraMap]
      using congrArg f ha
  have ha₂ : (c : F) * f (σ x) = g a' := by
    simpa only [g, a', comp_apply, ← RingOfIntegers.coe_eq_algebraMap,
      RingOfIntegers.mapRingEquiv_apply, map_mul, map_natCast] using congrArg (fun y ↦ f (σ y)) ha
  have hx₂ : ‖f (σ x)‖ ≤ 1 := by
    simpa only [← ha₂, norm_mul, hcF, one_mul] using hnorm a'
  have hnum : ‖g a ^ (p ^ n) - g a'‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨b, hb⟩ := h
    rw [← map_pow, ← map_sub, hb, map_mul, map_natCast, norm_mul, hpF]
    exact mul_le_of_le_one_right (by positivity) (hnorm b)
  have hden : ‖(c : F) - (c : F) ^ (p ^ n)‖ ≤ (p : ℝ)⁻¹ := by
    have hd : (p : ℤ) ∣ (c : ℤ) - (c : ℤ) ^ (p ^ n) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp [ZMod.pow_card_pow]
    obtain ⟨k, hk⟩ := hd
    have hkF : (c : F) - (c : F) ^ (p ^ n) = (p : F) * (k : F) := by
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_natCast]
        using congrArg (Int.cast : ℤ → F) hk
    have hk₁ : ‖(k : F)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one F k
    rw [hkF, norm_mul, hpF]
    exact mul_le_of_le_one_right (by positivity) hk₁
  calc
    _ = ‖(c : F) ^ (p ^ n) * (f x ^ (p ^ n) - f (σ x))‖ := by
      rw [norm_mul, norm_pow, hcF, one_pow, one_mul]
    _ = ‖(g a ^ (p ^ n) - g a') + ((c : F) - (c : F) ^ (p ^ n)) * f (σ x)‖ := by
      rw [← ha₁, ← ha₂, mul_pow]
      congr 1
      ring
    _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hnum <| by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hx₂).trans hden)

end RingHom
