/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Frobenius congruences after clearing denominators

If `c * x = a` and `c * y = b` with `a`, `b` integral in a field `E` and `c` a natural number
prime to `p`, then a congruence `p ∣ a ^ (p ^ n) - b` in `𝓞 E` gives
`‖f x ^ (p ^ n) - f y‖ ≤ p⁻¹` for every ring hom `f` from `E` to a normed field over `ℚ_[p]`
(`RingHom.norm_pow_sub_le_of_natCast_dvd`). The denominator contributes no loss: its norm is one
and its `p ^ n`th power is congruent to itself modulo `p`.

The denominator clearing follows `New.Parameters.norm_pow_sub_conj_partner_le` in
`New/Derivatives/FormalGroup/ThetaProducts.lean` of lsernau/grh-lean (commit `72fead1`).
Adapted from Tau Ceti PR #48652 by sqrt-of-2.
-/

public section

open NumberField

namespace RingHom

/-- If `c * x = a` and `c * y = b` with `a`, `b` integral and `c` a natural number prime to `p`,
and `p ∣ a ^ (p ^ n) - b` in `𝓞 E`, then `‖f x ^ (p ^ n) - f y‖ ≤ p⁻¹` for every ring hom `f`
from `E` to a normed field over `ℚ_[p]` (which is automatically ultrametric). -/
theorem norm_pow_sub_le_of_natCast_dvd {E F : Type*} [Field E] [NormedField F]
    {p n c : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (f : E →+* F) {x y : E} {a b : 𝓞 E}
    (ha : (c : E) * x = (a : E)) (hb : (c : E) * y = (b : E)) (hc : p.Coprime c)
    (h : (p : 𝓞 E) ∣ a ^ (p ^ n) - b) :
    ‖f x ^ (p ^ n) - f y‖ ≤ (p : ℝ)⁻¹ := by
  have : IsUltrametricDist F := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let g := f.comp (algebraMap (𝓞 E) E)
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
  have hb₁ : (c : F) * f y = g b := by
    simpa only [g, comp_apply, map_mul, map_natCast, RingOfIntegers.coe_eq_algebraMap]
      using congrArg f hb
  have hy : ‖f y‖ ≤ 1 := by
    simpa only [← hb₁, norm_mul, hcF, one_mul] using hnorm b
  have hnum : ‖g a ^ (p ^ n) - g b‖ ≤ (p : ℝ)⁻¹ := by
    obtain ⟨d, hd⟩ := h
    rw [← map_pow, ← map_sub, hd, map_mul, map_natCast, norm_mul, hpF]
    exact mul_le_of_le_one_right (by positivity) (hnorm d)
  have hden : ‖(c : F) - (c : F) ^ (p ^ n)‖ ≤ (p : ℝ)⁻¹ := by
    have hd : (p : ℤ) ∣ (c : ℤ) - (c : ℤ) ^ (p ^ n) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp [ZMod.pow_card_pow]
    have h := (Padic.norm_int_le_pow_iff_dvd ((c : ℤ) - (c : ℤ) ^ (p ^ n)) 1).mpr
      (by rwa [pow_one])
    rw [← map_natCast (algebraMap ℚ_[p] F), ← map_pow, ← map_sub, norm_algebraMap']
    simpa using h
  calc
    _ = ‖(c : F) ^ (p ^ n) * (f x ^ (p ^ n) - f y)‖ := by
      rw [norm_mul, norm_pow, hcF, one_pow, one_mul]
    _ = ‖(g a ^ (p ^ n) - g b) + ((c : F) - (c : F) ^ (p ^ n)) * f y‖ := by
      rw [← ha₁, ← hb₁, mul_pow]
      congr 1
      ring
    _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hnum <| by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans hden)

end RingHom
