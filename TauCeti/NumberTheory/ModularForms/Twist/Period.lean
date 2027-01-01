/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LFunction.Period
public import TauCeti.NumberTheory.ModularForms.Twist.Basic

import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/-!
# Twisted periods of cusp forms are values of twisted `L`-functions

Let `f` be a cusp form on `Γ₁(N)`. By the translation formula
`TauCeti.cuspIntegral_vadd_mul_pow_zero_infty` from
`TauCeti.NumberTheory.ModularForms.GeodesicIntegral.BetweenCusps`, the integral of
`f(z) (z - x)^j dz` along the vertical geodesic from a rational cusp `x` to `i∞` is the period
from `0` to `i∞` of the translate `f(z + x)`. Combining these over the residues modulo `m`, the
periods of a twist of `f` by a function `Φ` modulo `m` are finite combinations of vertical periods
of `f`.

For a primitive Dirichlet character `χ` modulo `m`, with Gauss sum
`τ(χ) = ∑ₐ χ(a) e^{2πia/m}`,
this gives

`∑_{a mod m} χ(a) · 2πi ∫_{i∞}^{a/m} f(z) (z - a/m)^j dz`
`= τ(χ) · j! / (-2πi)^j · L(f ⊗ χ⁻¹, j + 1)`.

These identities express the twisted critical values of cusp forms through periods.

## Main results

* `TauCeti.cuspIntegral_twist_mul_pow_zero_infty`: vertical periods of an arbitrary twist.
* `TauCeti.sum_dirichletCharacter_mul_cuspIntegral_eq_L`: the twisted Mellin formula.

## References

* R. Pollack, *Overconvergent modular symbols*, Arizona Winter School 2011 lecture notes, §2.1,
  §2.8.
* Y. I. Manin, *Periods of parabolic forms and p-adic Hecke series*, Mat. Sb. **92** (1973),
  378–401, §1.
-/

public section

open UpperHalfPlane hiding I
open Complex MeasureTheory Set OnePoint CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped ModularForm Nat Real MatrixGroups ZMod

namespace TauCeti

/-! ### Twists by functions modulo `m` -/

variable {N m L : ℕ} [NeZero N] [NeZero m] [NeZero L] {k : ℤ}

omit [NeZero L] in
/-- **Periods of a twist.** For any function `Φ` modulo `m`, the vertical period
`∫₀^{i∞} (f ⊗ Φ)(z) zʲ dz` equals
`m⁻¹ ∑ₐ 𝓕Φ(a) ∫_{a/m}^{i∞} f(z) (z - a/m)ʲ dz`. -/
theorem cuspIntegral_twist_mul_pow_zero_infty
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (Φ : ZMod m → ℂ)
    (hNL : N * m ∣ L) (hML : m * m ∣ L) (j : ℕ) :
    cuspIntegral (fun z : ℍ ↦ CuspForm.twist Φ hNL hML f z * (z : ℂ) ^ j)
        ((0 : ℚ) : OnePoint ℚ) ∞ =
      (m : ℂ)⁻¹ * ∑ a : ZMod m, ZMod.dft Φ a *
        cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - (a.val : ℂ) / m) ^ j)
          (((a.val : ℚ) / m : ℚ) : OnePoint ℚ) ∞ := by
  let T : ZMod m → ℍ → ℂ := fun a z ↦ f (((a.val : ℝ) / m) +ᵥ z) * (z : ℂ) ^ j
  have hsplit : (fun z : ℍ ↦ CuspForm.twist Φ hNL hML f z * (z : ℂ) ^ j) =
      (m : ℂ)⁻¹ • ∑ a : ZMod m, ZMod.dft Φ a • T a := by
    funext z
    simp only [CuspForm.twist_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, T,
      mul_assoc, Finset.sum_mul, Finset.mul_sum]
  have hint : ∀ a ∈ (Finset.univ : Finset (ZMod m)),
      IntegrableOn (resToImagAxis ((ZMod.dft Φ a • T a) ∣[(2 : ℤ)] (1 : GL (Fin 2) ℚ)))
        (Ioi 0) := by
    intro a _
    rw [SlashAction.slash_one, resToImagAxis_smul]
    have : NeZero (N * m * m) := ⟨by simp [NeZero.ne]⟩
    obtain ⟨Ψ, hΨ⟩ := CuspForm.exists_twist_eq_vadd (L := N * m * m) f ⟨m, rfl⟩ ⟨N, by ring⟩ a
    have hi : IntegrableOn (resToImagAxis (T a)) (Ioi 0) := by
      simpa only [T, hΨ] using
        integrableOn_resToImagAxis_mul_pow (CuspForm.twist Ψ (L := N * m * m) ⟨m, rfl⟩
          ⟨N, by ring⟩ f) j
    exact hi.const_mul _
  have hsum := cuspIntegral_sum (g := (1 : GL (Fin 2) ℚ)) Finset.univ hint
  simp only [one_smul] at hsum
  rw [hsplit, cuspIntegral_smul, hsum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [cuspIntegral_smul]
  congr 1
  have ht := cuspIntegral_vadd_mul_pow_zero_infty (f : ℍ → ℂ) ((a.val : ℚ) / m) j
  push_cast at ht
  exact ht

/-! ### Primitive Dirichlet characters -/

/-- **The twisted Mellin formula.** Let `f` be a cusp form of positive weight on `Γ₁(N)` and `χ`
a primitive Dirichlet character modulo `m`. The combination
`∑ₐ χ(a) · 2πi ∫_{i∞}^{a/m} f(z) (z - a/m)ʲ dz` is
`τ(χ) · j! / (-2πi)ʲ` times the value at
`j + 1` of the `L`-function of the twist of `f` by `χ⁻¹`, taken at any level `L` admissible for
the twist. The identity holds for every natural number `j`, not only at critical values. -/
theorem sum_dirichletCharacter_mul_cuspIntegral_eq_L (hk : 0 < k)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) {χ : DirichletCharacter ℂ m}
    (hχ : χ.IsPrimitive) (hNL : N * m ∣ L) (hML : m * m ∣ L) (j : ℕ) :
    ∑ a : ZMod m, χ a * (2 * π * I) *
        cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - (a.val : ℂ) / m) ^ j)
          ∞ (((a.val : ℚ) / m : ℚ) : OnePoint ℚ) =
      gaussSum χ ZMod.stdAddChar * (j ! / (-2 * π * I) ^ j) *
        ModularForm.L hk (CuspForm.twist (⇑χ⁻¹) hNL hML f) (j + 1) := by
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hL := cuspIntegral_mul_pow_zero_infty_eq_L hk (CuspForm.twist (⇑χ⁻¹) hNL hML f) j
  rw [cuspIntegral_twist_mul_pow_zero_infty] at hL
  set P : ZMod m → ℂ := fun a ↦
    cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - (a.val : ℂ) / m) ^ j)
      (((a.val : ℚ) / m : ℚ) : OnePoint ℚ) ∞ with hP
  have hsum : ∑ a : ZMod m, χ a * P a =
      gaussSum χ ZMod.stdAddChar * (j ! / (-2 * π * I) ^ (j + 1) *
        ModularForm.L hk (CuspForm.twist (⇑χ⁻¹) hNL hML f) (j + 1)) := by
    rw [← hL, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hg := hχ.gaussSum_mul_dft_inv a
    symm
    calc (m : ℂ)⁻¹ * (gaussSum χ ZMod.stdAddChar * (ZMod.dft (⇑χ⁻¹) a * P a))
        = (m : ℂ)⁻¹ * (m * χ a) * P a := by rw [← mul_assoc (gaussSum χ ZMod.stdAddChar), hg]; ring
      _ = χ a * P a := by field_simp
  calc
    ∑ a : ZMod m, χ a * (2 * π * I) *
        cuspIntegral (fun z : ℍ ↦ f z * ((z : ℂ) - (a.val : ℂ) / m) ^ j)
          ∞ (((a.val : ℚ) / m : ℚ) : OnePoint ℚ)
        = -(2 * π * I) * ∑ a : ZMod m, χ a * P a := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [cuspIntegral_symm, hP]
      ring
    _ = _ := by
      rw [hsum, pow_succ]
      field_simp

end TauCeti
