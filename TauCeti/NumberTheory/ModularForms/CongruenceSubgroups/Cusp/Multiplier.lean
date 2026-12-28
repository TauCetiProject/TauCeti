/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.Analysis.SpecialFunctions.Exp.Periodic

/-!
# Cusp multipliers of `Γ₀(N)` with a Dirichlet character

Let `χ` be a Dirichlet character modulo `N` and `γ = [a,b;c,d] ∈ SL₂(ℤ)`. The stabilizer of the
cusp `γ ∞` in `Γ₀(N)` is generated, up to sign, by `TauCeti.cuspGeneratorGamma0 N γ = γ T^w γ⁻¹`,
whose lower-right entry is `1 + wac` for `w = TauCeti.cuspWidthGamma0 N γ`. Its value under `χ`
is the *multiplier* `ζ = χ(1 + wac)` of the cusp: a function `f` with `f (δ z) = χ(d_δ) f z` for
`δ ∈ Γ₀(N)` satisfies `f (γ (z + w)) = ζ f (γ z)`. The cusp is *regular* for `χ` when `ζ = 1`, so
that `z ↦ f (γ z)` is periodic, and *irregular* otherwise.

The multiplier is an `N / w`-th root of unity, since the `N / w`-th power of the generator is
`γ T^N γ⁻¹`, which has lower-right entry `1` modulo `N`. It depends only on the cusp orbit. The
cusp `∞` is regular for every character, and every cusp is regular for the trivial character.
At level `9`, the cusp `1/3` has width `1` and multiplier `χ(4)`; it is irregular for every
character with `χ(4) ≠ 1`, such as the even characters of order `3`, and such characters exist.

## Main declarations

* `TauCeti.cuspMultiplier`: the multiplier `χ(1 + wac)` of the cusp `γ ∞`.
* `TauCeti.IsRegularCusp`: the multiplier is `1`.
* `TauCeti.IsRegularCusp.exp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier`: at a regular cusp, the
  multiplier is `exp(2πin)` for every integer `n`.
* `TauCeti.cuspMultiplier_pow_div_cuspWidthGamma0`: the multiplier is an `N / w`-th root of unity.
* `TauCeti.norm_cuspMultiplier`: the multiplier has norm `1`.
* `TauCeti.exists_exp_two_pi_mul_I_mul_eq_cuspMultiplier`: the multiplier is `exp(2πiν)` for some
  real `ν`.
* `TauCeti.abs_sub_round_pos_of_not_isRegularCusp`: at an irregular cusp, every such `ν` is at
  positive distance from the integers.
* `TauCeti.cuspMultiplier_eq_of_cuspOrbitOfSL2Z_eq`: it depends only on the cusp orbit.
* `TauCeti.exists_not_isRegularCusp_nine`: some character modulo `9` has an irregular cusp.

## References

* Henryk Iwaniec, *Spectral Methods of Automorphic Forms*, §2.4 and §3.4.
* Andrew R. Booker, Min Lee and Andreas Strömbergsson, *Twist-minimal trace formulas and the
  Selberg eigenvalue conjecture*, arXiv:1803.06016, §1.1.
-/

public section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups Real

namespace TauCeti

variable {R : Type*} [CommMonoidWithZero R] {N : ℕ}

/-- **The multiplier of the cusp `γ ∞` for the character `χ`**: the value `χ(1 + wac)` of `χ` at
the lower-right entry of the generator `cuspGeneratorGamma0 N γ = γ T^w γ⁻¹` of the stabilizer,
where `γ = [a,b;c,d]` and `w = cuspWidthGamma0 N γ`. -/
def cuspMultiplier (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) : R :=
  χ (Gamma0Map N (cuspGeneratorGamma0 N γ))

theorem cuspMultiplier_def (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) :
    cuspMultiplier χ γ = χ (Gamma0Map N (cuspGeneratorGamma0 N γ)) := (rfl)

/-- The multiplier of `γ ∞ = a / c` is `χ(1 + wac)` for `w = cuspWidthGamma0 N γ`. -/
theorem cuspMultiplier_eq (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) :
    cuspMultiplier χ γ = χ ((1 + cuspWidthGamma0 N γ * γ 0 0 * γ 1 0 : ℤ) : ZMod N) := by
  rw [cuspMultiplier, Gamma0Map_cuspGeneratorGamma0]

/-- The multiplier of the cusp `∞` is `1`. -/
@[simp]
theorem cuspMultiplier_one_right (χ : DirichletCharacter R N) : cuspMultiplier χ 1 = 1 := by
  rw [cuspMultiplier, Gamma0Map_cuspGeneratorGamma0_one, map_one]

/-- For the trivial character every multiplier is `1`, since `1 + wac` is a unit modulo `N`. -/
@[simp]
theorem cuspMultiplier_one_left (γ : SL(2, ℤ)) :
    cuspMultiplier (1 : DirichletCharacter R N) γ = 1 := by
  -- the trivial character is `1` on units, and `Gamma0Map` lands in units via `toHomUnits`
  rw [cuspMultiplier, ← MonoidHom.coe_toHomUnits, MulChar.one_apply_coe]

/-- **The multiplier is an `N / w`-th root of unity**, for `w = cuspWidthGamma0 N γ`: the `N / w`-th
power of the generator is `γ T^N γ⁻¹`, whose lower-right entry `1 + Nac` is `1` modulo `N`. -/
theorem cuspMultiplier_pow_div_cuspWidthGamma0 (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) :
    cuspMultiplier χ γ ^ (N / cuspWidthGamma0 N γ) = 1 := by
  have hpow : ((cuspGeneratorGamma0 N γ ^ (N / cuspWidthGamma0 N γ) : Gamma0 N) : SL(2, ℤ)) =
      γ * ModularGroup.T ^ (N : ℤ) * γ⁻¹ := by
    rw [Subgroup.coe_pow, coe_cuspGeneratorGamma0, conj_pow, ← zpow_natCast, ← _root_.zpow_mul,
      ← Nat.cast_mul, Nat.mul_div_cancel' (cuspWidthGamma0_dvd N γ)]
  rw [cuspMultiplier, ← map_pow, ← map_pow, Gamma0Map_apply, hpow, γ.coe_conj_T_zpow]
  simp

/-- The multiplier has norm `1`, since it is the value of `χ` at a unit modulo `N`. -/
@[simp]
theorem norm_cuspMultiplier {F : Type*} [NormedField F] (χ : DirichletCharacter F N)
    (γ : SL(2, ℤ)) : ‖cuspMultiplier χ γ‖ = 1 := by
  rw [cuspMultiplier, ← MonoidHom.coe_toHomUnits]
  exact χ.unit_norm_eq_one _

/-- Every cusp has an allowed frequency: a real number `ν` with `e(ν) = cuspMultiplier χ γ`, where
`e(t) = exp(2πit)`. -/
theorem exists_exp_two_pi_mul_I_mul_eq_cuspMultiplier (χ : DirichletCharacter ℂ N)
    (γ : SL(2, ℤ)) : ∃ ν : ℝ, Complex.exp (2 * π * Complex.I * ν) = cuspMultiplier χ γ := by
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp (norm_cuspMultiplier χ γ)
  refine ⟨θ / (2 * π), hθ ▸ congrArg Complex.exp ?_⟩
  push_cast
  field_simp

/-- The multiplier depends only on the cusp orbit. -/
theorem cuspMultiplier_eq_of_cuspOrbitOfSL2Z_eq [NeZero N] (χ : DirichletCharacter R N)
    {γ γ' : SL(2, ℤ)} (h : (Gamma0 N).cuspOrbitOfSL2Z γ = (Gamma0 N).cuspOrbitOfSL2Z γ') :
    cuspMultiplier χ γ' = cuspMultiplier χ γ := by
  rw [cuspMultiplier, Gamma0Map_cuspGeneratorGamma0_eq_of_cuspOrbitOfSL2Z_eq N h, cuspMultiplier]

/-- **A regular cusp for `χ`**: the cusp `γ ∞` whose multiplier `χ(1 + wac)` is `1`, so that
`z ↦ f (γ z)` is `w`-periodic for every `f` transforming under `Γ₀(N)` by `χ`. -/
def IsRegularCusp (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) : Prop :=
  cuspMultiplier χ γ = 1

theorem isRegularCusp_iff (χ : DirichletCharacter R N) (γ : SL(2, ℤ)) :
    IsRegularCusp χ γ ↔ cuspMultiplier χ γ = 1 := Iff.rfl

/-- At a regular cusp the integers are allowed frequencies: `e(n) = cuspMultiplier χ γ` for every
integer `n`, where `e(t) = exp(2πit)`. Here the *allowed frequencies* at `γ ∞` are the real numbers
`ν` with `e(ν) = cuspMultiplier χ γ`, for which `x ↦ e(νx/w)` has the multiplier of the cusp under
translation by its width `w`. Since they are real numbers, `n` is cast through `ℝ`. -/
theorem IsRegularCusp.exp_two_pi_mul_I_mul_intCast_eq_cuspMultiplier {χ : DirichletCharacter ℂ N}
    {γ : SL(2, ℤ)} (hγ : IsRegularCusp χ γ) (n : ℤ) :
    Complex.exp (2 * π * Complex.I * ((n : ℝ) : ℂ)) = cuspMultiplier χ γ := by
  rw [(isRegularCusp_iff χ γ).mp hγ]
  exact (Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff n).mpr ⟨n, rfl⟩

/-- An allowed frequency at an irregular cusp is at positive distance from the integers. -/
theorem abs_sub_round_pos_of_not_isRegularCusp {χ : DirichletCharacter ℂ N} {γ : SL(2, ℤ)} {ν : ℝ}
    (hγ : ¬IsRegularCusp χ γ) (hν : Complex.exp (2 * π * Complex.I * ν) = cuspMultiplier χ γ) :
    0 < |ν - round ν| :=
  abs_pos.mpr fun h ↦ hγ <| by
    rw [isRegularCusp_iff, ← hν, Complex.exp_two_pi_mul_I_mul_ofReal_eq_one_iff]
    exact ⟨round ν, sub_eq_zero.mp h⟩

/-- The cusp `∞` is regular for every character. -/
@[simp]
theorem isRegularCusp_one_right (χ : DirichletCharacter R N) : IsRegularCusp χ 1 :=
  cuspMultiplier_one_right χ

/-- Every cusp is regular for the trivial character. -/
@[simp]
theorem isRegularCusp_one_left (γ : SL(2, ℤ)) : IsRegularCusp (1 : DirichletCharacter R N) γ :=
  cuspMultiplier_one_left γ

/-- Regularity depends only on the cusp orbit. -/
theorem isRegularCusp_iff_of_cuspOrbitOfSL2Z_eq [NeZero N] (χ : DirichletCharacter R N)
    {γ γ' : SL(2, ℤ)} (h : (Gamma0 N).cuspOrbitOfSL2Z γ = (Gamma0 N).cuspOrbitOfSL2Z γ') :
    IsRegularCusp χ γ' ↔ IsRegularCusp χ γ := by
  rw [isRegularCusp_iff, isRegularCusp_iff, cuspMultiplier_eq_of_cuspOrbitOfSL2Z_eq χ h]

/-- At level `9` the cusp `1/3`, represented by any `γ = [1,b;3,d]`, has width `1` and multiplier
`χ(1 + 1 · 1 · 3) = χ(4)`. -/
theorem cuspMultiplier_nine (χ : DirichletCharacter R 9) {γ : SL(2, ℤ)} (h₀₀ : γ 0 0 = 1)
    (h₁₀ : γ 1 0 = 3) : cuspMultiplier χ γ = χ 4 := by
  have hw : cuspWidthGamma0 9 γ = 1 := by
    rw [cuspWidthGamma0_def, h₁₀]
    norm_num
  rw [cuspMultiplier_eq, hw, h₀₀, h₁₀]
  norm_num

/-- **An irregular cusp**: some Dirichlet character modulo `9` has the cusp `1/3` irregular,
namely any character with `χ(4) ≠ 1`, which exists because `4 ≠ 1` modulo `9`. -/
theorem exists_not_isRegularCusp_nine :
    ∃ χ : DirichletCharacter ℂ 9, ∀ γ : SL(2, ℤ), γ 0 0 = 1 → γ 1 0 = 3 → ¬IsRegularCusp χ γ := by
  obtain ⟨χ, hχ⟩ :=
    DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ (n := 9) (a := 4) (by decide)
  exact ⟨χ, fun γ h₀₀ h₁₀ ↦ by rwa [isRegularCusp_iff, cuspMultiplier_nine χ h₀₀ h₁₀]⟩

end TauCeti
