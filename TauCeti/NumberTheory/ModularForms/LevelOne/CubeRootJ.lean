/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Analysis.Complex.ModularForms.LevelOne.JInputs
public import TauCeti.Combinatorics.Enumerative.Partition.AnalyticGenFun
public import TauCeti.Combinatorics.Enumerative.Partition.WeightedGenFun
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Three
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Power
public import TauCeti.NumberTheory.ModularForms.WeakForm.Basic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
public import TauCeti.RingTheory.LaurentSeries.Ramified
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Combinatorics.Enumerative.Partition.DivisorSum
import TauCeti.NumberTheory.ModularForms.DedekindEta.QExpansion
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Growth
import TauCeti.RingTheory.PowerSeries.EvalAt
import TauCeti.Topology.Algebra.InfiniteSum.Basic

/-!
# The cube root of `j`

This file defines the analytic cube root `E₄ / η⁸` of the normalized modular invariant `j` and
its order-three eta-multiplier character. The character is proved trivial on the principal
congruence subgroup of level three; no equality with its kernel is asserted.

Write `q = exp (2 π i τ)` and `q₃ = exp (2 π i τ / 3)`, so that `q = q₃³`. The function is
`q₃⁻¹` times a power series in `q` with positive natural coefficients `1, 248, 4124, 34752, …`,
so its Laurent expansion in `q₃` is supported in the degrees `-1 + 3n`.

## Main definitions

* `TauCeti.ModularForm.cubeRootJ`: the function `E₄ / η⁸`.
* `TauCeti.ModularForm.cubeRootJCharacter`: its character, the inverse eighth power of the eta
  multiplier.
* `TauCeti.ModularForm.cubeRootJCoeff`: the natural coefficients of `q₃ · (E₄ / η⁸)` as a power
  series in `q`.
* `TauCeti.ModularForm.cubeRootJQ3Series`: the formal Laurent series in `q₃` with these
  coefficients in the degrees `-1 + 3n`.

## Main results

* `TauCeti.ModularForm.cubeRootJ_pow_three`: `(E₄ / η⁸)³ = j`.
* `TauCeti.ModularForm.cubeRootJ_smul`: the transformation law under `SL(2, ℤ)`.
* `TauCeti.ModularForm.orderOf_cubeRootJCharacter`: the character has exact order three, and
  `TauCeti.ModularForm.cubeRootJCharacter_eq_one_of_mem_Gamma_three`: it is trivial on `Γ(3)`.
* `TauCeti.ModularForm.coe_cubeRootJCharacter_eq_stdAddChar`: the character factors through the
  character of order three `TauCeti.sl2ZModThreeChar` of `SL(2, ZMod 3)`.
* `TauCeti.ModularForm.isWeakForm_cubeRootJ`: `E₄ / η⁸` is a weak form of weight zero on `Γ(3)`.
* `TauCeti.ModularForm.hasSum_cubeRootJCoeff_qParam_three`: the Laurent expansion
  `E₄ / η⁸ = ∑ cₙ q₃^(-1 + 3n)` at every point of the upper half-plane.
* `TauCeti.ModularForm.laurentQExpansion_cubeRootJ_coeff`: the analytic Laurent expansion in
  `q₃` is the complex cast of `cubeRootJQ3Series`.
* `TauCeti.ModularForm.eq_cubeRootJ_of_isBoundedAtImInfty_sub`: `E₄ / η⁸` is the only
  holomorphic function with its character whose difference from it is bounded at `i∞`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), 627–702, equation (1.0.3) and the following discussion, pp. 628–629.
-/

public noncomputable section

open Complex UpperHalfPlane MatrixGroups ModularGroup Matrix.SpecialLinearGroup _root_.ModularForm
open Finset PowerSeries Function.Periodic Filter
open scoped Topology
open scoped Manifold MatrixGroups ModularForm
open scoped ArithmeticFunction.sigma Real
open scoped LaurentSeries

namespace TauCeti.ModularForm

/-! ### The function and its character -/

/-- The analytic cube root `E₄ / η⁸` of the normalized modular invariant `j`. -/
def cubeRootJ (τ : ℍ) : ℂ := E₄ τ / η τ ^ 8

theorem cubeRootJ_apply (τ : ℍ) : cubeRootJ τ = E₄ τ / η τ ^ 8 := by
  rw [cubeRootJ]

/-- The cubic character of `cubeRootJ`, the inverse fourth power of the character `ε²` of `η²`. -/
def cubeRootJCharacter : SL(2, ℤ) →* ℂˣ := etaMultiplierSqHom ^ (-4 : ℤ)

/-- The cubic character is the inverse fourth power of the character of `η²`. -/
theorem cubeRootJCharacter_def : cubeRootJCharacter = etaMultiplierSqHom ^ (-4 : ℤ) := by
  rw [cubeRootJCharacter]

/-- The cubic character is the inverse eighth power of the eta multiplier. -/
@[simp]
theorem coe_cubeRootJCharacter (γ : SL(2, ℤ)) :
    (cubeRootJCharacter γ : ℂ) = (etaMultiplier γ ^ 8)⁻¹ := by
  rw [cubeRootJCharacter_def, pow_apply, Units.val_zpow_eq_zpow_val,
    coe_etaMultiplierSqHom, zpow_neg, zpow_ofNat, ← pow_mul]

/-- `E₄ / η⁸` is holomorphic on the upper half-plane. -/
theorem mdifferentiable_cubeRootJ : MDiff cubeRootJ :=
  (ModularForm.holo' E₄).div (mdifferentiable_eta_zpow 8)
    fun τ ↦ pow_ne_zero _ (_root_.ModularForm.eta_ne_zero τ.im_pos)

/-- The cube of `E₄ / η⁸` is the normalized modular invariant. -/
@[simp]
theorem cubeRootJ_pow_three (τ : ℍ) : cubeRootJ τ ^ 3 = j τ := by
  rw [cubeRootJ, j_apply, div_pow, _root_.ModularForm.discriminant, ← pow_mul]

/-- The transformation law of `E₄ / η⁸` under `SL(2, ℤ)`. -/
theorem cubeRootJ_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    cubeRootJ (γ • τ) = (cubeRootJCharacter γ : ℂ) * cubeRootJ τ := by
  have hE : (⇑E₄ ∣[(4 : ℤ)] γ) = ⇑E₄ := by
    rw [SL_slash]
    exact SlashInvariantForm.slash_action_eqn E₄ _ ⟨γ, rfl⟩
  have h := div_eta_smul_zpow_two_mul (⇑E₄) γ τ 4
  rw [hE] at h
  rw [cubeRootJ, cubeRootJ, coe_cubeRootJCharacter, show 8 = 2 * 4 from rfl]
  exact h

private theorem slash_zero_eq_of_smul {G : ℍ → ℂ}
    (hG : ∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) = (cubeRootJCharacter γ : ℂ) * G τ)
    (γ : SL(2, ℤ)) : G ∣[(0 : ℤ)] γ = (cubeRootJCharacter γ : ℂ) • G := by
  rw [SL_slash_zero]
  ext τ
  rw [hG, Pi.smul_apply, smul_eq_mul]

/-- The transformation law as a weight-zero slash identity. -/
theorem cubeRootJ_slash_zero (γ : SL(2, ℤ)) :
    cubeRootJ ∣[(0 : ℤ)] γ = (cubeRootJCharacter γ : ℂ) • cubeRootJ :=
  slash_zero_eq_of_smul cubeRootJ_smul γ

/-- Every value of the character has cube one. -/
@[simp]
theorem cubeRootJCharacter_pow_three (γ : SL(2, ℤ)) : cubeRootJCharacter γ ^ 3 = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, coe_cubeRootJCharacter, inv_pow, ← pow_mul,
    etaMultiplier_pow_twentyFour, inv_one, Units.val_one]

/-- The cubic character is trivial on the principal congruence subgroup of level three. -/
theorem cubeRootJCharacter_eq_one_of_mem_Gamma_three {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 3) : cubeRootJCharacter γ = 1 := by
  ext
  have hε : etaMultiplier γ ^ (8 : ℤ) = 1 :=
    etaMultiplier_zpow_eq_one_of_mem_Gamma (by decide) (by norm_num) hγ
  rw [coe_cubeRootJCharacter, ← zpow_natCast, Nat.cast_ofNat, hε, inv_one, Units.val_one]

/-- `E₄ / η⁸` is invariant under the weight-zero slash action of `Γ(3)`. -/
theorem cubeRootJ_slash_zero_eq_of_mem_Gamma_three {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma 3) : cubeRootJ ∣[(0 : ℤ)] γ = cubeRootJ := by
  rw [cubeRootJ_slash_zero, cubeRootJCharacter_eq_one_of_mem_Gamma_three hγ, Units.val_one,
    one_smul]

/-- The character is trivial on `S`. -/
@[simp]
theorem cubeRootJCharacter_S : cubeRootJCharacter S = 1 := by
  ext
  rw [coe_cubeRootJCharacter, show 8 = 2 * 4 from rfl, pow_mul, etaMultiplier_S_sq]
  norm_num

/-- The character is trivial on the central element `-1`. -/
@[simp]
theorem cubeRootJCharacter_neg_one : cubeRootJCharacter (-1) = 1 := by
  ext
  rw [coe_cubeRootJCharacter, etaMultiplier_neg_one]
  norm_num

/-- The value of the character at `T` is `exp (-2 π i / 3)`. -/
theorem coe_cubeRootJCharacter_T :
    (cubeRootJCharacter T : ℂ) = cexp (-(2 * π * I / 3)) := by
  rw [coe_cubeRootJCharacter, etaMultiplier_T, ← Complex.exp_natCast_mul, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

/-- Translation by one multiplies `E₄ / η⁸` by the primitive cube root of unity
`exp (-2 π i / 3)`. -/
theorem cubeRootJ_T_smul (τ : ℍ) :
    cubeRootJ (T • τ) = cexp (-(2 * π * I / 3)) * cubeRootJ τ := by
  rw [cubeRootJ_smul, coe_cubeRootJCharacter_T]

/-- **The cubic character factors through `SL(2, ZMod 3)`.** Its value at `γ` is
`e^{-2π i ψ(γ) / 3}`, where `ψ(γ) ∈ ℤ/3ℤ` is the value of the character of order three
`TauCeti.sl2ZModThreeChar` at the reduction of `γ` modulo `3`. -/
theorem coe_cubeRootJCharacter_eq_stdAddChar (γ : SL(2, ℤ)) :
    (cubeRootJCharacter γ : ℂ) = ZMod.stdAddChar (-Multiplicative.toAdd (sl2ZModThreeChar
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) γ))) := by
  -- Both sides are characters of `SL(2, ℤ)` with values in `ℂ`, agreeing on `S` and `T`.
  have h : (Units.coeHom ℂ).comp cubeRootJCharacter = ZMod.stdAddChar.toMonoidHom.comp
      (invMonoidHom.comp (sl2ZModThreeChar.comp
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3))))) := by
    refine MonoidHom.eq_of_eqOn_dense _root_.SpecialLinearGroup.SL2Z_generators ?_
    rintro g (rfl | rfl)
    · simp
    · simp only [MonoidHom.comp_apply, Units.coeHom_apply, coe_cubeRootJCharacter_T,
        map_T_eq_sl2ZModThreeT, sl2ZModThreeChar_sl2ZModThreeT, invMonoidHom_apply,
        AddChar.toMonoidHom_apply, toAdd_inv, toAdd_ofAdd]
      rw [show (-1 : ZMod 3) = ((-1 : ℤ) : ZMod 3) by simp, ZMod.stdAddChar_coe]
      push_cast
      ring_nf
  simpa using DFunLike.congr_fun h γ

/-- The value of the character at `T` is nontrivial. -/
theorem cubeRootJCharacter_T_ne_one : cubeRootJCharacter T ≠ 1 := by
  intro h
  have hv := congrArg Units.val h
  rw [coe_cubeRootJCharacter_T, Units.val_one, Complex.exp_neg, inv_eq_one] at hv
  exact (Complex.isPrimitiveRoot_exp 3 (by norm_num)).ne_one (by norm_num) (by simpa using hv)

/-- The cubic character has exact order three. -/
theorem orderOf_cubeRootJCharacter : orderOf cubeRootJCharacter = 3 := by
  refine orderOf_eq_prime (MonoidHom.ext fun γ ↦ ?_) fun h ↦ ?_
  · rw [pow_apply, cubeRootJCharacter_pow_three, one_apply]
  · exact cubeRootJCharacter_T_ne_one (by simpa using DFunLike.congr_fun h T)

/-! ### Weak-form structure and the cusps -/

/-- At `i∞`, `E₄ / η⁸` grows no faster than `exp ((2 π / 3) Im τ)`. -/
theorem isBigO_cubeRootJ_exp_atImInfty :
    cubeRootJ =O[atImInfty] fun τ ↦ Real.exp ((2 * π / 3) * τ.im) := by
  have hE : (fun τ : ℍ ↦ E₄ τ) =O[atImInfty] fun _ ↦ (1 : ℝ) :=
    ModularFormClass.bdd_at_infty E₄
  convert hE.mul (isBigO_eta_zpow_atImInfty (-8)) using 1
  · ext τ
    rw [cubeRootJ_apply, div_eq_mul_inv, zpow_neg, zpow_ofNat]
  · ext τ
    rw [one_mul]
    congr 1
    ring

/-- `E₄ / η⁸` is a weak form of weight zero on the principal congruence subgroup `Γ(3)`. -/
theorem isWeakForm_cubeRootJ : IsWeakForm (CongruenceSubgroup.Gamma 3) 0 cubeRootJ where
  mdifferentiable := mdifferentiable_cubeRootJ
  slash_eq _ hγ := cubeRootJ_slash_zero_eq_of_mem_Gamma_three hγ
  exists_isBigO_exp γ := ⟨2 * π / 3, by
    rw [cubeRootJ_slash_zero]
    exact isBigO_cubeRootJ_exp_atImInfty.const_smul_left _⟩

/-- `E₄ / η⁸` is periodic under `τ ↦ τ + 3`, so it is a function of `q₃ = exp (2 π i τ / 3)`. -/
theorem periodic_cubeRootJ_comp_ofComplex : Function.Periodic (cubeRootJ ∘ ofComplex) 3 := by
  exact_mod_cast isWeakForm_cubeRootJ.periodic_level

/-- The cusp function of `E₄ / η⁸` in `q₃ = exp (2 π i τ / 3)` is meromorphic at `0`. -/
theorem meromorphicAt_cuspFunction_cubeRootJ : MeromorphicAt (cuspFunction 3 cubeRootJ) 0 := by
  exact_mod_cast isWeakForm_cubeRootJ.meromorphicAt_cuspFunction_level

/-- At every cusp, the cusp function of `E₄ / η⁸` in `q₃ = exp (2 π i τ / 3)` is meromorphic
at `0`. -/
theorem meromorphicAt_cuspFunction_cubeRootJ_slash (γ : SL(2, ℤ)) :
    MeromorphicAt (cuspFunction 3 (cubeRootJ ∣[(0 : ℤ)] γ)) 0 := by
  simpa only [CongruenceSubgroup.strictLevel_Gamma, Nat.cast_ofNat] using
    isWeakForm_cubeRootJ.meromorphicAt_cuspFunction_slash γ

/-! ### The integral expansion -/

/-- The natural-coefficient `q`-expansion `1 + 240 ∑ σ₃(n) qⁿ` of `E₄`. -/
def cubeRootJEisensteinSeries : ℕ⟦X⟧ :=
  1 + 240 * TauCeti.divisorSumSeries 3

/-- The natural power series `(1 + 240 ∑ σ₃(n) qⁿ) (∑ p(n) qⁿ)⁸`, where `p(n)` is the number of
partitions of `n`; `E₄ / η⁸` is `q₃⁻¹` times its value at `q`. -/
def cubeRootJIntegralSeries : ℕ⟦X⟧ :=
  cubeRootJEisensteinSeries * Nat.Partition.partCountGenFun 1 ^ 8

/-- The coefficient of `qⁿ` in `cubeRootJIntegralSeries`. In the cubic coordinate `q₃`, it is the
coefficient of `E₄ / η⁸` in degree `-1 + 3n`. -/
def cubeRootJCoeff (n : ℕ) : ℕ :=
  coeff n cubeRootJIntegralSeries

/-- The formal `q₃`-Laurent series `q₃⁻¹ ∑ cₙ q₃³ⁿ` of `E₄ / η⁸`, whose coefficient in degree
`-1 + 3n` is `cubeRootJCoeff n`; `laurentQExpansion_cubeRootJ_coeff` identifies it with the analytic
Laurent expansion. -/
def cubeRootJQ3Series : LaurentSeries ℕ :=
  HahnSeries.single (-1) 1 * LaurentSeries.expand ℕ 3 (cubeRootJIntegralSeries : LaurentSeries ℕ)

theorem coeff_cubeRootJEisensteinSeries (n : ℕ) :
    coeff n cubeRootJEisensteinSeries = if n = 0 then 1 else 240 * σ 3 n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cubeRootJEisensteinSeries, coeff_zero_eq_constantCoeff,
      TauCeti.constantCoeff_divisorSumSeries]
  · simp [cubeRootJEisensteinSeries, coeff_one, hn, TauCeti.coeff_divisorSumSeries]

theorem cubeRootJIntegralSeries_def :
    cubeRootJIntegralSeries = cubeRootJEisensteinSeries * Nat.Partition.partCountGenFun 1 ^ 8 := by
  rw [cubeRootJIntegralSeries]

theorem cubeRootJCoeff_def (n : ℕ) : cubeRootJCoeff n = coeff n cubeRootJIntegralSeries := by
  rw [cubeRootJCoeff]

/-- The coefficient in degree `-1 + 3n` is `cubeRootJCoeff n`. -/
theorem cubeRootJQ3Series_coeff (n : ℕ) :
    cubeRootJQ3Series.coeff (-1 + 3 * (n : ℤ)) = cubeRootJCoeff n := by
  rw [cubeRootJQ3Series, HahnSeries.coeff_single_mul, one_mul]
  convert LaurentSeries.coeff_expand_mul 3
    (cubeRootJIntegralSeries : LaurentSeries ℕ) (n : ℤ) using 1 <;>
    simp [cubeRootJCoeff]

/-- All degrees outside the congruence class `-1 mod 3` have zero coefficient. -/
theorem cubeRootJQ3Series_coeff_eq_zero_of_not_dvd {k : ℤ} (hk : ¬ (3 : ℤ) ∣ k + 1) :
    cubeRootJQ3Series.coeff k = 0 := by
  rw [cubeRootJQ3Series, HahnSeries.coeff_single_mul, one_mul]
  apply LaurentSeries.coeff_expand_of_not_dvd
  rwa [sub_neg_eq_add]

/-- The `q₃`-Laurent series has no terms below its leading degree `-1`. -/
theorem cubeRootJQ3Series_coeff_eq_zero_of_lt {k : ℤ} (hk : k < -1) :
    cubeRootJQ3Series.coeff k = 0 := by
  rw [cubeRootJQ3Series, HahnSeries.coeff_single_mul, one_mul]
  apply LaurentSeries.coeff_expand_of_lt_mul_order
  have h0 : (0 : ℤ) ≤ (cubeRootJIntegralSeries : LaurentSeries ℕ).order := by
    rw [PowerSeries.order_coe]
    exact Nat.cast_nonneg _
  have hk' : k - -1 < 0 := by omega
  exact hk'.trans_le (by positivity)

/-- Every coefficient of the integral series for `E₄ / η⁸` is a positive natural number. -/
theorem cubeRootJCoeff_pos (n : ℕ) : 0 < cubeRootJCoeff n := by
  have he : 0 < coeff n cubeRootJEisensteinSeries := by
    rw [coeff_cubeRootJEisensteinSeries]
    split_ifs with hn
    · exact Nat.one_pos
    · exact Nat.mul_pos (by norm_num) (ArithmeticFunction.sigma_pos 3 n hn)
  have hp : coeff 0 (Nat.Partition.partCountGenFun (1 : ℕ) ^ 8) = 1 := by
    rw [coeff_zero_eq_constantCoeff, map_pow, Nat.Partition.constantCoeff_partCountGenFun,
      one_pow]
  rw [cubeRootJCoeff, cubeRootJIntegralSeries, coeff_mul]
  refine (Nat.mul_pos he (hp ▸ Nat.one_pos)).trans_le ?_
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ ↦ coeff p.1 cubeRootJEisensteinSeries *
      coeff p.2 (Nat.Partition.partCountGenFun (1 : ℕ) ^ 8))
    (fun _ _ ↦ Nat.zero_le _) (mem_antidiagonal.mpr (add_zero n) : (n, 0) ∈ antidiagonal n)

/-- After casting to `ℂ`, the natural Eisenstein factor is the `q`-expansion of `E₄`. -/
theorem map_cubeRootJEisensteinSeries :
    cubeRootJEisensteinSeries.map (Nat.castRingHom ℂ) = qExpansion 1 E₄ := by
  rw [qExpansion_E₄_eq]
  ext n
  rw [coeff_map, coeff_cubeRootJEisensteinSeries]
  split_ifs with hn
  · simp [hn]
  · simp [hn, TauCeti.coeff_divisorSumSeries, map_ofNat]

/-- The complex cast of the integral series is the `q`-expansion of `E₄` times the eighth power
of the partition series. -/
theorem map_cubeRootJIntegralSeries :
    cubeRootJIntegralSeries.map (Nat.castRingHom ℂ) =
      qExpansion 1 E₄ * Nat.Partition.partCountGenFun (1 : ℂ) ^ 8 := by
  rw [cubeRootJIntegralSeries, map_mul, map_pow, map_cubeRootJEisensteinSeries,
    Nat.Partition.map_partCountGenFun, map_one]

/-! ### The analytic expansion -/

/- The two power lemmas below are also added publicly to `RingTheory/PowerSeries/EvalAt.lean` by
the open pull request #62245; they stay private here to avoid a second public copy, and should be
replaced by the public ones once that lands. -/
private theorem summable_norm_coeff_pow_smul_pow' {f : ℂ⟦X⟧} {b : ℂ}
    (hf : Summable fun n ↦ ‖coeff n f • b ^ n‖) :
    ∀ k : ℕ, Summable fun n ↦ ‖coeff n (f ^ k) • b ^ n‖
  | 0 => summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      rw [Finset.mem_singleton] at hn
      simp [coeff_one, hn]
  | k + 1 => by
      rw [pow_succ]
      exact summable_norm_coeff_mul_smul_pow (summable_norm_coeff_pow_smul_pow' hf k) hf

private theorem evalAt_pow_of_summable_norm' {f : ℂ⟦X⟧} {b : ℂ}
    (hf : Summable fun n ↦ ‖coeff n f • b ^ n‖) :
    ∀ k : ℕ, (f ^ k).evalAt b = f.evalAt b ^ k
  | 0 => by rw [pow_zero, pow_zero, evalAt_one]
  | k + 1 => by
      rw [pow_succ, evalAt_mul_of_summable_norm (summable_norm_coeff_pow_smul_pow' hf k) hf,
        evalAt_pow_of_summable_norm' hf k, pow_succ]

/-- At `q = exp (2 π i τ)`, the natural coefficients of the integral series sum to
`E₄(τ) P(q)⁸`, where `P` is the partition generating function. -/
theorem hasSum_cubeRootJCoeff (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (cubeRootJCoeff n : ℂ) * qParam 1 τ ^ n)
      (E₄ τ * TauCeti.partitionGenFun (qParam 1 τ) ^ 8) := by
  have hq : ‖qParam 1 (τ : ℂ)‖ < 1 := by simpa using norm_qParam_lt_one 1 τ
  have he := (hasSum_qExpansion_of_norm_lt one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
    (ModularFormClass.holo E₄) (ModularFormClass.bdd_at_infty E₄) hq).summable.norm
  have hp := TauCeti.summable_norm_coeff_partCountGenFun_smul_pow hq
  have hE : (qExpansion 1 E₄).evalAt (qParam 1 τ) = E₄ τ := by
    have h₁ := hasSum_evalAt_of_summable_norm he
    have h₂ := hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL τ
    exact h₁.unique h₂
  have hP : (Nat.Partition.partCountGenFun (1 : ℂ)).evalAt (qParam 1 τ) =
      TauCeti.partitionGenFun (qParam 1 τ) := by
    have h₁ := hasSum_evalAt_of_summable_norm hp
    have h₂ := TauCeti.hasSum_partitionGenFun hq
    refine h₁.unique (h₂.congr_fun fun n ↦ ?_)
    simp [Nat.Partition.coeff_partCountGenFun]
  have hp8 := summable_norm_coeff_pow_smul_pow' hp 8
  have hm : Summable fun n ↦
      ‖coeff n (qExpansion 1 E₄ * Nat.Partition.partCountGenFun (1 : ℂ) ^ 8) • qParam 1 τ ^ n‖ :=
    summable_norm_coeff_mul_smul_pow he hp8
  have h : HasSum
      (fun n ↦ coeff n (qExpansion 1 E₄ * Nat.Partition.partCountGenFun (1 : ℂ) ^ 8) •
        qParam 1 τ ^ n)
      ((qExpansion 1 E₄ * Nat.Partition.partCountGenFun (1 : ℂ) ^ 8).evalAt (qParam 1 τ)) :=
    hasSum_evalAt_of_summable_norm hm
  rw [evalAt_mul_of_summable_norm he hp8, evalAt_pow_of_summable_norm' hp 8, hE, hP] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← map_cubeRootJIntegralSeries, coeff_map, smul_eq_mul, cubeRootJCoeff,
    eq_natCast]

/-- `E₄ / η⁸` is `q₃⁻¹ = exp (-2 π i τ / 3)` times `E₄(τ) P(q)⁸`, where `q = exp (2 π i τ)` and
`P` is the partition generating function. -/
theorem cubeRootJ_eq_mul_partitionGenFun (τ : ℍ) :
    cubeRootJ τ = (qParam 3 τ)⁻¹ * (E₄ τ * TauCeti.partitionGenFun (qParam 1 τ) ^ 8) := by
  have hq : ‖qParam 1 (τ : ℂ)‖ < 1 := by simpa using norm_qParam_lt_one 1 τ
  have hPφ := TauCeti.partitionGenFun_mul_eulerFunction hq
  have heta : η τ ^ 8 = qParam 3 τ * eulerFunction (qParam 1 τ) ^ 8 := by
    simpa using eta_div_pow_eq_qParam_mul_eulerFunction_pow zero_le_one (a := 3) (b := 8)
      (by norm_num) τ
  rw [cubeRootJ_apply, heta, eq_inv_of_mul_eq_one_left hPφ, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- The natural coefficients sum to `q₃ · (E₄ / η⁸)` at `q = exp (2 π i τ)`. -/
theorem hasSum_cubeRootJCoeff_qParam_one (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (cubeRootJCoeff n : ℂ) * qParam 1 τ ^ n)
      (qParam 3 τ * cubeRootJ τ) := by
  rw [cubeRootJ_eq_mul_partitionGenFun, ← mul_assoc, mul_inv_cancel₀ (qParam_ne_zero _), one_mul]
  exact hasSum_cubeRootJCoeff τ

/-- The Laurent expansion of `E₄ / η⁸` in `q₃ = exp (2 π i τ / 3)`: its coefficient in degree
`-1 + 3n` is `cubeRootJCoeff n`, and all other coefficients vanish. -/
theorem hasSum_cubeRootJCoeff_qParam_three (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (cubeRootJCoeff n : ℂ) * qParam 3 τ ^ (-1 + 3 * (n : ℤ)))
      (cubeRootJ τ) := by
  have h := (hasSum_cubeRootJCoeff_qParam_one τ).mul_left (qParam 3 τ)⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ (qParam_ne_zero _), one_mul] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← TauCeti.Periodic.qParam_nat_mul_pow (m := 3) (h := 1) (by norm_num), Nat.cast_ofNat,
    mul_one, zpow_add₀ (qParam_ne_zero _), zpow_neg_one, zpow_mul, zpow_ofNat, zpow_natCast]
  ring

/-! ### The Laurent expansion at the cusp -/

/-- `q₃ · (E₄ / η⁸)` tends to `1` at `i∞`: the principal part of `E₄ / η⁸` at the cusp is
`q₃⁻¹`. -/
theorem tendsto_qParam_three_mul_cubeRootJ_atImInfty :
    Tendsto (fun τ : ℍ ↦ qParam 3 τ * cubeRootJ τ) atImInfty (𝓝 1) := by
  have hP : Tendsto (fun τ : ℍ ↦ TauCeti.partitionGenFun (qParam 1 τ)) atImInfty (𝓝 1) :=
    TauCeti.tendsto_partitionGenFun_zero.comp (qParam_tendsto_atImInfty one_pos)
  have h := (EisensteinSeries.tendsto_E_atImInfty (k := 4)).mul (hP.pow 8)
  rw [one_pow, mul_one] at h
  refine h.congr fun τ ↦ ?_
  rw [cubeRootJ_eq_mul_partitionGenFun, ← mul_assoc, mul_inv_cancel₀ (qParam_ne_zero _), one_mul]

private theorem periodic_qParam_three_mul_cubeRootJ :
    Function.Periodic ((fun τ : ℍ ↦ qParam 3 τ * cubeRootJ τ) ∘ ofComplex) 3 := by
  simpa using (TauCeti.UpperHalfPlane.periodic_qParam_comp_ofComplex (h := 3)).mul
    periodic_cubeRootJ_comp_ofComplex

private theorem analyticAt_cuspFunction_qParam_three_mul_cubeRootJ :
    AnalyticAt ℂ (cuspFunction 3 fun τ : ℍ ↦ qParam 3 τ * cubeRootJ τ) 0 :=
  analyticAt_cuspFunction_zero (by norm_num) (by exact_mod_cast periodic_qParam_three_mul_cubeRootJ)
    ((Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe).mul
      mdifferentiable_cubeRootJ)
    (tendsto_qParam_three_mul_cubeRootJ_atImInfty.isBigO_one ℝ)

/-- The `q₃`-expansion of `q₃ · (E₄ / η⁸)` has coefficient `cubeRootJQ3Series.coeff (n - 1)` in
degree `n`. -/
private theorem coeff_qExpansion_qParam_three_mul_cubeRootJ (n : ℕ) :
    coeff n (qExpansion 3 fun τ : ℍ ↦ qParam 3 τ * cubeRootJ τ) =
      (cubeRootJQ3Series.coeff ((n : ℤ) - 1) : ℂ) := by
  refine (qExpansion_coeff_unique (c := fun m : ℕ ↦ (cubeRootJQ3Series.coeff ((m : ℤ) - 1) : ℂ))
    (by norm_num) analyticAt_cuspFunction_qParam_three_mul_cubeRootJ (fun τ ↦ ?_) n).symm
  refine ((TauCeti.hasSum_ite_dvd_iff (d := (3 : ℕ)) (by decide)
    (fun m ↦ (cubeRootJQ3Series.coeff ((m : ℤ) - 1) : ℂ) • qParam 3 τ ^ m) _).mp
    ((hasSum_cubeRootJCoeff_qParam_one τ).congr_fun fun n ↦ ?_)).congr_fun fun m ↦ ?_
  · rw [Nat.cast_mul, Nat.cast_ofNat, sub_eq_neg_add, cubeRootJQ3Series_coeff,
      smul_eq_mul, ← TauCeti.Periodic.qParam_nat_mul_pow (m := 3) (h := 1) (by norm_num),
      Nat.cast_ofNat, mul_one, pow_mul]
  · by_cases hm : 3 ∣ m
    · rw [ite_eq_left hm]
    · have hk : ¬ (3 : ℤ) ∣ (m : ℤ) - 1 + 1 := by
        rw [sub_add_cancel]
        exact fun h ↦ hm (Int.natCast_dvd_natCast.mp h)
      rw [ite_eq_right hm, cubeRootJQ3Series_coeff_eq_zero_of_not_dvd hk, Nat.cast_zero, zero_smul]

/-- The Laurent expansion of `E₄ / η⁸` in `q₃ = exp (2 π i τ / 3)` is the complex cast of the
formal Laurent series `cubeRootJQ3Series`. -/
theorem laurentQExpansion_cubeRootJ_coeff (k : ℤ) :
    (UpperHalfPlane.laurentQExpansion 3 cubeRootJ).coeff k = (cubeRootJQ3Series.coeff k : ℂ) := by
  have han : AnalyticAt ℂ (cuspFunction 3 fun τ : ℍ ↦ qParam 3 τ ^ 1 * cubeRootJ τ) 0 := by
    simpa only [pow_one] using analyticAt_cuspFunction_qParam_three_mul_cubeRootJ
  rw [UpperHalfPlane.laurentQExpansion_eq_of_analyticAt_qParam_pow_mul (by norm_num) han,
    HahnSeries.coeff_single_mul, one_mul, Nat.cast_one, sub_neg_eq_add]
  rcases lt_or_ge (k + 1) 0 with hk | hk
  · rw [PowerSeries.coeff_coe, ite_eq_left hk, cubeRootJQ3Series_coeff_eq_zero_of_lt (by omega),
      Nat.cast_zero]
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk
    rw [hn, PowerSeries.coeff_coe, ite_eq_right (by omega), Int.natAbs_natCast]
    simp_rw [pow_one]
    rw [coeff_qExpansion_qParam_three_mul_cubeRootJ, show (n : ℤ) - 1 = k by omega]

/-- `E₄ / η⁸ · Δ = E₄ η¹⁶` is a weak form of weight `12` on `Γ(3)`. -/
theorem isWeakForm_cubeRootJ_mul_discriminant :
    IsWeakForm (CongruenceSubgroup.Gamma 3) 12 (cubeRootJ * _root_.ModularForm.discriminant) := by
  simpa using isWeakForm_cubeRootJ.mul (isWeakForm_discriminant.mono le_top)

/-! ### Initial coefficients -/

@[simp] theorem cubeRootJCoeff_zero : cubeRootJCoeff 0 = 1 := by
  norm_num [cubeRootJCoeff, cubeRootJIntegralSeries, cubeRootJEisensteinSeries, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Nat.Partition.coeff_partCountGenFun,
    TauCeti.coeff_divisorSumSeries, Fintype.card_unique]

@[simp] theorem cubeRootJCoeff_one : cubeRootJCoeff 1 = 248 := by
  norm_num [cubeRootJCoeff, cubeRootJIntegralSeries, cubeRootJEisensteinSeries, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Nat.Partition.coeff_partCountGenFun,
    TauCeti.coeff_divisorSumSeries, Fintype.card_unique]

@[simp] theorem cubeRootJCoeff_two : cubeRootJCoeff 2 = 4124 := by
  norm_num [cubeRootJCoeff, cubeRootJIntegralSeries, cubeRootJEisensteinSeries, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Nat.Partition.coeff_partCountGenFun,
    TauCeti.coeff_divisorSumSeries, Fintype.card_unique, Nat.Partition.card_two,
    ArithmeticFunction.sigma_apply, Nat.prime_two.divisors]

@[simp] theorem cubeRootJCoeff_three : cubeRootJCoeff 3 = 34752 := by
  norm_num [cubeRootJCoeff, cubeRootJIntegralSeries, cubeRootJEisensteinSeries, pow_succ,
    PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Nat.Partition.coeff_partCountGenFun,
    TauCeti.coeff_divisorSumSeries, Fintype.card_unique, Nat.Partition.card_two,
    Nat.Partition.card_three, ArithmeticFunction.sigma_apply, Nat.prime_two.divisors,
    Nat.prime_three.divisors]

/-- The leading coefficient in the cubic coordinate `q₃` is one. -/
@[simp] theorem cubeRootJQ3Series_coeff_neg_one : cubeRootJQ3Series.coeff (-1) = 1 := by
  simpa using cubeRootJQ3Series_coeff 0

/-- The coefficient of `q₃²` is 248. -/
@[simp] theorem cubeRootJQ3Series_coeff_two : cubeRootJQ3Series.coeff 2 = 248 := by
  simpa using cubeRootJQ3Series_coeff 1

/-- The coefficient of `q₃⁵` is 4124. -/
@[simp] theorem cubeRootJQ3Series_coeff_five : cubeRootJQ3Series.coeff 5 = 4124 := by
  simpa using cubeRootJQ3Series_coeff 2

/-- The coefficient of `q₃⁸` is 34752. -/
@[simp] theorem cubeRootJQ3Series_coeff_eight : cubeRootJQ3Series.coeff 8 = 34752 := by
  simpa using cubeRootJQ3Series_coeff 3

/-! ### Uniqueness -/

/-- A holomorphic function with the same `SL(2, ℤ)` character as `E₄ / η⁸`, whose difference from
`E₄ / η⁸` is bounded at `i∞`, is equal to `E₄ / η⁸`. -/
theorem eq_cubeRootJ_of_isBoundedAtImInfty_sub {G : ℍ → ℂ} (hGhol : MDiff G)
    (hG : ∀ (γ : SL(2, ℤ)) (τ : ℍ), G (γ • τ) = (cubeRootJCharacter γ : ℂ) * G τ)
    (hbdd : IsBoundedAtImInfty (G - cubeRootJ)) :
    G = cubeRootJ := by
  set d : ℍ → ℂ := G - cubeRootJ with hd
  have hdsmul (γ : SL(2, ℤ)) (τ : ℍ) : d (γ • τ) = (cubeRootJCharacter γ : ℂ) * d τ := by
    rw [hd, Pi.sub_apply, Pi.sub_apply, hG, cubeRootJ_smul, mul_sub]
  have hdslash := slash_zero_eq_of_smul hdsmul
  have hdweak : IsWeakForm (CongruenceSubgroup.Gamma 3) 0 d :=
    { mdifferentiable := hGhol.sub mdifferentiable_cubeRootJ
      slash_eq := fun γ hγ ↦ by
        rw [hdslash, cubeRootJCharacter_eq_one_of_mem_Gamma_three hγ, Units.val_one, one_smul]
      exists_isBigO_exp := fun γ ↦ ⟨0, by
        simp only [hdslash, zero_mul, Real.exp_zero]
        exact hbdd.const_smul_left _⟩ }
  obtain ⟨D, hD⟩ := exists_modularForm_coe_eq_iff.mpr ⟨hdweak, fun γ ↦ by
    simpa only [hdslash, IsBoundedAtImInfty, Filter.BoundedAtFilter] using
      hbdd.const_smul_left (cubeRootJCharacter γ : ℂ)⟩
  obtain ⟨c, hc⟩ := D.eq_const_of_weight_zero
  have hdconst (τ : ℍ) : d τ = c := by rw [← hD]; exact congrFun hc τ
  have hc0 : c = 0 := by
    have hcT : ((cubeRootJCharacter T : ℂ) - 1) * c = 0 := by
      have := hdsmul T UpperHalfPlane.I
      rw [hdconst, hdconst] at this
      linear_combination -this
    refine (mul_eq_zero.mp hcT).resolve_left (sub_ne_zero.mpr fun h ↦ ?_)
    exact cubeRootJCharacter_T_ne_one (Units.ext h)
  ext τ
  exact sub_eq_zero.mp ((hdconst τ).trans hc0)

end TauCeti.ModularForm
