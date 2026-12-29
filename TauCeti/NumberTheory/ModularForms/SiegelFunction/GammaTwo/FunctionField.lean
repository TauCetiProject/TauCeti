/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear
public import TauCeti.NumberTheory.ModularForms.SiegelFunction.GammaTwo.Basic
import TauCeti.Algebra.QuadraticAlgebra.UnitMatrix
import TauCeti.Data.ZMod.Units
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Value.QuadraticConjugate
import TauCeti.NumberTheory.ModularForms.SiegelFunction.FunctionField

/-!
# `γ₂` as a modular function of level six, and its values at quadratic points

The cube root `γ₂ = (g₀¹² + 16) / g₀⁴` of `j`, with `g₀ = g_{(0, 1/2)}`
(`TauCeti.ModularForm.gammaTwo`), is a modular function with Fourier coefficients in `ℚ`. Since
`g₀⁴ = g_{(0, 3/6)}⁴` is a Siegel modular unit of level `6` lying in `F_6`, the field of modular
functions of level `6` with Fourier coefficients in `ℚ(ζ₆)`, so is `γ₂`
(`TauCeti.ModularForm.gammaTwoModularFunction`). Its conjugates under `GL(2, ℤ/6ℤ)` are computed
from the transformation law `γ₂(γ τ) = e^{-2π i ψ(γ) / 3} γ₂(τ)` of
`TauCeti.ModularForm.gammaTwo_smul`, where `ψ = TauCeti.sl2ZModThreeChar` is the character of order
three of `SL(2, ℤ/3ℤ)`, and from the invariance of `g₀⁴` under the coefficient action of
`diag(1, d)`: a matrix `γ` fixes `γ₂` exactly when `ψ` vanishes on the reduction modulo `3` of the
special linear factor of `γ`
(`TauCeti.ModularForm.unop_modularFunctionFieldGLAction_gammaTwoModularFunction_eq_iff`).

At a point `τ ∈ ℍ` with `τ² + B τ + C = 0`, the automorphisms of `ℂ` fixing `τ` and `j(τ)` act on
the values at `τ` through the multiplication matrices `!![t - B s, -C s; s, t]` modulo `6`
(`TauCeti.exists_mem_periodMatrixGroup_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq`).
When `3 ∣ B` and `3 ∤ C`, the character `ψ` vanishes on all of them, so `γ₂(τ)` lies in every
subfield of `ℂ` containing `τ` and `j(τ)` (`TauCeti.ModularForm.gammaTwo_mem_of_quadratic`). For
the CM point `τ_D` of an imaginary quadratic field of discriminant `D` this applies exactly when
`3 ∤ D`: it is Weber's theorem that `γ₂(τ_D)` lies in the ring class field `K(j(τ_D))`, a step of
Heegner's and Stark's proof of the class number one theorem.

Both hypotheses are needed. At `τ = √-3`, a root of `X² + 3`, one has `j(τ) = 54000 = 2 · 30³`, so
`γ₂(τ) = 30 ∛2` does not lie in `ℚ(√-3)`. At `τ = (-1 + √-7) / 2`, a root of `X² + X + 2`, the
value `γ₂(τ) = e^{-2π i / 3} γ₂(τ - 1) = -15 e^{-2π i / 3}` does not lie in `ℚ(√-7)`.

## Main definitions and results

* `TauCeti.ModularForm.siegelZeroHalfPowFourModularFunction`: `g₀⁴` as an element of `F_6`, with
  value `g₀(τ)⁴` at the orbit of `τ`
  (`TauCeti.ModularForm.siegelZeroHalfPowFourModularFunction_apply_ofQuotient`) and fixed by
  `diag(1, d)`
  (`TauCeti.ModularForm.modularFunctionFieldDiagAction_siegelZeroHalfPowFourModularFunction`).
* `TauCeti.ModularForm.gammaTwoModularFunction`: `γ₂` as an element of `F_6`, with value
  `γ₂(τ)` at the orbit of `τ` (`TauCeti.ModularForm.gammaTwoModularFunction_apply_ofQuotient`).
* `TauCeti.ModularForm.coe_unop_modularFunctionFieldActionZMod_gammaTwoModularFunction`: the
  conjugates of `γ₂` under `SL(2, ℤ/6ℤ)`.
* `TauCeti.ModularForm.modularFunctionFieldDiagAction_gammaTwoModularFunction`: `diag(1, d)` fixes
  `γ₂`.
* `TauCeti.ModularForm.unop_modularFunctionFieldGLAction_gammaTwoModularFunction_eq_iff`: the
  stabilizer of `γ₂` in `GL(2, ℤ/6ℤ)`.
* `TauCeti.ModularForm.gammaTwo_mem_of_quadratic`: `γ₂(τ) ∈ K(j(τ))` when `3 ∣ B` and `3 ∤ C`.

## References

* H. Weber, *Lehrbuch der Algebra*, Band III, §125 (`γ₂(τ) ∈ ℚ(j(τ))` for suitably normalized
  quadratic `τ`).
* D. A. Cox, *Primes of the Form x² + ny²*, Theorem 12.2 and §12.B.
* H. M. Stark, *On the “gap” in a theorem of Heegner*, J. Number Theory 1 (1969), 16–27.
-/

public section

open CongruenceSubgroup MulOpposite QuadraticAlgebra Subgroup.CompactifiedQuotient
open TauCeti.RiemannSurface
open Matrix.GeneralLinearGroup (det)
open scoped MatrixGroups

namespace TauCeti.ModularForm

/-! ### `g₀⁴` as a Siegel modular unit of level six -/

/-- The numerator `(0, 3)` with exponent `4` satisfies the Kubert–Lang conditions of level `6`. -/
private theorem isSiegelUnitData_zero_three :
    IsSiegelUnitData 6 Finset.univ (fun _ : Unit ↦ ![0, 3]) fun _ ↦ 4 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- **`g₀⁴` as a modular function of level `6`**: the Siegel modular unit `g_{(0, 3/6)}⁴` of level
`6`, as an element of `F_6`. It equals `g₀⁴` for `g₀ = g_{(0, 1/2)}`
(`TauCeti.ModularForm.siegelZeroHalfPowFourModularFunction_apply_ofQuotient`). -/
noncomputable def siegelZeroHalfPowFourModularFunction : modularFunctionField 6 :=
  ⟨siegelMeromorphicFunction 6 Finset.univ (fun _ : Unit ↦ ![0, 3]) fun _ ↦ 4,
    siegelMeromorphicFunction_mem_modularFunctionField_of_two_mul_dvd (by simp)⟩

/-- The value of `TauCeti.ModularForm.siegelZeroHalfPowFourModularFunction` at the orbit of `τ` is
`g₀(τ)⁴` for `g₀ = g_{(0, 1/2)}`. -/
@[simp]
theorem siegelZeroHalfPowFourModularFunction_apply_ofQuotient (τ : UpperHalfPlane) :
    (siegelZeroHalfPowFourModularFunction :
        MeromorphicFunction ((Gamma 6).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = (siegelFunction ![0, 1 / 2] τ ^ 4 : ℂ) := by
  rw [siegelZeroHalfPowFourModularFunction,
    siegelMeromorphicFunction_ofQuotient_mk isSiegelUnitData_zero_three]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
  have hr : (fun j ↦ ((![(0 : ℤ), 3] j : ℤ) : ℝ) / ((6 : ℕ) : ℝ)) = ![0, 1 / 2] := by
    funext j
    fin_cases j <;> norm_num
  rw [hr, zpow_ofNat]

/-- **`diag(1, d)` fixes `g₀⁴`**: the Fourier coefficients of `g₀⁴` are rational. -/
@[simp]
theorem modularFunctionFieldDiagAction_siegelZeroHalfPowFourModularFunction (d : (ZMod 6)ˣ) :
    modularFunctionFieldDiagAction 6 d siegelZeroHalfPowFourModularFunction =
      siegelZeroHalfPowFourModularFunction := by
  -- `diag(1, d)` sends `g_{(0, 3/6)}⁴` to `g_{(0, 3e/6)}⁴` for an odd lift `e` of `d`, and
  -- `g_{(0, 1/2 + k)} = ± g_{(0, 1/2)}` for every integer `k`.
  obtain ⟨_, hcop, ⟨k, rfl⟩, rfl⟩ := ZMod.exists_odd_unitOfCoprime_eq d
  have he : (((2 * k + 1 : ℕ) : ℤ) : ZMod 6) = ZMod.unitOfCoprime (2 * k + 1) hcop := by
    simp [ZMod.coe_unitOfCoprime]
  have h' := (isSiegelUnitData_diag_iff (d := ((2 * k + 1 : ℕ) : ℤ))
    (Nat.isCoprime_iff_coprime.mpr hcop)).mpr isSiegelUnitData_zero_three
  apply Subtype.ext
  rw [siegelZeroHalfPowFourModularFunction,
    coe_modularFunctionFieldDiagAction_siegelMeromorphicFunction he (by simp [parity_simps])]
  refine meromorphicFunction_ext fun τ ↦ ?_
  rw [siegelMeromorphicFunction_ofQuotient_mk h',
    siegelMeromorphicFunction_ofQuotient_mk isSiegelUnitData_zero_three]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
  congr 1
  have hv : (fun j ↦ ((![![(0 : ℤ), 3] 0, ((2 * k + 1 : ℕ) : ℤ) * ![(0 : ℤ), 3] 1] j : ℤ) : ℝ) /
      ((6 : ℕ) : ℝ)) = (fun j ↦ ((![(0 : ℤ), 3] j : ℤ) : ℝ) / ((6 : ℕ) : ℝ)) +
      fun j ↦ ((![0, (k : ℤ)] j : ℤ) : ℝ) := by
    funext j
    fin_cases j
    · simp
    · simp
      ring
  rw [hv, siegelFunction_add_intCast _ _ τ.im_pos]
  simp [mul_pow, ← pow_mul, Even.neg_one_pow (⟨2 * k, by ring⟩ : Even (k * 4))]

/-! ### `γ₂` as an element of `F_6` -/

/-- **`γ₂` as a modular function of level `6`**: the element `(g₀¹² + 16) / g₀⁴` of `F_6`, where
`g₀⁴ = g_{(0, 3/6)}⁴` is a Siegel modular unit of level `6`. Its value at the orbit of `τ` is
`γ₂(τ)` (`TauCeti.ModularForm.gammaTwoModularFunction_apply_ofQuotient`). -/
noncomputable def gammaTwoModularFunction : modularFunctionField 6 :=
  (siegelZeroHalfPowFourModularFunction ^ 3 + 16) / siegelZeroHalfPowFourModularFunction

/-- The value of `TauCeti.ModularForm.gammaTwoModularFunction` at the orbit of `τ` is `γ₂(τ)`. -/
@[simp]
theorem gammaTwoModularFunction_apply_ofQuotient (τ : UpperHalfPlane) :
    (gammaTwoModularFunction :
        MeromorphicFunction ((Gamma 6).map sl2zToPSL2R).CompactifiedQuotient)
        (ofQuotient (Quotient.mk _ τ)) = (gammaTwo τ : ℂ) := by
  have hG := siegelZeroHalfPowFourModularFunction_apply_ofQuotient τ
  have h16 : (16 : MeromorphicFunction ((Gamma 6).map sl2zToPSL2R).CompactifiedQuotient)
      (ofQuotient (Quotient.mk _ τ)) = ((16 : ℂ) : OnePoint ℂ) := by
    rw [← map_ofNat (algebraMap ℂ (MeromorphicFunction _)) 16,
      MeromorphicFunction.coe_algebraMap]
  have h0 : siegelFunction ![0, 1 / 2] τ ^ 4 ≠ 0 :=
    pow_ne_zero 4 (siegelFunction_ne_zero_of_apply_eq_half (i := 1) (by simp) τ.im_pos)
  have hcoe : (gammaTwoModularFunction :
      MeromorphicFunction ((Gamma 6).map sl2zToPSL2R).CompactifiedQuotient) =
      ((siegelZeroHalfPowFourModularFunction :
        MeromorphicFunction ((Gamma 6).map sl2zToPSL2R).CompactifiedQuotient) ^ 3 + 16) /
        (siegelZeroHalfPowFourModularFunction :
          MeromorphicFunction ((Gamma 6).map sl2zToPSL2R).CompactifiedQuotient) := by
    simp [gammaTwoModularFunction, ← map_ofNat (modularFunctionField 6).subtype 16]
  rw [hcoe, MeromorphicFunction.div_apply_of_eq_coe
      (MeromorphicFunction.add_apply_of_eq_coe (MeromorphicFunction.pow_apply_of_eq_coe hG 3) h16)
      hG h0, gammaTwo_eq_siegelFunction_zero_half]
  congr 2
  ring

/-- **`diag(1, d)` fixes `γ₂`**: the Fourier coefficients of `γ₂` are rational. -/
@[simp]
theorem modularFunctionFieldDiagAction_gammaTwoModularFunction (d : (ZMod 6)ˣ) :
    modularFunctionFieldDiagAction 6 d gammaTwoModularFunction = gammaTwoModularFunction := by
  rw [gammaTwoModularFunction, map_div₀, map_add, map_pow, map_ofNat,
    modularFunctionFieldDiagAction_siegelZeroHalfPowFourModularFunction]

/-- **The conjugates of `γ₂` under `SL(2, ℤ/6ℤ)`.** The fractional linear action of
`g ∈ SL(2, ℤ/6ℤ)` multiplies `γ₂` by `e^{-2π i ψ(g) / 3}`, where `ψ(g)` is the value of the
character `TauCeti.sl2ZModThreeChar` at the reduction of `g` modulo `3`. -/
theorem coe_unop_modularFunctionFieldActionZMod_gammaTwoModularFunction (g : SL(2, ZMod 6)) :
    (unop (modularFunctionFieldActionZMod 6 g) gammaTwoModularFunction :
        MeromorphicFunction ((Gamma 6).map sl2zToPSL2R).CompactifiedQuotient) =
      algebraMap ℂ _ (ZMod.stdAddChar (-Multiplicative.toAdd (sl2ZModThreeChar
        (Matrix.SpecialLinearGroup.map (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)) g)))) *
        gammaTwoModularFunction := by
  obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := 6) g
  have hmap : Matrix.SpecialLinearGroup.map (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3))
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 6)) γ) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 3)) γ := by
    ext i j
    simp
  rw [coe_unop_modularFunctionFieldActionZMod_apply, modularFunctionActionZMod_map, hmap]
  refine meromorphicFunction_ext fun τ ↦ ?_
  rw [modularFunctionAction_apply_ofQuotient, gammaTwoModularFunction_apply_ofQuotient,
    MeromorphicFunction.mul_apply_of_eq_coe
      (congrFun (MeromorphicFunction.coe_algebraMap _) _)
      (gammaTwoModularFunction_apply_ofQuotient τ), gammaTwo_smul,
    coe_cubeRootJCharacter_eq_stdAddChar]

/-- `γ₂` is not zero in `F_6`: it does not vanish at `i`, where `γ₂(i)³ = j(i) = 1728`. -/
private theorem gammaTwoModularFunction_ne_zero : gammaTwoModularFunction ≠ 0 := by
  intro h
  have hI := gammaTwoModularFunction_apply_ofQuotient UpperHalfPlane.I
  rw [h, ZeroMemClass.coe_zero, MeromorphicFunction.coe_zero] at hI
  have hj := gammaTwo_pow_three UpperHalfPlane.I
  rw [← OnePoint.coe_injective hI, zero_pow three_ne_zero, j_I] at hj
  norm_num at hj

/-- **The stabilizer of `γ₂` in `GL(2, ℤ/6ℤ)`.** A matrix `γ ∈ GL(2, ℤ/6ℤ)` fixes `γ₂` exactly
when the character `TauCeti.sl2ZModThreeChar` is trivial on the reduction modulo `3` of its special
linear factor. -/
theorem unop_modularFunctionFieldGLAction_gammaTwoModularFunction_eq_iff
    (γ : GL (Fin 2) (ZMod 6)) :
    unop (modularFunctionFieldGLAction 6 γ) gammaTwoModularFunction = gammaTwoModularFunction ↔
      sl2ZModThreeChar (Matrix.SpecialLinearGroup.map
        (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)) γ.slFactor) = 1 := by
  -- `diag(1, det γ)` fixes `γ₂`, so `γ` fixes `γ₂` exactly when its special linear factor does.
  have hdiag : unop (modularFunctionFieldGLAction 6 γ) gammaTwoModularFunction =
      gammaTwoModularFunction ↔
      unop (modularFunctionFieldActionZMod 6 γ.slFactor) gammaTwoModularFunction =
        gammaTwoModularFunction := by
    rw [unop_modularFunctionFieldGLAction_apply]
    nth_rw 2 [← modularFunctionFieldDiagAction_gammaTwoModularFunction (det γ)]
    exact (modularFunctionFieldDiagAction 6 (det γ)).injective.eq_iff
  have hne : (gammaTwoModularFunction :
      MeromorphicFunction ((Gamma 6).map sl2zToPSL2R).CompactifiedQuotient) ≠ 0 := by
    exact_mod_cast gammaTwoModularFunction_ne_zero
  rw [hdiag, ← Subtype.coe_inj, coe_unop_modularFunctionFieldActionZMod_gammaTwoModularFunction,
    mul_eq_right₀ hne, (algebraMap ℂ _).injective.eq_iff' (map_one _),
    ZMod.injective_stdAddChar.eq_iff' (AddChar.map_zero_eq_one _), neg_eq_zero, toAdd_eq_zero]

/-! ### Values at quadratic points -/

/-- If `3 ∣ b` and `3 ∤ a`, the character `TauCeti.sl2ZModThreeChar` is trivial on the reduction
modulo `3` of the special linear factor of every multiplication matrix
`!![t + b s, a s; s, t]` modulo `6`. Modulo `3` the factor is `!![t, a s δ; s, t δ]` with
`δ = t² - a s² = ±1`, and `ψ` of it is `t s (1 + δ)`, which vanishes since `t s ≠ 0` forces
`δ = 1 - a`, a unit only for `a = -1`. -/
private theorem sl2ZModThreeChar_map_slFactor_eq_one {a b : ℤ} (hb : 3 ∣ b) (ha : ¬ 3 ∣ a)
    {γ : GL (Fin 2) (ZMod 6)} (hγ : γ ∈ periodMatrixGroup (a : ZMod 6) (b : ZMod 6)) :
    sl2ZModThreeChar (Matrix.SpecialLinearGroup.map
      (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)) γ.slFactor) = 1 := by
  obtain ⟨h₀, h₁⟩ := mem_periodMatrixGroup_iff.mp hγ
  set φ := ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3)
  set s := (γ.slFactor : Matrix (Fin 2) (Fin 2) (ZMod 6))
  -- The entries of `γ = s · diag(1, δ)`.
  have hcoe := Matrix.GeneralLinearGroup.coe_eq_slFactor_mul_diagonal γ
  have hentry (i j : Fin 2) : (γ : Matrix (Fin 2) (Fin 2) (ZMod 6)) i j =
      s i j * ![1, (det γ : ZMod 6)] j := by
    rw [hcoe, Matrix.mul_diagonal]
  have hdet : (det γ : ZMod 6) = γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  simp only [hentry, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h₀ h₁ hdet
  -- Reduce everything modulo `3`.
  have hb3 : φ (b : ZMod 6) = 0 := by
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hb
  have ha3 : φ (a : ZMod 6) ≠ 0 := by
    rw [map_intCast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast ha
  have hδ : φ (det γ : ZMod 6) ≠ 0 := ((det γ).isUnit.map φ).ne_zero
  have h₀' := congrArg φ h₀
  have h₁' := congrArg φ h₁
  have hdet' := congrArg φ hdet
  simp only [map_add, map_mul, map_sub, hb3, zero_mul, add_zero] at h₀' h₁' hdet'
  rw [sl2ZModThreeChar_apply, ← ofAdd_zero]
  congr 1
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
  have key : ∀ x₀₀ x₀₁ x₁₀ x₁₁ δ A : ZMod 3, A ≠ 0 ∧ δ ≠ 0 ∧ x₀₀ = x₁₁ * δ ∧
      x₀₁ * δ = A * x₁₀ ∧ δ = x₀₀ * (x₁₁ * δ) - x₀₁ * δ * x₁₀ →
      (x₀₀ + x₁₁) * x₁₀ - x₀₁ * x₁₁ * (x₁₀ ^ 2 - 1) = 0 := by
    decide
  exact key _ _ _ _ _ _ ⟨ha3, hδ, h₀', h₁', hdet'⟩

/-- **`γ₂(τ)` lies in `K(j(τ))` when `3 ∣ B` and `3 ∤ C`** (Weber). Let `τ ∈ ℍ` satisfy
`τ² + B τ + C = 0` with `3 ∣ B` and `3 ∤ C`. Then `γ₂(τ)` lies in every subfield of `ℂ` containing
`τ` and `j(τ)`. -/
theorem gammaTwo_mem_of_quadratic {τ : UpperHalfPlane} {B C : ℤ}
    (hτ : (τ : ℂ) ^ 2 + B * τ + C = 0) (hB : 3 ∣ B) (hC : ¬ 3 ∣ C) {k : Subfield ℂ}
    (hτk : (τ : ℂ) ∈ k) (hjk : j τ ∈ k) : gammaTwo τ ∈ k :=
  -- Every automorphism of `ℂ` fixing `τ` and `j(τ)` acts on `γ₂(τ)` through a multiplication
  -- matrix modulo `6`, and these matrices fix `γ₂`.
  mem_of_forall_unop_modularFunctionFieldGLAction_apply_ofQuotient_eq (N := 6) hτ hτk hjk
    (F := gammaTwoModularFunction) fun M hM ↦ by
      rw [(unop_modularFunctionFieldGLAction_gammaTwoModularFunction_eq_iff M).mpr
          (sl2ZModThreeChar_map_slFactor_eq_one (dvd_neg.mpr hB) (by rwa [dvd_neg]) hM),
        gammaTwoModularFunction_apply_ofQuotient]

end TauCeti.ModularForm
