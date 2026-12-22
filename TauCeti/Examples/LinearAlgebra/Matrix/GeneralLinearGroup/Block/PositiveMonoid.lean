/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid

/-!
# Checks: the positive parahoric monoid

The positive block-central cocharacters are the antitone exponent tuples: for two blocks,
`(1, 0)` and `(-1, -2)` are positive while `(0, 1)` is not, and constant tuples, including
negative ones, are positive. The zero cocharacter has value `1`, so the parahoric `𝒬` lies in the
positive parahoric monoid, and a constant cocharacter has a scalar value, so `ϖ⁻¹` lies in it.

For `GL₂` over the `3`-adic integers, with two blocks of size one, `K` the maximal ideal and
`ϖ = 3` in `ℚ₃`, the diagonal matrix `diag(1, ϖ)` is invertible but not positive: by
`TauCeti.exists_eq_zpow_smul_map_of_mem_positiveParahoricMonoid` it would be `ϖ ^ c • h` with `h`
integral and `h 1 1` a unit; the second entry forces `c = 1`, and then the first entry of `h`
would be `ϖ⁻¹`, which is not integral.
-/

public section

open Matrix IsLocalRing

namespace TauCeti.Examples.PositiveParahoricMonoid

/-- For two blocks, the exponent tuples `(1, 0)` and `(-1, -2)` are positive. -/
example : Antitone ![(1 : ℤ), 0] ∧ Antitone ![(-1 : ℤ), -2] := by
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩ <;> fin_cases i <;> fin_cases j <;> simp_all

/-- For two blocks, the exponent tuple `(0, 1)` is not positive. -/
example : ¬ Antitone ![(0 : ℤ), 1] := fun h ↦ by
  simpa using h (show (0 : Fin 2) ≤ 1 by decide)

variable {O L I β : Type*} [CommRing O] [CommRing L] [Algebra O L] [Fintype I] [DecidableEq I]
  [LinearOrder β] {b : I → β} {K : Ideal O}

/-- The zero cocharacter gives the parahoric `𝒬`, including the identity. -/
example {q : GL I O} (hq : q ∈ blockCongruenceSubgroup b ⊤ K) (ϖ : Lˣ) :
    GeneralLinearGroup.map (algebraMap O L) q * blockCocharacter b ϖ 0 ∈
      positiveParahoricMonoid b K ϖ := by
  rw [blockCocharacter_zero, mul_one]
  exact map_mem_positiveParahoricMonoid hq ϖ

/-- The scalar `ϖ⁻¹` is the value of the constant cocharacter `-1`, which is positive. -/
example (ϖ : Lˣ) : GeneralLinearGroup.scalar I ϖ⁻¹ ∈ positiveParahoricMonoid b K ϖ := by
  simpa using blockCocharacter_mem_positiveParahoricMonoid (b := b) (K := K) ϖ
    (antitone_const : Antitone fun _ : β ↦ (-1 : ℤ))

/-- The uniformizer `3` of `ℚ₃`, as a unit. -/
noncomputable abbrev ϖ₃ : ℚ_[3]ˣ := Units.mk0 3 three_ne_zero

/-- **`diag(1, ϖ)` is not positive.** For `GL₂` over `ℤ₃`, with two blocks of size one, the
diagonal matrix `diag(1, 3)` is not in the positive parahoric monoid of the maximal ideal. -/
example :
    GeneralLinearGroup.diagonal ![1, ϖ₃] ∉ positiveParahoricMonoid (id : Fin 2 →
        Fin 2) (maximalIdeal ℤ_[3]) ϖ₃ := by
  intro hg
  have hπ : algebraMap ℤ_[3] ℚ_[3] 3 = (ϖ₃ : ℚ_[3]) := map_ofNat _ 3
  obtain ⟨c, h, heq, hunit⟩ := exists_eq_zpow_smul_map_of_mem_positiveParahoricMonoid
    (ringJacobson_eq_maximalIdeal (R := ℤ_[3])).ge hπ hg (i₀ := 1) fun i ↦ Fin.le_last i
  have h₀ := congrFun (congrFun heq 0) 0
  have h₁ := congrFun (congrFun heq 1) 1
  simp only [GeneralLinearGroup.coe_diagonal_apply_apply, Matrix.smul_apply, map_apply,
      Units.val_zpow_eq_zpow_val,
    Units.val_mk0, smul_eq_mul, ite_true] at h₀ h₁
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Units.val_mk0,
    PadicInt.algebraMap_apply] at h₀ h₁
  -- The last block is the single entry `h 1 1`, a unit modulo the maximal ideal.
  have hu : IsUnit (h 1 1) := by
    let : Unique {i : Fin 2 // id i = id 1} := ⟨⟨⟨1, rfl⟩⟩, fun i ↦ Subtype.ext i.property⟩
    have := isLocalHom_of_le_jacobson (ringJacobson_eq_maximalIdeal (R := ℤ_[3])).ge
    rw [det_unique] at hunit
    exact isUnit_of_map_unit (Ideal.Quotient.mk _) _ hunit
  have hn₃ : ‖(3 : ℚ_[3])‖ = 3⁻¹ := by simpa using Padic.norm_p (p := 3)
  have hc : c = 1 := by
    have := congrArg norm h₁
    rw [norm_mul, norm_zpow, hn₃, ← PadicInt.norm_def, PadicInt.isUnit_iff.mp hu, mul_one] at this
    exact zpow_right_injective₀ (a := (3 : ℝ)⁻¹) (by norm_num) (by norm_num)
      (by simpa using this.symm)
  subst hc
  have := congrArg norm h₀
  rw [norm_one, norm_mul, zpow_one, hn₃, ← PadicInt.norm_def] at this
  have := PadicInt.norm_le_one (h 0 0)
  linarith

end TauCeti.Examples.PositiveParahoricMonoid
