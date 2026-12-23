/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.NumberTheory.ClassFieldTheory.Local.NormCharacter.Basic
public import TauCeti.NumberTheory.LocalField.WorkedExamples.ArtinSchreierSimplePole.Basic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.OneAdd
import TauCeti.NumberTheory.LocalField.Units.Decomposition
/-! # A ramified Artin–Schreier norm character

For `y² + y = 1/t` over the binary Laurent series field with `t = X`, the norm group is
`U(K,2) ⊔ zpowers t`. We get `η(t) = 1`, `η(1+t) = -1` and conductor exponent two. -/
public noncomputable section
open scoped LaurentSeries
namespace TauCeti.LaurentSeries
open ClassFieldTheory
local notation "K" => (ZMod 2)⸨X⸩
local notation "t" => (unitX : Kˣ)
/-- The uniformizer is a norm from the simple pole extension. -/
theorem normCharacter_simplePoleExtension_unitX :
    normCharacter K SimplePoleExtension t = 1 := by
  rw [normCharacter_eq_one_iff_mem_normGroup, ← Subgroup.inv_mem_iff]
  apply mem_normGroup_of_norm_eq (x := QuadraticAlgebra.omega)
  rw [norm_omega_simplePoleExtension, Units.val_inv_eq_inv_val]
/-- The norms are precisely the products of powers of `X` and units of depth two. -/
theorem normGroup_simplePoleExtension :
    normGroup K SimplePoleExtension = unitFiltration K 2 ⊔ Subgroup.zpowers t := by
  have : (normGroup K SimplePoleExtension).FiniteIndex := finiteIndex_normGroup
  apply Eq.symm
  apply Subgroup.eq_of_index_dvd_index
  · exact sup_le unitFiltration_two_le_normGroup_simplePoleExtension
      (Subgroup.zpowers_le.mpr ((normCharacter_eq_one_iff_mem_normGroup K SimplePoleExtension).mp
        normCharacter_simplePoleExtension_unitX))
  · rw [index_normGroup_eq_two K SimplePoleExtension,
      index_unitFiltration_sup_zpowers ((isUniformizer_def t).mp (isUniformizer_unitX (ZMod 2))),
      relIndex_unitFiltration_succ_zero, natCard_residueField, Nat.card_eq_fintype_card, ZMod.card]
    decide
private theorem one_add_unitX_mem_unitFiltration_iff {i : ℕ} :
    Units.mk0 _ (isUniformizer_unitX (ZMod 2)).one_add_ne_zero ∈ unitFiltration K i ↔ i ≤ 1 := by
  simpa only [pow_one] using
    (isUniformizer_unitX (ZMod 2)).one_add_pow_mem_unitFiltration_iff (i := i) one_ne_zero
/-- The unit `1 + X` is not a norm from the simple pole extension. -/
theorem normCharacter_simplePoleExtension_one_add_unitX :
    normCharacter K SimplePoleExtension
      (Units.mk0 _ (isUniformizer_unitX (ZMod 2)).one_add_ne_zero) = -1 := by
  rw [normCharacter_eq_neg_one_iff_notMem_normGroup, normGroup_simplePoleExtension]
  intro h
  have ht := isUniformizer_unitX (ZMod 2)
  have hu := Subgroup.mem_inf.mpr ⟨h, one_add_unitX_mem_unitFiltration_iff.mpr (Nat.zero_le 1)⟩
  rw [unitFiltration_sup_zpowers_inf_unitFiltration_zero (by simp [(isUniformizer_def t).mp ht]),
    one_add_unitX_mem_unitFiltration_iff] at hu
  omega
/-- The simple pole extension has conductor exponent two. -/
theorem conductorExponent_simplePoleExtension : conductorExponent K SimplePoleExtension = 2 := by
  apply conductorExponent_eq_succ_of_unitFiltration _ _ (n := 1)
    unitFiltration_two_le_normGroup_simplePoleExtension
  intro h
  exact (normCharacter_eq_neg_one_iff_notMem_normGroup K SimplePoleExtension).mp
    normCharacter_simplePoleExtension_one_add_unitX
    (h (one_add_unitX_mem_unitFiltration_iff.mpr le_rfl))
end TauCeti.LaurentSeries
