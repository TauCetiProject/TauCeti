/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Hecke
public import TauCeti.NumberTheory.ModularForms.Fricke.Hecke
public import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-!
# Checks for the Fricke–Hecke commutation law

Let `χ` be the quartic Dirichlet character modulo `5` with `χ(2) = i`. The weight-three
Eisenstein series `E₃^{1,χ}`, of nebentypus `χ`, and `E₃^{χ⁻¹,1}`, of nebentypus `χ⁻¹`, are
eigenforms of `T₂` with eigenvalues `1 + 4i` and `4 - i`
(`TauCeti.EisensteinSeries.heckeTNat_normalizedCharEisensteinSeriesMF`).

Moving `T₂` past the normalized Fricke operator introduces the scalar `χ(2) = i`
(`TauCeti.normalizedFrickeOperator_heckeTNat_of_mem_modFormCharSpace`), so the Fricke image of
`E₃^{1,χ}` has the eigenvalue `i⁻¹ (1 + 4i) = 4 - i` of `E₃^{χ⁻¹,1}`. As `4 - i ≠ 1 + 4i`, the
law fails without the scalar.
-/

public section

open Complex DirichletCharacter ModularForm CongruenceSubgroup HeckeRing.GL2
open Matrix.SpecialLinearGroup TauCeti TauCeti.EisensteinSeries
open scoped MatrixGroups

namespace TauCeti.Examples.FrickeHecke

/-- The residue `2`, a generator of `(ZMod 5)ˣ`. -/
abbrev two : (ZMod 5)ˣ := ZMod.unitOfCoprime 2 (by norm_num)

/-- The value of `two` in `ZMod 5`. -/
theorem coe_two : ((two : (ZMod 5)ˣ) : ZMod 5) = 2 :=
  ZMod.coe_unitOfCoprime 2 _

/-- `2` has order `4` modulo `5`. -/
theorem orderOf_two : orderOf two = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨Units.ext ?_, fun m hm h0 ↦ ?_⟩
  · rw [Units.val_pow_eq_pow_val, coe_two]
    decide
  · rw [Ne, Units.ext_iff, Units.val_pow_eq_pow_val, coe_two]
    interval_cases m <;> decide

/-- `2` generates `(ZMod 5)ˣ`. -/
theorem mem_zpowers_two (x : (ZMod 5)ˣ) : x ∈ Subgroup.zpowers two := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have htop : Subgroup.zpowers two = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    rw [Nat.card_zpowers, orderOf_two, Nat.card_eq_fintype_card, ZMod.card_units])
  rw [htop]
  exact Subgroup.mem_top x

/-- `i` is a fourth root of unity, `4` being the order of `(ZMod 5)ˣ`. -/
theorem I_mem_rootsOfUnity :
    Units.mk0 I I_ne_zero ∈ rootsOfUnity (Fintype.card (ZMod 5)ˣ) ℂ := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  rw [ZMod.card_units, _root_.mem_rootsOfUnity, Units.ext_iff]
  simp [I_pow_four]

/-- The quartic character modulo `5` sending `2` to `i`. -/
noncomputable def quarticChar : DirichletCharacter ℂ 5 :=
  MulChar.ofRootOfUnity I_mem_rootsOfUnity mem_zpowers_two

/-- `χ(2) = i`. -/
theorem quarticChar_two : quarticChar 2 = I := by
  rw [← coe_two]
  exact MulChar.ofRootOfUnity_spec I_mem_rootsOfUnity mem_zpowers_two

/-- The quartic character is primitive: its level `5` is prime and `χ ≠ 1`, since
`χ(2) = i ≠ 1`. -/
theorem isPrimitive_quarticChar : quarticChar.IsPrimitive := by
  refine isPrimitive_of_ne_one_of_prime Nat.prime_five fun h ↦ ?_
  have h2 := quarticChar_two
  rw [h, ← coe_two, MulChar.one_apply (Units.isUnit two)] at h2
  simpa using congrArg Complex.im h2

/-- The normalized Eisenstein series `E₃^{1,χ}`, of nebentypus `χ`. -/
noncomputable abbrev eisensteinOneQuartic : ModularForm ((Gamma1 5).map (mapGL ℝ)) 3 :=
  normalizedCharEisensteinSeriesMF (N := 5) (k := 3) (1 : DirichletCharacter ℂ 1) quarticChar
    (by norm_num) (by norm_num)

/-- The normalized Eisenstein series `E₃^{χ⁻¹,1}`, of nebentypus `χ⁻¹`. -/
noncomputable abbrev eisensteinQuarticInvOne : ModularForm ((Gamma1 5).map (mapGL ℝ)) 3 :=
  normalizedCharEisensteinSeriesMF (N := 5) (k := 3) quarticChar⁻¹ (1 : DirichletCharacter ℂ 1)
    (by norm_num) (by norm_num)

/-- `T₂ E₃^{1,χ} = (1 + 4i) E₃^{1,χ}`. -/
theorem heckeTNat_two_eisensteinOneQuartic :
    heckeTNat 3 2 eisensteinOneQuartic = (1 + 4 * I) • eisensteinOneQuartic := by
  refine (heckeTNat_normalizedCharEisensteinSeriesMF _ _ _ _ isPrimitive_quarticChar
    Nat.prime_two (by norm_num)).trans ?_
  congr 1
  rw [Subsingleton.elim ((2 : ℕ) : ZMod 1) 1, map_one, Nat.cast_ofNat, quarticChar_two]
  norm_num
  ring

/-- `T₂ E₃^{χ⁻¹,1} = (4 - i) E₃^{χ⁻¹,1}`. -/
theorem heckeTNat_two_eisensteinQuarticInvOne :
    heckeTNat 3 2 eisensteinQuarticInvOne = (4 - I) • eisensteinQuarticInvOne := by
  refine (heckeTNat_normalizedCharEisensteinSeriesMF _ _ _ _ isPrimitive_one_level_one
    Nat.prime_two (by norm_num)).trans ?_
  congr 1
  rw [Subsingleton.elim ((2 : ℕ) : ZMod 1) 1, map_one, Nat.cast_ofNat, MulChar.inv_apply_eq_inv',
    quarticChar_two, inv_I]
  norm_num
  ring

/-- The Fricke image of `E₃^{1,χ}` has the `T₂` eigenvalue `i⁻¹ (1 + 4i) = 4 - i` of
`E₃^{χ⁻¹,1}`: the commutation law moves `T₂` past Fricke with the scalar `χ(2) = i`. -/
theorem heckeTNat_two_normalizedFrickeOperator_eisensteinOneQuartic :
    heckeTNat 3 2 (normalizedFrickeOperator 3 eisensteinOneQuartic) =
      (4 - I) • normalizedFrickeOperator 3 eisensteinOneQuartic := by
  have hW := normalizedFrickeOperator_heckeTNat_of_mem_modFormCharSpace (k := 3) (n := 2)
    (by norm_num) (normalizedCharEisensteinSeriesMF_mem_modFormCharSpace (N := 5) (k := 3)
      (1 : DirichletCharacter ℂ 1) quarticChar (by norm_num) (by norm_num))
  rw [heckeTNat_two_eisensteinOneQuartic, map_smul, coe_toUnitHom_changeLevel_mul_changeLevel,
    Subsingleton.elim ((2 : ℕ) : ZMod 1) 1, map_one, Nat.cast_ofNat, quarticChar_two,
    one_mul] at hW
  rw [← one_smul ℂ (heckeTNat 3 2 _), ← inv_mul_cancel₀ I_ne_zero, mul_smul, ← hW, smul_smul,
    inv_I]
  congr 1
  ring_nf
  rw [I_sq]
  ring

/-- The scalar of the commutation law relates the two eigenvalues: `i (4 - i) = 1 + 4i`. -/
example : I * (4 - I) = 1 + 4 * I := by
  ring_nf
  rw [I_sq]
  ring

/-- Without the scalar the eigenvalues would agree, but `4 - i ≠ 1 + 4i`. -/
example : (4 - I : ℂ) ≠ 1 + 4 * I := fun h ↦ by
  simpa using congrArg Complex.re h

end TauCeti.Examples.FrickeHecke
