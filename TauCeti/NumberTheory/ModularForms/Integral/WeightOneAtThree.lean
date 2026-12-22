/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.HeckeEigensequence
public import TauCeti.NumberTheory.ModularForms.ThetaSeries.A2

import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import TauCeti.NumberTheory.DirichletCharacter.Basic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic

/-!
# Raising weight one to weight two modulo three

The weight-one Eisenstein series of character `χ₋₃ = (-3 / ·)` with constant coefficient one is
the theta form of `A₂`, by
`TauCeti.IntegralLattice.thetaFormRealModelTypeARootLatticeTwo_eq_smul_normalizedCharE1MF`.
Its integral expansion reduces to one in characteristic three.
Multiplying by this form raises the weight from one to two at the least common multiple of the
original level and three. The reduced expansion is unchanged, and the second Euler coefficients
are preserved away from three. When three divides the original level the same comparison holds
at every prime, including the level primes, so the full normalized Hecke recurrence is preserved.

## References

* K. Buzzard, [*Weight one Eisenstein series*][buzzard-weight-one], p. 2.

[buzzard-weight-one]: https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/weight_one_eisenstein_series.pdf
-/

public noncomputable section

open UpperHalfPlane PowerSeries CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped MatrixGroups

local instance : NeZero (Int.natAbs (-3)) := ⟨by decide⟩

local notation "χ₋₃" R => DirichletCharacter.changeLevel
  (by decide : Int.natAbs (-3) ∣ 3) (TauCeti.kroneckerChar R (-3) (by decide) (by decide))

namespace TauCeti.EisensteinSeries

/-- The integral expansion of the weight-one level-three Eisenstein form with constant term one. -/
def weightOneLevelThreeQExpansion : ℤ⟦X⟧ :=
  1 + C 6 * PowerSeries.mk (fun n ↦ ∑ d ∈ n.divisors, kroneckerSym (-3) d)

/-- The positive coefficients are six times the divisor sums of the Kronecker character. -/
theorem coeff_weightOneLevelThreeQExpansion (n : ℕ) :
    coeff n weightOneLevelThreeQExpansion =
      (if n = 0 then 1 else 0) + 6 * ∑ d ∈ n.divisors, kroneckerSym (-3) d := by
  simp [weightOneLevelThreeQExpansion, PowerSeries.coeff_one]

/-- The level-three Eisenstein expansion reduces to one in any ring in which six vanishes. -/
theorem map_weightOneLevelThreeQExpansion {R : Type*} [Ring R] (h6 : (6 : R) = 0) :
    weightOneLevelThreeQExpansion.map (Int.castRingHom R) = 1 := by
  have hcast : Int.castRingHom R 6 = 0 := by simpa using h6
  simp only [weightOneLevelThreeQExpansion, map_add, map_one, map_mul, map_C, hcast, map_zero,
    zero_mul, add_zero]

/-- The integral Eisenstein expansion represents the complex theta form of the lattice `A₂`. -/
theorem map_weightOneLevelThreeQExpansion_complex :
    weightOneLevelThreeQExpansion.map (Int.castRingHom ℂ) =
      qExpansion 1 IntegralLattice.thetaFormRealModelTypeARootLatticeTwo := by
  ext n
  rw [coeff_map, coeff_weightOneLevelThreeQExpansion,
    IntegralLattice.coe_thetaFormRealModelTypeARootLatticeTwo]
  have he := IntegralLattice.isEven_typeARootLattice 2
  have hp := IntegralLattice.isPosDef_typeARootLattice 2
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using ((IntegralLattice.isEven_realModel_iff _ hp).mpr he
      |>.qExpansion_thetaSeries_coeff_zero).symm
  · rw [he.qExpansion_thetaSeries_realModel_coeff hp]
    simpa [hn] using congrArg (Int.cast : ℤ → ℂ)
      (IntegralLattice.representationNumber_typeARootLattice_two_mul hn).symm

end TauCeti.EisensteinSeries

namespace DirichletCharacter

/-- When the original character is induced from `χ₋₃`, the weight shift gives trivial
nebentypus at the original level. -/
theorem mul_kroneckerChar_neg_three_eq_one {R : Type*} [CommRing R] {N : ℕ} (h : 3 ∣ N) :
    DirichletCharacter.mul (changeLevel h (χ₋₃ R)) (χ₋₃ R) = 1 := by
  rw [DirichletCharacter.mul, ← changeLevel_trans, ← sq]
  exact (((TauCeti.kroneckerChar_isQuadratic _ _).changeLevel _).changeLevel _).sq_eq_one

/-- The second Euler coefficients in weights one and two agree after reduction
in characteristic three away from multiples of three. If three divides the original level,
the comparison includes multiples of three, at which both character values vanish. -/
theorem map_mul_kroneckerChar_neg_three_apply_mul {R F : Type*} [CommRing R] [Ring F]
    [CharP F 3] {N n : ℕ} (χ : DirichletCharacter R N) (red : R →+* F)
    (h : 3 ∣ N ∨ ¬ 3 ∣ n) :
    red (DirichletCharacter.mul χ (χ₋₃ R) n) * (n : F) = red (χ n) := by
  rcases em (3 ∣ n) with hn | hn
  · have hN : 3 ∣ N := h.resolve_right (not_not_intro hn)
    have hχ : χ n = 0 := by
      apply χ.map_nonunit
      rw [ZMod.isUnit_iff_coprime]
      exact fun hc ↦ (Nat.prime_three.coprime_iff_not_dvd.mp
        (hc.coprime_dvd_left hn)) hN
    simp [mul_natCast, hχ]
  · have hvalues : ∀ x : ZMod (-3 : ℤ).natAbs,
        TauCeti.kroneckerChar (ZMod (-3 : ℤ).natAbs) (-3) (by decide) (by decide) x * x =
          if x = 0 then 0 else 1 := by
      intro x
      have hlt : x.val < 3 := x.val_lt
      rw [← ZMod.natCast_zmod_val x]
      have h₂ : TauCeti.kroneckerSym (-3) 2 = -1 := by
        rw [TauCeti.kroneckerSym_two_right]
        decide
      interval_cases x.val
      · simp
      · simp
      · rw [TauCeti.kroneckerChar_natCast, Nat.cast_ofNat, h₂]
        decide
    have hcast := congrArg (ZMod.castHom (by decide : 3 ∣ (-3 : ℤ).natAbs) F)
      (hvalues (n : ZMod (-3 : ℤ).natAbs))
    have hn' : (n : ZMod (-3 : ℤ).natAbs) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff n _).mp
        (fun hd ↦ hn ((by decide : 3 ∣ (-3 : ℤ).natAbs).trans hd))
    rw [ite_eq_right hn'] at hcast
    rw [mul_natCast, map_mul, mul_assoc,
      changeLevel_natCast_of_coprime _ _
        (Nat.prime_three.coprime_iff_not_dvd.mpr hn).symm,
      TauCeti.kroneckerChar_natCast, map_intCast]
    rw [TauCeti.kroneckerChar_natCast, map_mul, map_natCast, map_intCast, map_one] at hcast
    rw [hcast, mul_one]

end DirichletCharacter

namespace ModularForm

open TauCeti

/-- Multiply a weight-one form by the constant-normalized level-three Eisenstein form. -/
def weightTwoAtThree {N : ℕ} (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) :
    ModularForm ((Gamma1 (N.lcm 3)).map (mapGL ℝ)) 2 :=
  (f.restrict (Gamma1_map_le_Gamma1_map_of_dvd (Nat.dvd_lcm_left N 3))).mul
    (IntegralLattice.thetaFormRealModelTypeARootLatticeTwo.restrict
      (Gamma1_map_le_Gamma1_map_of_dvd (Nat.dvd_lcm_right N 3)))

/-- The weight shift is the pointwise product with the level-three theta form. -/
@[simp]
theorem coe_weightTwoAtThree {N : ℕ} (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) :
    (⇑f.weightTwoAtThree : ℍ → ℂ) = ⇑f * ⇑IntegralLattice.thetaFormRealModelTypeARootLatticeTwo :=
  (rfl)

/-- The weight shift multiplies the nebentypus by the conductor-three Kronecker character,
after transporting both characters to the common level. -/
theorem weightTwoAtThree_mem_modFormCharSpace {N : ℕ}
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) (χ : DirichletCharacter ℂ N)
    (hf : f ∈ modFormCharSpace 1 (MulChar.equivToUnitHom χ)) :
    f.weightTwoAtThree ∈ modFormCharSpace 2
      (MulChar.equivToUnitHom (DirichletCharacter.mul χ (χ₋₃ ℂ))) := by
  refine (mem_modFormCharSpace_iff_nebentypus _ _ _).mpr fun g ↦ ?_
  have hgN := Gamma0_le_Gamma0_of_dvd (Nat.dvd_lcm_left N 3) g.property
  have hg3 := Gamma0_le_Gamma0_of_dvd (Nat.dvd_lcm_right N 3) g.property
  let A := mapGL ℝ (g : SL(2, ℤ))
  have hproduct :
      (⇑f * ⇑IntegralLattice.thetaFormRealModelTypeARootLatticeTwo) ∣[(2 : ℤ)] A =
        (⇑f ∣[(1 : ℤ)] A) *
          (⇑IntegralLattice.thetaFormRealModelTypeARootLatticeTwo ∣[(1 : ℤ)] A) := by
    simpa only [A, one_add_one_eq_two, det_mapGL, Units.val_one, abs_one, one_smul] using
      mul_slash 1 1 A ⇑f ⇑IntegralLattice.thetaFormRealModelTypeARootLatticeTwo
  rw [coe_weightTwoAtThree, hproduct,
    (mem_modFormCharSpace_iff_nebentypus _ _ _).mp hf ⟨g, hgN⟩,
    (mem_modFormCharSpace_iff_nebentypus _ _ _).mp
      IntegralLattice.thetaFormRealModelTypeARootLatticeTwo_mem_modFormCharSpace ⟨g, hg3⟩]
  have hN := Gamma0Map_toHomUnits_of_dvd (Nat.dvd_lcm_left N 3) g hgN
  have h3 := Gamma0Map_toHomUnits_of_dvd (Nat.dvd_lcm_right N 3) g hg3
  funext τ
  simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, MulChar.coe_equivToUnitHom,
    DirichletCharacter.mul, MulChar.mul_apply, DirichletCharacter.changeLevel_apply_unitsMap,
    ← hN, ← h3]
  ring

/-- The weight-two expansion is the product of the original expansion and the integral
Eisenstein expansion, mapped to the complex numbers. -/
theorem qExpansion_weightTwoAtThree {N : ℕ} (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) :
    qExpansion 1 f.weightTwoAtThree = qExpansion 1 f *
      TauCeti.EisensteinSeries.weightOneLevelThreeQExpansion.map (Int.castRingHom ℂ) := by
  rw [TauCeti.EisensteinSeries.map_weightOneLevelThreeQExpansion_complex, coe_weightTwoAtThree]
  exact UpperHalfPlane.qExpansion_mul
    (ModularFormClass.analyticAt_cuspFunction_zero f one_pos (one_mem_strictPeriods_Gamma1_map N))
    (ModularFormClass.analyticAt_cuspFunction_zero
      IntegralLattice.thetaFormRealModelTypeARootLatticeTwo one_pos
      (one_mem_strictPeriods_Gamma1_map 3))

/-- Multiplying by the integral Eisenstein expansion gives a coefficient-ring expansion of the
weight-two product. It reduces to the original expansion under any reduction killing six. -/
theorem qExpansion_weightTwoAtThree_and_map {N : ℕ}
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1)
    {R F : Type*} [Ring R] [Ring F] (ι : R →+* ℂ) (red : R →+* F)
    (h6 : (6 : F) = 0) {a : R⟦X⟧} (ha : a.map ι = qExpansion 1 f) :
    let b := a * TauCeti.EisensteinSeries.weightOneLevelThreeQExpansion.map (Int.castRingHom R)
    b.map ι = qExpansion 1 f.weightTwoAtThree ∧ b.map red = a.map red := by
  dsimp only
  have hι : ι.comp (Int.castRingHom R) = Int.castRingHom ℂ := Subsingleton.elim _ _
  have hr : red.comp (Int.castRingHom R) = Int.castRingHom F := Subsingleton.elim _ _
  simp only [map_mul, ← RingHom.comp_apply, ← PowerSeries.map_comp, hι, hr, ha,
    f.qExpansion_weightTwoAtThree, TauCeti.EisensteinSeries.map_weightOneLevelThreeQExpansion h6,
    mul_one, and_self]

/-- If three divides the original level, the weight-two product has an integral expansion
with the same reduction as the original and satisfies the full normalized Hecke recurrence
in characteristic three, with the second Euler coefficient of its new character and weight. -/
theorem exists_qExpansion_weightTwoAtThree_of_isHeckeEigensequence {N : ℕ}
    (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1) (hN : 3 ∣ N)
    {R F : Type*} [CommRing R] [Ring F] [CharP F 3]
    (ι : R →+* ℂ) (red : R →+* F) (χ : DirichletCharacter R N)
    {a : R⟦X⟧} (ha : a.map ι = qExpansion 1 f)
    (he : IsHeckeEigensequence (fun n : ℕ ↦ red (χ n)) (fun n ↦ coeff n (a.map red))) :
    ∃ b : R⟦X⟧, b.map ι = qExpansion 1 f.weightTwoAtThree ∧
      b.map red = a.map red ∧
      IsHeckeEigensequence
        (fun n : ℕ ↦ red (DirichletCharacter.mul χ (χ₋₃ R) n) * (n : F))
        (fun n ↦ coeff n (b.map red)) := by
  have h6 : (6 : F) = 0 := (CharP.cast_eq_zero_iff F 3 6).mpr (by decide)
  obtain ⟨hb, hr⟩ := f.qExpansion_weightTwoAtThree_and_map ι red h6 ha
  refine ⟨_, hb, hr, ?_⟩
  rw [hr]
  exact (isHeckeEigensequence_congr_left fun n _ ↦
    χ.map_mul_kroneckerChar_neg_three_apply_mul red (.inl hN)).mpr he

end ModularForm

namespace CuspForm

open TauCeti

/-- The same weight shift on cusp forms, using the cuspidal product at the common level. -/
def weightTwoAtThree {N : ℕ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 1) :
    CuspForm ((Gamma1 (N.lcm 3)).map (mapGL ℝ)) 2 :=
  (f.restrict (Gamma1_map_le_Gamma1_map_of_dvd (Nat.dvd_lcm_left N 3))).mulModularForm
    (IntegralLattice.thetaFormRealModelTypeARootLatticeTwo.restrict
      (Gamma1_map_le_Gamma1_map_of_dvd (Nat.dvd_lcm_right N 3)))

/-- The cuspidal shift has the same underlying modular form as the holomorphic shift. -/
@[simp]
theorem coe_weightTwoAtThree {N : ℕ} (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 1) :
    (f.weightTwoAtThree : ModularForm ((Gamma1 (N.lcm 3)).map (mapGL ℝ)) 2) =
      (f : ModularForm ((Gamma1 N).map (mapGL ℝ)) 1).weightTwoAtThree := by
  ext τ
  rfl

/-- The weight-two cusp form carries the product of the two nebentypus characters. -/
theorem weightTwoAtThree_mem_cuspFormCharSpace {N : ℕ}
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) 1) (χ : DirichletCharacter ℂ N)
    (hf : f ∈ cuspFormCharSpace 1 (MulChar.equivToUnitHom χ)) :
    f.weightTwoAtThree ∈ cuspFormCharSpace 2
      (MulChar.equivToUnitHom (DirichletCharacter.mul χ (χ₋₃ ℂ))) := by
  rw [← coe_mem_modFormCharSpace_iff, coe_weightTwoAtThree]
  exact ModularForm.weightTwoAtThree_mem_modFormCharSpace _ χ
    ((coe_mem_modFormCharSpace_iff _ _ _).mpr hf)

end CuspForm
