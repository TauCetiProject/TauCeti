/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.NumberTheory.Modular.ConjugateTranslation

/-!
# Coset and double-coset description of Fuchsian cusp orbits

For a finite-index subgroup `Γ' ≤ PSL(2, ℤ)`, the coset `g Γ'` maps to the Fuchsian cusp orbit
of `g⁻¹ • ∞` (`TauCeti.ModularGroup.cuspOrbitOfCoset`), inducing canonical bijections from the
`⟨T⟩`-orbits on `PSL(2, ℤ) ⧸ Γ'` (`TauCeti.ModularGroup.orbitRelQuotientEquivCuspOrbit`) and
from the double cosets `Γ' \ PSL(2, ℤ) / ⟨T⟩`
(`TauCeti.ModularGroup.doubleCosetEquivFuchsianCuspOrbit`) onto the Fuchsian cusp orbits.
-/

public noncomputable section

open Matrix Matrix.ProjectiveSpecialLinearGroup MulAction OnePoint Subgroup
open scoped MatrixGroups

namespace TauCeti.ModularGroup

open _root_.ModularGroup

section CosetCuspOrbits

variable (Γ' : Subgroup PSL(2, ℤ))

/-- Two cosets of `Γ'` represented by `γ, γ' ∈ SL(2, ℤ)` are carried to each other by a power of
`T` exactly when `γ h γ'⁻¹` fixes `∞`, that is has vanishing lower-left entry, for some
`h ∈ ±Γ'`. This is the criterion `Subgroup.cuspOrbitOfSL2Z_eq_iff` for the cusp orbits of
`γ⁻¹ • ∞` and `γ'⁻¹ • ∞` to agree. -/
private theorem exists_T_zpow_smul_eq_iff (γ γ' : SL(2, ℤ)) :
    (∃ j : ℤ, (T : PSL(2, ℤ)) ^ j • ((γ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ') = (γ' : PSL(2, ℤ))) ↔
      ∃ h ∈ Γ'.liftSL, (γ * h * γ'⁻¹) 1 0 = 0 := by
  simp only [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq, Subgroup.mem_liftSL]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨γ⁻¹ * T ^ (-j) * γ', ?_, by simp [mul_assoc, ModularGroup.coe_T_zpow]⟩
    simpa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_zpow, mul_assoc] using hj
  · rintro ⟨h, hh, hc⟩
    -- `γ h γ'⁻¹` fixes `∞`, so it is `±Tᵐ`, and its image in `PSL(2, ℤ)` is that of `Tᵐ`.
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ((γ * h * γ'⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) = (T : PSL(2, ℤ)) ^ m := by
      generalize γ * h * γ'⁻¹ = g at hc ⊢
      rcases ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with hT | hT
      · exact ⟨g 0 1, by
          rw [← QuotientGroup.mk_zpow, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
          exact .inl hT.symm⟩
      · exact ⟨-g 0 1, by
          rw [← QuotientGroup.mk_zpow, Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff]
          exact .inr (neg_eq_iff_eq_neg.mpr hT).symm⟩
    refine ⟨-m, ?_⟩
    have hh' : (h : PSL(2, ℤ)) = (γ : PSL(2, ℤ))⁻¹ * (T : PSL(2, ℤ)) ^ m * γ' := by
      rw [← hm, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      group
    rw [hh'] at hh
    simpa [mul_assoc] using hh

/-- **The cusp orbit of a coset**: the coset `g Γ'` goes to the cusp orbit of `g⁻¹ • ∞` for the
effective image of the full preimage `±Γ'` in `PSL(2, ℝ)`. It is read on representatives by
`TauCeti.ModularGroup.cuspOrbitOfCoset_mk`. -/
def cuspOrbitOfCoset [Γ'.FiniteIndex] (q : PSL(2, ℤ) ⧸ Γ') :
    (Γ'.liftSL.map sl2zToPSL2R).CuspOrbit :=
  Γ'.liftSL.cuspOrbitOfSL2Z (Quotient.out (Quotient.out q))⁻¹

variable [Γ'.FiniteIndex]

/-- The coset of `γ ∈ SL(2, ℤ)` goes to the cusp orbit of `γ⁻¹ • ∞`. -/
@[simp]
theorem cuspOrbitOfCoset_mk (γ : SL(2, ℤ)) :
    cuspOrbitOfCoset Γ' ((γ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ') = Γ'.liftSL.cuspOrbitOfSL2Z γ⁻¹ := by
  rw [cuspOrbitOfCoset, Subgroup.cuspOrbitOfSL2Z_eq_iff, inv_inv, ← exists_T_zpow_smul_eq_iff]
  refine ⟨0, ?_⟩
  rw [zpow_zero, one_smul, QuotientGroup.out_eq', QuotientGroup.out_eq']

/-- **Two cosets have the same cusp orbit** exactly when a power of `T` carries one to the other. -/
theorem cuspOrbitOfCoset_eq_iff (q q' : PSL(2, ℤ) ⧸ Γ') :
    cuspOrbitOfCoset Γ' q = cuspOrbitOfCoset Γ' q' ↔ ∃ j : ℤ, (T : PSL(2, ℤ)) ^ j • q = q' := by
  induction q using QuotientGroup.induction_on with | H g =>
  induction q' using QuotientGroup.induction_on with | H g' =>
  induction g using QuotientGroup.induction_on with | H γ =>
  induction g' using QuotientGroup.induction_on with | H γ' =>
  rw [cuspOrbitOfCoset_mk, cuspOrbitOfCoset_mk, Subgroup.cuspOrbitOfSL2Z_eq_iff, inv_inv,
    ← exists_T_zpow_smul_eq_iff]

/-- Translating a coset by a power of `T` does not change its cusp orbit. -/
@[simp]
theorem cuspOrbitOfCoset_T_zpow_smul (j : ℤ) (q : PSL(2, ℤ) ⧸ Γ') :
    cuspOrbitOfCoset Γ' ((T : PSL(2, ℤ)) ^ j • q) = cuspOrbitOfCoset Γ' q :=
  (cuspOrbitOfCoset_eq_iff Γ' _ _).mpr ⟨-j, by rw [smul_smul, ← _root_.zpow_add, neg_add_cancel,
    zpow_zero, one_smul]⟩

/-- Every cusp orbit of `±Γ'` is the cusp orbit of a coset. -/
theorem cuspOrbitOfCoset_surjective : Function.Surjective (cuspOrbitOfCoset Γ') := fun C ↦
  (Γ'.liftSL.cuspOrbitOfSL2Z_surjective C).elim fun γ hγ ↦
    ⟨((γ⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)), by rw [cuspOrbitOfCoset_mk, inv_inv, hγ]⟩

/-- **The `⟨T⟩`-orbits on cosets biject onto the cusp orbits.** For a finite-index subgroup
`Γ' ≤ PSL(2, ℤ)`, the orbits of `Subgroup.zpowers (T : PSL(2, ℤ))` on `PSL(2, ℤ) ⧸ Γ'` are in
canonical bijection with the cusp orbits of the effective image of `±Γ'` in `PSL(2, ℝ)`, sending
the orbit of `g Γ'` to `cuspOrbitOfCoset Γ' (g Γ')`. -/
def orbitRelQuotientEquivCuspOrbit :
    MulAction.orbitRel.Quotient (Subgroup.zpowers (T : PSL(2, ℤ))) (PSL(2, ℤ) ⧸ Γ') ≃
      (Γ'.liftSL.map sl2zToPSL2R).CuspOrbit :=
  (Quotient.congrRight fun q₁ q₂ ↦ by
    rw [Setoid.ker_def, cuspOrbitOfCoset_eq_iff, MulAction.orbitRel_apply,
      MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      exact ⟨-j, by simp [Subgroup.smul_def]⟩
    · rintro ⟨j, hj⟩
      exact ⟨⟨_, Subgroup.mem_zpowers_iff.mpr ⟨-j, rfl⟩⟩,
        by simp [Subgroup.smul_def, ← hj]⟩).trans
    (Setoid.quotientKerEquivOfSurjective (cuspOrbitOfCoset Γ') (cuspOrbitOfCoset_surjective Γ'))

/-- Evaluating `orbitRelQuotientEquivCuspOrbit` on the `⟨T⟩`-orbit of `(γ : PSL(2, ℤ)) Γ'`
gives the cusp orbit of `γ⁻¹ • ∞`. -/
@[simp]
theorem orbitRelQuotientEquivCuspOrbit_mk (γ : SL(2, ℤ)) :
    orbitRelQuotientEquivCuspOrbit Γ'
        (Quotient.mk'' ((γ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ')) =
      Γ'.liftSL.cuspOrbitOfSL2Z γ⁻¹ := by
  rw [orbitRelQuotientEquivCuspOrbit, Equiv.trans_apply]
  exact cuspOrbitOfCoset_mk Γ' γ

/-- Evaluating `orbitRelQuotientEquivCuspOrbit` on the `⟨T⟩`-orbit of `g Γ'` for
`g : PSL(2, ℤ)` gives the cusp orbit of `psl2zToPSL2R g⁻¹ • ∞`. -/
theorem orbitRelQuotientEquivCuspOrbit_mk_psl (g : PSL(2, ℤ)) :
    orbitRelQuotientEquivCuspOrbit Γ' (Quotient.mk'' (g : PSL(2, ℤ) ⧸ Γ')) =
      (Γ'.liftSL.map sl2zToPSL2R).cuspOrbitMk
        ⟨psl2zToPSL2R g⁻¹ • (∞ : OnePoint ℝ), mem_cuspPoints.mpr
          (Γ'.map_liftSL_sl2zToPSL2R ▸ Γ'.isCuspPoint_map_psl2zToPSL2R_smul_infty g⁻¹)⟩ := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  rw [orbitRelQuotientEquivCuspOrbit_mk, ← QuotientGroup.mk_inv]
  exact Subtype.ext (by simp [cuspOrbitOfSL2Z_val, psl2zToPSL2R_mk])

end CosetCuspOrbits

/-- **Double cosets and Fuchsian cusp orbits.** For any finite-index `Γ' ≤ PSL(2, ℤ)`, the double
cosets `Γ' \ PSL(2, ℤ) / ⟨T⟩` biject onto the Fuchsian cusp orbits
`(Γ'.map psl2zToPSL2R).CuspOrbit`, sending `Γ' g ⟨T⟩` to the cusp orbit of `psl2zToPSL2R g • ∞`. -/
def doubleCosetEquivFuchsianCuspOrbit (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex] :
    DoubleCoset.Quotient (Γ' : Set PSL(2, ℤ))
        (Subgroup.zpowers (_root_.ModularGroup.T : PSL(2, ℤ))) ≃
      (Γ'.map psl2zToPSL2R).CuspOrbit :=
  ((TauCeti.doubleCosetQuotientEquivOrbitRelQuotient Γ'
    (Subgroup.zpowers (_root_.ModularGroup.T : PSL(2, ℤ)))).trans
    (orbitRelQuotientEquivCuspOrbit Γ')).trans
    (Equiv.cast (congrArg Subgroup.CuspOrbit Γ'.map_liftSL_sl2zToPSL2R))

/-- Evaluating `doubleCosetEquivFuchsianCuspOrbit` on the double coset `Γ' g ⟨T⟩` gives the
Fuchsian cusp orbit of `psl2zToPSL2R g • ∞`. -/
@[simp] theorem doubleCosetEquivFuchsianCuspOrbit_mk (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex]
    (g : PSL(2, ℤ)) :
    doubleCosetEquivFuchsianCuspOrbit Γ'
        (DoubleCoset.mk Γ' (Subgroup.zpowers (_root_.ModularGroup.T : PSL(2, ℤ))) g) =
      (Γ'.map psl2zToPSL2R).cuspOrbitMk
        ⟨psl2zToPSL2R g • (∞ : OnePoint ℝ),
          Subgroup.mem_cuspPoints.mpr (Γ'.isCuspPoint_map_psl2zToPSL2R_smul_infty g)⟩ := by
  rw [doubleCosetEquivFuchsianCuspOrbit, Equiv.trans_apply, Equiv.trans_apply, Equiv.cast_apply,
    TauCeti.doubleCosetQuotientEquivOrbitRelQuotient_mk,
    orbitRelQuotientEquivCuspOrbit_mk_psl, inv_inv]
  exact Subgroup.cast_cuspOrbitMk Γ'.map_liftSL_sl2zToPSL2R _ _

end TauCeti.ModularGroup
