/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.NumberTheory.Modular.CuspOrbits

/-!
# Double-coset description of Fuchsian cusp orbits

For a finite-index subgroup `Γ' ≤ PSL(2, ℤ)`, the double cosets `Γ' \ PSL(2, ℤ) / ⟨T⟩` are in
canonical bijection with the Fuchsian cusp orbits `(Γ'.map psl2zToPSL2R).CuspOrbit`
(`TauCeti.ModularGroup.doubleCosetEquivFuchsianCuspOrbit`), sending `Γ' g ⟨T⟩` to the cusp orbit
of `psl2zToPSL2R g • ∞`.
-/

public noncomputable section

open Matrix Matrix.ProjectiveSpecialLinearGroup MulAction OnePoint Subgroup
open scoped MatrixGroups

namespace TauCeti.ModularGroup

private def orbitEquivFuchsianCuspOrbit (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex] :
    orbitRel.Quotient (Subgroup.zpowers (_root_.ModularGroup.T : PSL(2, ℤ)))
        (PSL(2, ℤ) ⧸ Γ') ≃ (Γ'.map psl2zToPSL2R).CuspOrbit :=
  (Quotient.congrRight fun q₁ q₂ ↦ by
    rw [Setoid.ker_def, cuspOrbitOfCoset_eq_iff, orbitRel_apply, mem_orbit_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      exact ⟨-j, by simp [Subgroup.smul_def]⟩
    · rintro ⟨j, hj⟩
      exact ⟨⟨_, Subgroup.mem_zpowers_iff.mpr ⟨-j, rfl⟩⟩,
        by simp [Subgroup.smul_def, ← hj]⟩).trans <|
    (Setoid.quotientKerEquivOfSurjective (cuspOrbitOfCoset Γ')
      (cuspOrbitOfCoset_surjective Γ')).trans <|
      Equiv.cast (congrArg Subgroup.CuspOrbit Γ'.map_liftSL_sl2zToPSL2R)

private theorem orbitEquivFuchsianCuspOrbit_mk (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex]
    (g : PSL(2, ℤ)) :
    orbitEquivFuchsianCuspOrbit Γ' (Quotient.mk _ (g : PSL(2, ℤ) ⧸ Γ')) =
      (Γ'.map psl2zToPSL2R).cuspOrbitMk
        ⟨psl2zToPSL2R g⁻¹ • (∞ : OnePoint ℝ),
          Subgroup.mem_cuspPoints.mpr (Γ'.isCuspPoint_map_psl2zToPSL2R_smul_infty g⁻¹)⟩ := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hcast : ∀ (H : Subgroup PSL(2, ℝ)) (h : Γ'.liftSL.map sl2zToPSL2R = H)
      (C : (Γ'.liftSL.map sl2zToPSL2R).CuspOrbit) (c : OnePoint ℝ) (hc : H.IsCuspPoint c)
      (_ : (C : (Γ'.liftSL.map sl2zToPSL2R).BoundaryOrbit) = Quotient.mk'' c),
      cast (congrArg Subgroup.CuspOrbit h) C =
        H.cuspOrbitMk ⟨c, Subgroup.mem_cuspPoints.mpr hc⟩ := by
    rintro H rfl C c hc hC
    exact Subtype.ext (by simpa [Subgroup.cuspOrbitMk_val] using hC)
  rw [orbitEquivFuchsianCuspOrbit, Equiv.trans_apply, Equiv.trans_apply, Equiv.cast_apply]
  change cast _ (cuspOrbitOfCoset Γ' ((γ : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ')) = _
  rw [cuspOrbitOfCoset_mk]
  exact hcast (Γ'.map psl2zToPSL2R) Γ'.map_liftSL_sl2zToPSL2R _ _
    (Γ'.isCuspPoint_map_psl2zToPSL2R_smul_infty (γ : PSL(2, ℤ))⁻¹)
    (by rw [Subgroup.cuspOrbitOfSL2Z_val, ← QuotientGroup.mk_inv, psl2zToPSL2R_mk])

/-- **Double cosets and Fuchsian cusp orbits.** For any finite-index `Γ' ≤ PSL(2, ℤ)`, the double
cosets `Γ' \ PSL(2, ℤ) / ⟨T⟩` biject onto the Fuchsian cusp orbits
`(Γ'.map psl2zToPSL2R).CuspOrbit`, sending `Γ' g ⟨T⟩` to the cusp orbit of `psl2zToPSL2R g • ∞`. -/
def doubleCosetEquivFuchsianCuspOrbit (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex] :
    DoubleCoset.Quotient (Γ' : Set PSL(2, ℤ))
        (Subgroup.zpowers (_root_.ModularGroup.T : PSL(2, ℤ))) ≃
      (Γ'.map psl2zToPSL2R).CuspOrbit :=
  (TauCeti.doubleCosetQuotientEquivOrbitRelQuotient Γ'
    (Subgroup.zpowers (_root_.ModularGroup.T : PSL(2, ℤ)))).trans
    (orbitEquivFuchsianCuspOrbit Γ')

/-- Evaluating `doubleCosetEquivFuchsianCuspOrbit` on the double coset `Γ' g ⟨T⟩` gives the
Fuchsian cusp orbit of `psl2zToPSL2R g • ∞`. -/
@[simp] theorem doubleCosetEquivFuchsianCuspOrbit_mk (Γ' : Subgroup PSL(2, ℤ)) [Γ'.FiniteIndex]
    (g : PSL(2, ℤ)) :
    doubleCosetEquivFuchsianCuspOrbit Γ'
        (DoubleCoset.mk Γ' (Subgroup.zpowers (_root_.ModularGroup.T : PSL(2, ℤ))) g) =
      (Γ'.map psl2zToPSL2R).cuspOrbitMk
        ⟨psl2zToPSL2R g • (∞ : OnePoint ℝ),
          Subgroup.mem_cuspPoints.mpr (Γ'.isCuspPoint_map_psl2zToPSL2R_smul_infty g)⟩ := by
  rw [doubleCosetEquivFuchsianCuspOrbit, Equiv.trans_apply,
    TauCeti.doubleCosetQuotientEquivOrbitRelQuotient_mk,
    orbitEquivFuchsianCuspOrbit_mk, inv_inv]

end TauCeti.ModularGroup
