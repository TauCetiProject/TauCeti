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
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hcast : ∀ (H : Subgroup PSL(2, ℝ)) (h : Γ'.liftSL.map sl2zToPSL2R = H)
      (C : (Γ'.liftSL.map sl2zToPSL2R).CuspOrbit) (c : OnePoint ℝ) (hc : H.IsCuspPoint c)
      (_ : (C : (Γ'.liftSL.map sl2zToPSL2R).BoundaryOrbit) = Quotient.mk'' c),
      cast (congrArg Subgroup.CuspOrbit h) C =
        H.cuspOrbitMk ⟨c, Subgroup.mem_cuspPoints.mpr hc⟩ := by
    rintro H rfl C c hc hC
    exact Subtype.ext (by simpa [Subgroup.cuspOrbitMk_val] using hC)
  rw [doubleCosetEquivFuchsianCuspOrbit, Equiv.trans_apply, Equiv.trans_apply, Equiv.cast_apply,
    TauCeti.doubleCosetQuotientEquivOrbitRelQuotient_mk, ← QuotientGroup.mk_inv]
  change cast _ (orbitRelQuotientEquivCuspOrbit Γ'
    (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers (_root_.ModularGroup.T : PSL(2, ℤ)))
      (PSL(2, ℤ) ⧸ Γ')) (((γ⁻¹ : SL(2, ℤ)) : PSL(2, ℤ)) : PSL(2, ℤ) ⧸ Γ'))) = _
  rw [orbitRelQuotientEquivCuspOrbit_mk, inv_inv]
  exact hcast (Γ'.map psl2zToPSL2R) Γ'.map_liftSL_sl2zToPSL2R _ _
    (Γ'.isCuspPoint_map_psl2zToPSL2R_smul_infty (γ : PSL(2, ℤ)))
    (by rw [Subgroup.cuspOrbitOfSL2Z_val, psl2zToPSL2R_mk])

end TauCeti.ModularGroup
