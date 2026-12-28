/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Extension
public import TauCeti.GroupTheory.GroupExtension.Cohomology
import TauCeti.GroupTheory.GroupExtension.Splitting

/-!
# The class of the real Weil extension

A splitting over the Galois group would also split the quotient by the complex units.
Thus the factor set of any normalized section represents a nonzero class.
-/

public section

open TauCeti.GroupExtension

namespace TauCeti.ClassFieldTheory.WeilGroupReal

/-- The extension of the real Galois group by the complex units does not split. -/
theorem extension_not_nonempty_splitting : ¬ Nonempty extension.Splitting := by
  rintro ⟨s⟩
  apply not_rightInverse_mk'_range_includeComplex
    (s.toMonoidHom.comp quotientEquivGalois.toMulEquiv.toMonoidHom)
  intro x
  apply quotientEquivGalois.injective
  -- Expose the coset representative in the composite before applying quotientEquivGalois_mk.
  change quotientEquivGalois (↑(s (quotientEquivGalois x))) = _
  rw [quotientEquivGalois_mk, ← extension_rightHom, s.rightHom_splitting]

/-- The extension realizes the natural Galois action on complex units. -/
theorem extension_inducesAction : extension.InducesAction := by
  rw [GroupExtension.inducesAction_iff]
  intro w z
  apply extension.inl_injective
  rw [extension.inl_conjAct_comm, extension_mul_inl_mul_inv]

/-- Every normalized section of the real Weil extension gives a nonzero class. -/
theorem cohomologyClass_factorSet_ne_zero (σ : extension.Section) (hσ : σ 1 = 1) :
    (factorSet σ hσ extension_inducesAction).cohomologyClass ≠ 0 := by
  rw [Ne, ← TauCeti.FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero,
    (factorSetToGroupExtensionEquiv σ hσ extension_inducesAction).nonempty_splitting_iff]
  exact extension_not_nonempty_splitting

end TauCeti.ClassFieldTheory.WeilGroupReal
