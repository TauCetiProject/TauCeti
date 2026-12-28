/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Archimedean.Extension.Basic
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
  simp only [QuotientGroup.mk'_apply, MonoidHom.comp_apply,
    GroupExtension.Splitting.toMonoidHom_apply, quotientEquivGalois_mk]
  rw [← extension_rightHom, s.rightHom_splitting]
  simp

/-- The extension realizes the natural Galois action on complex units. -/
theorem inducesAction_extension : extension.InducesAction := by
  rw [GroupExtension.inducesAction_iff]
  intro w z
  apply extension.inl_injective
  rw [extension.inl_conjAct_comm, extension_mul_inl_mul_inv]

/-- The factor set of any normalized section of `1 → ℂˣ → W_ℝ → Gal(ℂ/ℝ) → 1` has nonzero
class in `H²(Gal(ℂ/ℝ), ℂˣ)` for the Galois action on complex units. -/
theorem cohomologyClass_factorSet_ne_zero (σ : extension.Section) (hσ : σ 1 = 1) :
    (factorSet σ hσ inducesAction_extension).cohomologyClass ≠ 0 := by
  exact (nonempty_splitting_iff_cohomologyClass_factorSet_eq_zero σ hσ
    inducesAction_extension).not.mp extension_not_nonempty_splitting

end TauCeti.ClassFieldTheory.WeilGroupReal
