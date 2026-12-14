/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RowLevel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PrincipalLevel.Scalar

/-!
# Scalar matrices at row congruence levels

For an integral norm-one scalar, congruence to the identity on the marked row is equivalent
to principal congruence on the entire matrix.
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.finiteAdelicUnitaryGroup

open FiniteAdeleRing

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]

/-- For an integral scalar matrix, the row congruence modulo `N` is equivalent to the full
matrix congruence modulo `N`. -/
theorem integralScalar_mem_rowUnitaryLevel_iff (z : unitary (integralAdeles (𝓞 E) E))
    (M N : Ideal (𝓞 E)) (i : ι) :
    integralScalar E ι z ∈ rowUnitaryLevel E M N i ↔
      integralScalar E ι z ∈ principalUnitaryLevel E ι M ∧
      integralScalar E ι z ∈ principalUnitaryLevel E ι N := by
  let : Nonempty ι := ⟨i⟩
  refine ⟨fun hz ↦ ⟨rowUnitaryLevel_le_principalUnitaryLevel M N i hz, ?_⟩,
    fun ⟨hM, hN⟩ ↦ ?_⟩
  · obtain ⟨h, hh, _, hrow⟩ := mem_rowUnitaryLevel_iff.mp hz
    have he : h = GeneralLinearGroup.scalar ι (Unitary.toUnits z) := by
      apply integralGL_injective E ι
      rw [hh, coe_integralScalar, integralGL_def, GeneralLinearGroup.map_scalar]
    rw [integralScalar_mem_principalUnitaryLevel_iff]
    simpa only [he, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_apply_eq,
      Matrix.one_apply_eq, Unitary.val_toUnits_apply] using hrow i
  · obtain ⟨h, hh, hM⟩ := mem_principalUnitaryLevel_iff.mp hM
    obtain ⟨h', hh', hN⟩ := mem_principalUnitaryLevel_iff.mp hN
    have he : h' = h := integralGL_injective E ι (hh'.trans hh.symm)
    exact mem_rowUnitaryLevel_iff.mpr ⟨h, hh, hM, he ▸ hN i⟩

end TauCeti.finiteAdelicUnitaryGroup
