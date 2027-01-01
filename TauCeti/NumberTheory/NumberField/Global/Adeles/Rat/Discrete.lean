/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
import TauCeti.NumberTheory.NumberField.Global.Adeles.Discrete
import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension

/-!
# `ℚ` is discrete in its adele ring

`TauCeti.GlobalNumberFields.discreteTopology_principalSubgroup` shows that a number field `K` is
discrete in its adele ring, with finite adeles formed over `𝓞 K`. This file gives the statement for
`ℚ` with finite adeles formed over any ring of integers `R` of `ℚ`, in particular over `ℤ`.

## Main results

* `TauCeti.GlobalNumberFields.discreteTopology_range_algebraMap_rat`: the diagonal copy of `ℚ` is
  discrete in the adele ring.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields

/-- **`ℚ` is discrete in its adele ring**, with finite adeles formed over a ring of integers `R` of
`ℚ`, for instance `ℤ`. -/
instance discreteTopology_range_algebraMap_rat {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Algebra R ℚ] [IsFractionRing R ℚ] [IsIntegralClosure R ℤ ℚ] :
    DiscreteTopology (Set.range (algebraMap ℚ (AdeleRing R ℚ))) := by
  -- Compare with the adele ring over `𝓞 ℚ` along the isomorphism `R ≃ 𝓞 ℚ`.
  let e : R ≃+* 𝓞 ℚ := (IsIntegralClosure.equiv ℤ R ℚ (𝓞 ℚ)).toRingEquiv
  let _ : Algebra R (𝓞 ℚ) := e.toRingHom.toAlgebra
  have : IsScalarTower R (𝓞 ℚ) ℚ :=
    .of_algebraMap_eq fun x ↦ (IsIntegralClosure.algebraMap_equiv ℤ R ℚ (𝓞 ℚ) x).symm
  have : Algebra.IsIntegral R (𝓞 ℚ) := Algebra.isIntegral_of_surjective e.surjective
  have hmem (x : Set.range (algebraMap ℚ (AdeleRing R ℚ))) :
      adeleExtension R ℚ (𝓞 ℚ) ℚ x ∈ AdeleRing.principalSubgroup (𝓞 ℚ) ℚ := by
    obtain ⟨_, q, rfl⟩ := x
    exact ⟨q, (adeleExtension_algebraMap R ℚ (𝓞 ℚ) ℚ q).symm⟩
  refine .of_continuous_injective (f := fun x ↦ (⟨_, hmem x⟩ : AdeleRing.principalSubgroup (𝓞 ℚ) ℚ))
    (((continuous_adeleExtension R ℚ (𝓞 ℚ) ℚ).comp continuous_subtypeVal).subtype_mk _) ?_
  rintro ⟨_, q, rfl⟩ ⟨_, r, rfl⟩ h
  have h' := congrArg Subtype.val h
  simp only [adeleExtension_algebraMap, Algebra.algebraMap_self, RingHom.id_apply] at h'
  obtain rfl := AdeleRing.algebraMap_injective (𝓞 ℚ) ℚ h'
  rfl

end TauCeti.GlobalNumberFields
