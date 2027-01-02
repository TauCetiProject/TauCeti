/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Rat.Basic

/-!
# The adele ring of `ℚ` and a change of the ring of integers

The adeles of `ℚ` can be formed for any Dedekind domain with fraction field `ℚ`, for instance `ℤ` or
`𝓞 ℚ`. The comparison of the adele rings for two of these rings does not change the real component.

## Main results

* `NumberField.AdeleRing.ratRealComponent_adeleExtension`: the real component of a rational adele
  does not depend on the ring of integers.
-/

public section

open IsDedekindDomain

/-- **The real component of a rational adele does not depend on the ring of integers.** The
comparison of the adele rings of `ℚ` for two rings of integers preserves the real component. -/
@[simp]
theorem NumberField.AdeleRing.ratRealComponent_adeleExtension {R B : Type*} [CommRing R]
    [IsDedekindDomain R] [Algebra R ℚ] [IsFractionRing R ℚ] [CommRing B] [IsDedekindDomain B]
    [Algebra B ℚ] [IsFractionRing B ℚ] [Algebra R B] [IsScalarTower R B ℚ]
    [Algebra.IsIntegral R B] (a : AdeleRing R ℚ) :
    ratRealComponent (adeleExtension R ℚ B ℚ a) = ratRealComponent a := by
  rw [ratRealComponent_apply, adeleExtension_fst, infiniteAdeleExtension_self, RingHom.id_apply,
    ratRealComponent_apply]
