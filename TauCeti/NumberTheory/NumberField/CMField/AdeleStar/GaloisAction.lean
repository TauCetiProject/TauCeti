/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

/-!
# Complex conjugation as a Galois action on the adeles of a CM field

Let `E` be a CM field with maximal real subfield `E⁺`. The Galois group of `E/E⁺` acts on the
finite and infinite adeles of `E`, and the nontrivial element, complex conjugation, acts by the
star structures of `TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic`: on the finite
ideles (`TauCeti.GlobalNumberFields.units_map_finiteAdeleGaloisAction_complexConj`), on the
infinite adeles (`TauCeti.GlobalNumberFields.infiniteAdeleGaloisAction_complexConj_apply`) and on
the infinite ideles (`TauCeti.GlobalNumberFields.units_map_infiniteAdeleGaloisAction_complexConj`).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- Complex conjugation acts on the finite ideles of a CM field by `star`. -/
@[simp]
theorem units_map_finiteAdeleGaloisAction_complexConj (a : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    Units.map (finiteAdeleGaloisAction (maximalRealSubfield E) E (complexConj E) : _ →* _) a =
      star a := by
  ext1
  simp [finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def]

/-- Complex conjugation acts on the infinite adeles of a CM field by `star`. -/
@[simp]
theorem infiniteAdeleGaloisAction_complexConj_apply (a : InfiniteAdeleRing E) :
    infiniteAdeleGaloisAction (maximalRealSubfield E) E (complexConj E) a = star a := by
  simp [infiniteAdeleGaloisAction_apply, ← infiniteAdeleConj_def]

/-- Complex conjugation acts on the infinite ideles of a CM field by `star`. -/
@[simp]
theorem units_map_infiniteAdeleGaloisAction_complexConj (a : (InfiniteAdeleRing E)ˣ) :
    Units.map (infiniteAdeleGaloisAction (maximalRealSubfield E) E (complexConj E) : _ →* _) a =
      star a := by
  ext1
  simp

end TauCeti.GlobalNumberFields
