/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension

/-!
# The idelic points of the subtorus `x ι_E(x) ∈ 𝔾_m` for a CM field `E`

Let `E` be a CM field with complex conjugation `ι_E`, acting on the adeles `𝔸_E` through the
action of `Aut(E/ℚ)` (`TauCeti.GlobalNumberFields.adeleGaloisAction`). The ideles `x ∈ 𝔸_Eˣ`
with `x · ι_E(x) ∈ 𝔸_ℚˣ`, where `𝔸_ℚˣ` is read in `𝔸_Eˣ` through the extension of ideles
`TauCeti.GlobalNumberFields.ideleExtension`, form the subgroup
`TauCeti.GlobalNumberFields.ideleCMSubtorus E`: the idelic points of the subtorus of
`Res_{E/ℚ} 𝔾_m` whose `R`-points are `TauCeti.cmSubtorusUnits E R`.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleCMSubtorus E`: the ideles `x` of `E` with
  `x · ι_E(x) ∈ 𝔸_ℚˣ`.

## Main results

* `TauCeti.GlobalNumberFields.mem_ideleCMSubtorus`: membership in `ideleCMSubtorus E`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField

namespace TauCeti.GlobalNumberFields

variable (E : Type*) [Field E] [NumberField E] [IsCMField E]

/-- **The idelic points of the subtorus `x ι_E(x) ∈ 𝔾_m` of `Res_{E/ℚ} 𝔾_m`.** The ideles `x`
of the CM field `E` for which `x · ι_E(x)` is the extension to `𝔸_E` of an idele of `ℚ`: the
preimage of the image of `𝔸_ℚˣ` under `x ↦ x · ι_E(x)`. -/
def ideleCMSubtorus : Subgroup (IdeleGroup (𝓞 E) E) :=
  (ideleExtension ℚ E).range.comap
    (MonoidHom.id _ * Units.map (adeleGaloisAction ℚ E
      ((IsCMField.complexConj E).restrictScalars ℚ)).toMonoidHom)

variable {E}

/-- An idele `x` of `E` lies in `ideleCMSubtorus E` iff `x · ι_E(x)` is the extension of an
idele `r` of `ℚ`. -/
@[simp]
theorem mem_ideleCMSubtorus {x : IdeleGroup (𝓞 E) E} :
    x ∈ ideleCMSubtorus E ↔
      ∃ r : IdeleGroup (𝓞 ℚ) ℚ, (x : AdeleRing (𝓞 E) E) *
        adeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ) x =
          ideleExtension ℚ E r := by
  simp [ideleCMSubtorus, Units.ext_iff, eq_comm]

end TauCeti.GlobalNumberFields
