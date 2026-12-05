/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.IdelicSubtorus
public import TauCeti.NumberTheory.NumberField.CMField.Subtorus
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisDescent

/-!
# The idelic points of the CM subtorus as its `𝔸_ℚ`-points

Let `E` be a CM field with complex conjugation `ι_E`. The `R`-points of the subtorus
`x ι_E(x) ∈ 𝔾_m` of `Res_{E/ℚ} 𝔾_m` are `TauCeti.cmSubtorusUnits E R ⊆ (E ⊗_ℚ R)ˣ`, and its idelic
points are `TauCeti.GlobalNumberFields.ideleCMSubtorus E ⊆ 𝔸_Eˣ`. This file shows that the base
change of adeles `E ⊗_ℚ 𝔸_ℚ ≃ 𝔸_E` (`TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv`, with
its tensor factors swapped) carries the first, at `R = 𝔸_ℚ`, onto the second: it carries
`ι_E ⊗ id` to the action of `ι_E` on `𝔸_E`, and `1 ⊗ r` to the extension of `r ∈ 𝔸_ℚ`.

## Main results

* `TauCeti.GlobalNumberFields.adeleBaseChangeAlgEquiv_ofCommRight_complexConjBaseChange`:
  the base change of adeles carries `ι_E ⊗ id` to the action of `ι_E` on `𝔸_E`.
* `TauCeti.GlobalNumberFields.units_map_mem_ideleCMSubtorus_iff`: a unit of `E ⊗_ℚ 𝔸_ℚ` lies in
  `cmSubtorusUnits E 𝔸_ℚ` iff its image in `𝔸_Eˣ` lies in `ideleCMSubtorus E`.
* `TauCeti.GlobalNumberFields.map_cmSubtorusUnits_eq_ideleCMSubtorus`: the image of
  `cmSubtorusUnits E 𝔸_ℚ` in `𝔸_Eˣ` is `ideleCMSubtorus E`.
-/

public section

noncomputable section

open IsDedekindDomain NumberField
open scoped TensorProduct AdeleExtension

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E]

/-- The base change of adeles `E ⊗_ℚ 𝔸_ℚ ≃ 𝔸_E` sends `1 ⊗ r` to the extension of `r`. -/
theorem adeleBaseChangeAlgEquiv_ofCommRight_one_tmul (r : AdeleRing (𝓞 ℚ) ℚ) :
    (adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E)
        ((1 : E) ⊗ₜ[ℚ] r) =
      adeleExtension (𝓞 ℚ) ℚ (𝓞 E) E r := by
  simp

variable [IsCMField E]

/-- The base change of adeles `E ⊗_ℚ 𝔸_ℚ ≃ 𝔸_E` carries `ι_E ⊗ id` to the action of complex
conjugation `ι_E` on `𝔸_E`. -/
theorem adeleBaseChangeAlgEquiv_ofCommRight_complexConjBaseChange
    (y : E ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ) :
    (adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E)
        (complexConjBaseChange E (AdeleRing (𝓞 ℚ) ℚ) y) =
      adeleGaloisAction ℚ E ((IsCMField.complexConj E).restrictScalars ℚ)
        ((adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E) y) := by
  induction y using TensorProduct.inductionOn with
  | tmul x r => simp [adeleGaloisAction_adeleExtension, adeleGaloisAction_algebraMap]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- **The idelic points of the CM subtorus are its `𝔸_ℚ`-points.** A unit `x` of `E ⊗_ℚ 𝔸_ℚ`
lies in `cmSubtorusUnits E 𝔸_ℚ` iff its image under the base change of adeles
`E ⊗_ℚ 𝔸_ℚ ≃ 𝔸_E` lies in `ideleCMSubtorus E`. -/
theorem units_map_mem_ideleCMSubtorus_iff {x : (E ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ)ˣ} :
    Units.map ((adeleBaseChangeAlgEquiv ℚ E).ofCommRight
        (adeleBaseChangeAlgEquiv_one_tmul ℚ E) : E ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ →* AdeleRing (𝓞 E) E)
        x ∈ ideleCMSubtorus E ↔
      x ∈ cmSubtorusUnits E (AdeleRing (𝓞 ℚ) ℚ) := by
  set e := (adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E)
  rw [mem_ideleCMSubtorus, mem_cmSubtorusUnits]
  refine exists_congr fun r ↦ ?_
  rw [← e.injective.eq_iff, map_mul, adeleBaseChangeAlgEquiv_ofCommRight_complexConjBaseChange,
    adeleBaseChangeAlgEquiv_ofCommRight_one_tmul, coe_ideleExtension]
  rfl

/-- **The idelic points of the CM subtorus are its `𝔸_ℚ`-points.** The base change of adeles
`E ⊗_ℚ 𝔸_ℚ ≃ 𝔸_E` maps `cmSubtorusUnits E 𝔸_ℚ` onto `ideleCMSubtorus E`. -/
theorem map_cmSubtorusUnits_eq_ideleCMSubtorus :
    (cmSubtorusUnits E (AdeleRing (𝓞 ℚ) ℚ)).map
        (Units.map ((adeleBaseChangeAlgEquiv ℚ E).ofCommRight
          (adeleBaseChangeAlgEquiv_one_tmul ℚ E) :
            E ⊗[ℚ] AdeleRing (𝓞 ℚ) ℚ →* AdeleRing (𝓞 E) E)) =
      ideleCMSubtorus E := by
  set e := (adeleBaseChangeAlgEquiv ℚ E).ofCommRight (adeleBaseChangeAlgEquiv_one_tmul ℚ E)
  ext y
  refine ⟨?_, fun hy ↦ ⟨Units.map (e.symm : AdeleRing (𝓞 E) E →* _) y, ?_, ?_⟩⟩
  · rintro ⟨x, hx, rfl⟩
    exact units_map_mem_ideleCMSubtorus_iff.2 hx
  · refine units_map_mem_ideleCMSubtorus_iff.1 ?_
    convert hy
    exact Units.ext (e.apply_symm_apply (y : AdeleRing (𝓞 E) E))
  · exact Units.ext (e.apply_symm_apply (y : AdeleRing (𝓞 E) E))

end TauCeti.GlobalNumberFields
