/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar

/-!
# Conjugation of local ideles in a CM field

Conjugation takes the local idele supported at a finite place to a local idele supported at the
conjugate place. This describes how the local components of Hecke characters transform.
-/

public section

open IsDedekindDomain NumberField.IsCMField TauCeti.GlobalNumberFields
open scoped AdeleGaloisAction

namespace NumberField.IdeleGroup

/-- Conjugation sends a local idele at `v` to the local idele at the conjugate place with
transported coordinate. -/
theorem complexConj_smul_ofAdicCompletion {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (v : HeightOneSpectrum (𝓞 E)) (u : (v.adicCompletion E)ˣ) :
    complexConj E • ofAdicCompletion (𝓞 E) E v u =
      ofAdicCompletion (𝓞 E) E v.conjPlace
        (Units.map (v.adicCompletionCongr v.conjPlace (complexConj E).toRingEquiv
          v.valuation_conjPlace).toMonoidHom u) := by
  classical
  apply Units.ext
  rw [coe_idele_smul]
  refine Prod.ext ?_ ?_
  · rw [adeleGaloisAction_fst, val_ofAdicCompletion_apply, val_ofAdicCompletion_apply]
    exact map_one _
  · rw [adeleGaloisAction_snd, val_ofAdicCompletion_apply, val_ofAdicCompletion_apply]
    ext w
    obtain ⟨w, rfl⟩ : ∃ w', w'.conjPlace = w := ⟨w.conjPlace, w.conjPlace_conjPlace⟩
    rw [finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def, finiteAdeleConj_apply,
      FiniteAdeleRing.star_apply_conjPlace]
    by_cases hw : w = v
    · subst w
      simp [FiniteAdeleRing.ofAdicCompletion_apply_self]
    · have hw' : w.conjPlace ≠ v.conjPlace := fun h ↦
        hw (by simpa using congrArg HeightOneSpectrum.conjPlace h)
      rw [FiniteAdeleRing.ofAdicCompletion_apply_of_ne E hw,
        FiniteAdeleRing.ofAdicCompletion_apply_of_ne E hw', map_one]

end NumberField.IdeleGroup
