/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.Hanf.Defs
public import TauCeti.ModelTheory.Infinitary.LanguageMap

/-!
# Hanf numbers along injective language maps

Along an injective language map `g : L →ᴸ L'`, a sentence `φ` and its image
`g.onBoundedFormulaInf φ` have nonempty models of the same sizes. A nonempty model of `φ` expands
to a model of the image on the same carrier (`LHom.defaultExpansion`), interpreting the symbols
outside the range of `g` arbitrarily, and a model of the image restricts to a model of `φ` on the
same carrier (`LHom.reduct`). So `φ` and its image have the same Hanf bounds and Hanf number, by
`hanfNumber_congr_of_spectrum`.

Injectivity is needed for the expansion. A map identifying two constants `c` and `d` sends the
sentence "`c ≠ d` and there are exactly two elements", of Hanf number `3`, to a sentence with no
model, of Hanf number `0`.

## Main results

* `FirstOrder.Language.LHom.spectrum_iff_onBoundedFormulaInf`: along an injective language map, a
  sentence and its image have nonempty models of the same sizes.
* `FirstOrder.Language.LHom.hasArbLargeModels_onBoundedFormulaInf`,
  `FirstOrder.Language.LHom.isHanfBound_onBoundedFormulaInf` and
  `FirstOrder.Language.LHom.hanfNumber_onBoundedFormulaInf`: the image of a sentence along an
  injective language map has the same Hanf notions.
-/

public section

universe u v u' v' w

namespace FirstOrder.Language.LHom

open Cardinal

variable {L : Language.{u, v}} {L' : Language.{u', v'}} {g : L →ᴸ L'} (hg : g.Injective)
  (φ : L.Sentenceω)
include hg

/-- Along an injective language map, a sentence and its image have nonempty models of the same
sizes: expansion and restriction keep the carrier. -/
theorem spectrum_iff_onBoundedFormulaInf (κ : Cardinal.{w}) :
    (∃ (M : Type w) (_ : L.Structure M), Nonempty M ∧ SentenceInf.Realize φ M ∧ κ ≤ #M) ↔
      ∃ (N : Type w) (_ : L'.Structure N), Nonempty N ∧
        SentenceInf.Realize (g.onBoundedFormulaInf φ) N ∧ κ ≤ #N := by
  classical
  refine ⟨fun ⟨M, _, ⟨m⟩, hφ, hκ⟩ => ?_, fun ⟨N, _, hN, hψ, hκ⟩ => ?_⟩
  · -- expand along `g`, interpreting the symbols outside its range arbitrarily
    let _ : Inhabited M := ⟨m⟩
    let _ : L'.Structure M := g.defaultExpansion M
    have : g.IsExpansionOn M := hg.isExpansionOn_default M
    exact ⟨M, inferInstance, ⟨m⟩, (g.realize_sentenceInf_onBoundedFormulaInf φ).2 hφ, hκ⟩
  · -- restrict along `g`
    let _ : L.Structure N := g.reduct N
    exact ⟨N, inferInstance, hN, (g.realize_sentenceInf_onBoundedFormulaInf φ).1 hψ, hκ⟩

/-- Along an injective language map, a sentence has arbitrarily large models exactly when its image
does. -/
theorem hasArbLargeModels_onBoundedFormulaInf :
    HasArbLargeModels.{u', v', w} (g.onBoundedFormulaInf φ) ↔ HasArbLargeModels.{u, v, w} φ :=
  (hasArbLargeModels_congr_of_spectrum (spectrum_iff_onBoundedFormulaInf hg φ)).symm

/-- Along an injective language map, a sentence and its image have the same Hanf bounds. -/
theorem isHanfBound_onBoundedFormulaInf {κ : Cardinal.{w}} :
    IsHanfBound (g.onBoundedFormulaInf φ) κ ↔ IsHanfBound φ κ :=
  (isHanfBound_congr_of_spectrum (spectrum_iff_onBoundedFormulaInf hg φ)).symm

/-- Along an injective language map, a sentence and its image have the same Hanf number. -/
theorem hanfNumber_onBoundedFormulaInf :
    hanfNumber.{u', v', w} (g.onBoundedFormulaInf φ) = hanfNumber.{u, v, w} φ :=
  (hanfNumber_congr_of_spectrum (spectrum_iff_onBoundedFormulaInf hg φ)).symm

end FirstOrder.Language.LHom
