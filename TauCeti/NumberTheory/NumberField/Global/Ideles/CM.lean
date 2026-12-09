/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction

/-!
# Coordinates of conjugate ideles of a CM field

Let `E` be a CM field with complex conjugation `conj`, acting on the ideles of `E`. At an
infinite place `w`, the coordinate of `conj y` is the complex conjugate of the coordinate of `y`
(`NumberField.InfinitePlace.extensionEmbedding_ideleInfiniteCoord_complexConj_smul`). At a finite
place `w`, the coordinate of `conj x` is the image of the coordinate of `x` at `conj w` under the
isomorphism `E_{conj w} ≃ E_w` extending the conjugation of `E`
(`IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord_complexConj_smul`), so it has the
valuation of the coordinate of `x` at `conj w`
(`IsDedekindDomain.HeightOneSpectrum.valued_ideleFiniteCoord_complexConj_smul`).

If `conj w = w`, then `w` is the only place above the place `v` of `E⁺` below it, so an idele of
`E⁺` concentrated at `v` extends to an idele concentrated at `w`
(`TauCeti.GlobalNumberFields.ideleExtension_ofAdicCompletion_under`).
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField
  NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped AdeleGaloisAction

namespace TauCeti.GlobalNumberFields

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The conjugate of an idele has the conjugate complex coordinate at each infinite place. -/
theorem _root_.NumberField.InfinitePlace.extensionEmbedding_ideleInfiniteCoord_complexConj_smul
    (w : InfinitePlace E) (y : IdeleGroup (𝓞 E) E) :
    extensionEmbedding w (w.ideleInfiniteCoord (complexConj E • y) : w.Completion) =
      (starRingEnd ℂ) (extensionEmbedding w (w.ideleInfiniteCoord y : w.Completion)) := by
  simp only [coe_ideleInfiniteCoord, coe_idele_smul, adeleGaloisAction_fst]
  rw [infiniteAdeleGaloisAction_apply, ← infiniteAdeleConj_def, infiniteAdeleConj_apply]
  exact InfiniteAdeleRing.extensionEmbedding_star_apply _ w

/-- At a finite place `w`, the coordinate of the conjugate of an idele `x` is the image of the
coordinate of `x` at the conjugate place `conj w` under the isomorphism `E_{conj w} ≃ E_w`
extending the conjugation of `E`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord_complexConj_smul
    (w : HeightOneSpectrum (𝓞 E)) (x : IdeleGroup (𝓞 E) E) :
    (w.ideleFiniteCoord (complexConj E • x) : w.adicCompletion E) =
      HeightOneSpectrum.adicCompletionCongr w.conjPlace w (complexConj E).toRingEquiv
        (HeightOneSpectrum.valuation_complexConj w)
        (w.conjPlace.ideleFiniteCoord x : w.conjPlace.adicCompletion E) := by
  have h : (IdeleGroup.toFiniteIdele (𝓞 E) E (complexConj E • x) : FiniteAdeleRing (𝓞 E) E) =
      star (IdeleGroup.toFiniteIdele (𝓞 E) E x : FiniteAdeleRing (𝓞 E) E) := by
    simp [toFiniteIdele_smul, finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def]
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord,
    ← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, h]
  exact FiniteAdeleRing.star_apply_eq_adicCompletionCongr _ _

/-- At a finite place `w`, the coordinate of the conjugate of an idele `x` has the valuation of
the coordinate of `x` at the conjugate place `conj w`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.valued_ideleFiniteCoord_complexConj_smul
    (w : HeightOneSpectrum (𝓞 E)) (x : IdeleGroup (𝓞 E) E) :
    Valued.v (w.ideleFiniteCoord (complexConj E • x) : w.adicCompletion E) =
      Valued.v (w.conjPlace.ideleFiniteCoord x : w.conjPlace.adicCompletion E) := by
  rw [HeightOneSpectrum.coe_ideleFiniteCoord_complexConj_smul,
    HeightOneSpectrum.valued_adicCompletionCongr]

open HeightOneSpectrum in
/-- **Ideles at a place fixed by conjugation.** Let `w` be a finite place of the CM field `E` with
`conj w = w`, over the place `v` of `E⁺`. Extended to `E`, the idele of `E⁺` with coordinate `u` at
`v` and `1` elsewhere is the idele with coordinate `u` at `w` and `1` elsewhere. -/
theorem ideleExtension_ofAdicCompletion_under {w : HeightOneSpectrum (𝓞 E)}
    (hw : w.conjPlace = w) (u : ((w.under (𝓞 (maximalRealSubfield E))).adicCompletion
      (maximalRealSubfield E))ˣ) :
    ideleExtension (maximalRealSubfield E) E
        (IdeleGroup.ofAdicCompletion _ _ (w.under (𝓞 (maximalRealSubfield E))) u) =
      IdeleGroup.ofAdicCompletion (𝓞 E) E w (Units.map (adicCompletionExtension
        (maximalRealSubfield E) E (w.under (𝓞 (maximalRealSubfield E))) w).toMonoidHom u) := by
  -- `w` is the only place of `E` above `v`, since the other candidate `conj w` is `w`
  let : Unique {w' : HeightOneSpectrum (𝓞 E) //
      w'.asIdeal.LiesOver (w.under (𝓞 (maximalRealSubfield E))).asIdeal} :=
    { default := ⟨w, inferInstance⟩
      uniq := fun ⟨w', hw'⟩ ↦ Subtype.ext <| HeightOneSpectrum.ext <| by
        have : w'.asIdeal.LiesOver (w.asIdeal.under (𝓞 (maximalRealSubfield E))) := hw'
        rcases eq_or_eq_conjPlace_of_liesOver_under_maximalRealSubfield w (Q := w'.asIdeal) with
          h | h
        · exact h
        · rw [h, hw] }
  rw [ideleExtension_ofAdicCompletion, finprod_unique]
  -- the unique place above `v` is `w` by construction
  rfl

end TauCeti.GlobalNumberFields
