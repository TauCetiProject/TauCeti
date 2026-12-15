/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction

/-!
# Coordinates of conjugate ideles of a CM field

Let `E` be a CM field with complex conjugation `conj`, acting on the ideles of `E`. At an
infinite place `w`, the coordinate of `conj y` is the complex conjugate of the coordinate of `y`
(`NumberField.InfinitePlace.extensionEmbedding_ideleInfiniteCoord_complexConj_smul`). At a finite
place `w`, the coordinate of `conj x` has the valuation of the coordinate of `x` at `conj w`
(`IsDedekindDomain.HeightOneSpectrum.valued_ideleFiniteCoord_complexConj_smul`), and the idele
concentrated at `w` with coordinate `u` goes to the idele concentrated at `conj w` with
transported coordinate (`IsDedekindDomain.HeightOneSpectrum.complexConj_smul_ofAdicCompletion`).

If `conj w = w`, then `w` is the only place above the place `v` of `E⁺` below it, so an idele of
`E⁺` concentrated at `v` extends to an idele concentrated at `w`
(`TauCeti.GlobalNumberFields.ideleExtension_ofAdicCompletion_under`).

Complex conjugation acts on finite ideles and on infinite adeles by `star`
(`TauCeti.GlobalNumberFields.units_map_finiteAdeleGaloisAction_complexConj`,
`TauCeti.GlobalNumberFields.infiniteAdeleGaloisAction_complexConj_apply`), so the ideles with one
component `conj a` and the other `1` are the conjugates of those with component `a`
(`TauCeti.GlobalNumberFields.ofFiniteIdele_star`,
`TauCeti.GlobalNumberFields.ofInfiniteIdele_star`).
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

/-- At a finite place `w`, the coordinate of the conjugate of an idele `x` has the valuation of
the coordinate of `x` at the conjugate place `conj w`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.valued_ideleFiniteCoord_complexConj_smul
    (w : HeightOneSpectrum (𝓞 E)) (x : IdeleGroup (𝓞 E) E) :
    Valued.v (w.ideleFiniteCoord (complexConj E • x) : w.adicCompletion E) =
      Valued.v (w.conjPlace.ideleFiniteCoord x : w.conjPlace.adicCompletion E) := by
  have h : (IdeleGroup.toFiniteIdele (𝓞 E) E (complexConj E • x) : FiniteAdeleRing (𝓞 E) E) =
      star (IdeleGroup.toFiniteIdele (𝓞 E) E x : FiniteAdeleRing (𝓞 E) E) := by
    simp [toFiniteIdele_smul, finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def]
  rw [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord,
    ← IdeleGroup.coe_toFiniteIdele, ← IdeleGroup.coe_toFiniteIdele, h,
    FiniteAdeleRing.valued_star_apply]

/-- **Conjugating a local idele.** Complex conjugation sends the idele concentrated at a finite
place `v` with coordinate `u` to the idele concentrated at the conjugate place `conj v`, with
coordinate transported along the isomorphism `E_v ≃ E_{conj v}` extending conjugation. This is
`New.star_locIdele` of lsernau/grh-lean (revision `72fead1`). -/
@[simp]
theorem _root_.IsDedekindDomain.HeightOneSpectrum.complexConj_smul_ofAdicCompletion
    (v : HeightOneSpectrum (𝓞 E)) (u : (v.adicCompletion E)ˣ) :
    complexConj E • IdeleGroup.ofAdicCompletion (𝓞 E) E v u =
      IdeleGroup.ofAdicCompletion (𝓞 E) E v.conjPlace
        (Units.map (v.adicCompletionCongr v.conjPlace (complexConj E).toRingEquiv
          v.valuation_conjPlace).toMonoidHom u) := by
  classical
  rw [v.ofAdicCompletion_eq_ofFiniteIdele, v.conjPlace.ofAdicCompletion_eq_ofFiniteIdele,
    ← ofFiniteIdele_map_finiteAdeleGaloisAction]
  congr 1
  ext w
  obtain ⟨w, rfl⟩ : ∃ w', w'.conjPlace = w := ⟨w.conjPlace, w.conjPlace_conjPlace⟩
  rw [Units.coe_map, MonoidHom.coe_ofClass, finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def,
    finiteAdeleConj_apply, FiniteAdeleRing.star_apply_conjPlace,
    FiniteAdeleRing.coe_unitsOfAdicCompletion_apply,
    FiniteAdeleRing.coe_unitsOfAdicCompletion_apply]
  by_cases hw : w = v
  · subst w
    simp [FiniteAdeleRing.ofAdicCompletion_apply_self]
  · rw [FiniteAdeleRing.ofAdicCompletion_apply_of_ne E hw,
      FiniteAdeleRing.ofAdicCompletion_apply_of_ne E ((Function.Involutive.injective
        HeightOneSpectrum.conjPlace_conjPlace).ne hw), map_one]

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

/-! ### Conjugation of finite and infinite ideles -/

/-- Complex conjugation acts on the finite ideles of a CM field by `star`. -/
@[simp]
theorem units_map_finiteAdeleGaloisAction_complexConj (a : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    Units.map (finiteAdeleGaloisAction (maximalRealSubfield E) E (complexConj E) : _ →* _) a =
      star a := by
  ext1
  simp [finiteAdeleGaloisAction_apply, ← finiteAdeleConj_def]

/-- The idele with finite part `conj a` and infinite part `1` is the complex conjugate of the idele
with finite part `a` and infinite part `1`. -/
@[simp]
theorem ofFiniteIdele_star (a : (FiniteAdeleRing (𝓞 E) E)ˣ) :
    IdeleGroup.ofFiniteIdele (𝓞 E) E (star a) =
      complexConj E • IdeleGroup.ofFiniteIdele (𝓞 E) E a := by
  rw [← units_map_finiteAdeleGaloisAction_complexConj, ofFiniteIdele_map_finiteAdeleGaloisAction]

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

/-- The idele with infinite part `conj a` and finite part `1` is the complex conjugate of the
idele with infinite part `a` and finite part `1`. -/
@[simp]
theorem ofInfiniteIdele_star (a : (InfiniteAdeleRing E)ˣ) :
    IdeleGroup.ofInfiniteIdele (𝓞 E) E (star a) =
      complexConj E • IdeleGroup.ofInfiniteIdele (𝓞 E) E a := by
  rw [← units_map_infiniteAdeleGaloisAction_complexConj,
    ofInfiniteIdele_map_infiniteAdeleGaloisAction]

end TauCeti.GlobalNumberFields
