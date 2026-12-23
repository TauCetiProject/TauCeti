/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Functor
public import TauCeti.CategoryTheory.Monoidal.Functor.Restriction
public import TauCeti.CategoryTheory.Quotient.Monoidal.Functor

/-!
# Descent of monoidal functors along a full monoidal functor

Let `P : C ⥤ D` be a full strong monoidal functor such that every object of `D` is a retract of an
object `P.obj X`, and let `E` be an idempotent complete monoidal category. A strong monoidal functor
`F : C ⥤ E` extends along `P` to a strong monoidal functor `D ⥤ E` exactly when `F` identifies all
morphisms that `P` identifies. If `P` is also faithful, restriction along `P` is an equivalence from
the strong monoidal functors `D ⥤ E` to the strong monoidal functors `C ⥤ E`.

For additive functors the condition says that `F` is zero on the kernel of `P`. No additivity is
needed here. The proof factors `P` through the quotient of `C` by the relation `P.map f = P.map g`.
The second factor is fully faithful. Its extension to the idempotent completions is an equivalence,
and `F` extends to the idempotent completion because `E` is idempotent complete.

## Main declarations

* `TauCeti.MonoidalFunctor.isEquivalence_whiskeringLeft_of_retractClosure_eq_top`: the case of a
  fully faithful `P`.
* `TauCeti.MonoidalFunctor.essImage_whiskeringLeft_iff_of_retractClosure_eq_top`: the functors that
  extend along a full `P`.
* `TauCeti.MonoidalFunctor.extension` and `TauCeti.MonoidalFunctor.extensionIso`: the extension, and
  the isomorphism of its restriction with the given functor.
-/

public section

open CategoryTheory MonoidalCategory CategoryTheory.Functor CategoryTheory.Idempotents

namespace TauCeti.MonoidalFunctor

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {P : MonoidalFunctor C D} (E : Type*) [Category* E] [MonoidalCategory E] [IsIdempotentComplete E]

/-- Let `P` be a fully faithful strong monoidal functor such that every object of `D` is a retract
of an object `P.obj X`. Then every strong monoidal functor on `C` with idempotent complete target
extends along `P`. -/
private theorem essSurj_whiskeringLeft_of_retractClosure_eq_top [P.toFunctor.Full]
    [P.toFunctor.Faithful] (hP : P.toFunctor.essImage.retractClosure = ⊤) :
    (whiskeringLeft P E).EssSurj where
  mem_essImage F := by
    let K := (FullyFaithful.ofFullyFaithful P.toFunctor).karoubiEquivalence hP
    let : K.functor.Monoidal := functorExtension₂Monoidal P.toFunctor
    let : K.inverse.Monoidal := K.inverseMonoidal
    let G := (functorExtension C E).obj F.toFunctor
    let e : toKaroubi C ⋙ K.functor ≅ P.toFunctor ⋙ toKaroubi D :=
      (functorExtension₂CompWhiskeringLeftToKaroubiIso C D).app P.toFunctor
    have he : NatTrans.IsMonoidal e.hom :=
      isMonoidal_functorExtension₂CompWhiskeringLeftToKaroubiIso_hom_app P.toFunctor
    have hK : NatTrans.IsMonoidal K.unitIso.inv :=
      have : NatTrans.IsMonoidal K.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal K.unit)
      inferInstance
    let i : P.toFunctor ⋙ toKaroubi D ⋙ K.inverse ⋙ G ≅ F.toFunctor :=
      (associator P.toFunctor (toKaroubi D) (K.inverse ⋙ G)).symm ≪≫
        isoWhiskerRight e.symm (K.inverse ⋙ G) ≪≫
        associator (toKaroubi C) K.functor (K.inverse ⋙ G) ≪≫
        isoWhiskerLeft (toKaroubi C) ((associator K.functor K.inverse G).symm ≪≫
          isoWhiskerRight K.unitIso.symm G ≪≫ leftUnitor G) ≪≫
        F.toFunctor.toKaroubiCompFunctorExtensionIso
    have hi : NatTrans.IsMonoidal i.hom :=
      inferInstanceAs (NatTrans.IsMonoidal
        ((associator P.toFunctor (toKaroubi D) (K.inverse ⋙ G)).inv ≫
          whiskerRight e.inv (K.inverse ⋙ G) ≫
          (associator (toKaroubi C) K.functor (K.inverse ⋙ G)).hom ≫
          whiskerLeft (toKaroubi C) ((associator K.functor K.inverse G).inv ≫
            whiskerRight K.unitIso.inv G ≫ (leftUnitor G).hom) ≫
          F.toFunctor.toKaroubiCompFunctorExtensionIso.hom))
    exact ⟨of (toKaroubi D ⋙ K.inverse ⋙ G), ⟨@isoMk _ _ _ _ _ _
      (of (P.toFunctor ⋙ toKaroubi D ⋙ K.inverse ⋙ G)) F i hi⟩⟩

/-- **Restriction along a fully faithful monoidal functor.** Let `P` be a fully faithful strong
monoidal functor such that every object of `D` is a retract of an object `P.obj X`. For `E`
idempotent complete, restriction along `P` is an equivalence from the category of strong monoidal
functors `D ⥤ E` to the category of strong monoidal functors `C ⥤ E`. -/
theorem isEquivalence_whiskeringLeft_of_retractClosure_eq_top [P.toFunctor.Full]
    [P.toFunctor.Faithful] (hP : P.toFunctor.essImage.retractClosure = ⊤) :
    (whiskeringLeft P E).IsEquivalence where
  faithful := faithful_whiskeringLeft_of_retractClosure_eq_top E hP
  full := full_whiskeringLeft_of_retractClosure_eq_top E hP
  essSurj := essSurj_whiskeringLeft_of_retractClosure_eq_top E hP

variable {E}

/-- The extension of `F` along `P`, when `P` factors through the quotient by a monoidal relation `r`
and the second factor is fully faithful. -/
private theorem essImage_whiskeringLeft_of_quotient
    (hP : P.toFunctor.essImage.retractClosure = ⊤) {F : MonoidalFunctor C E} (r : HomRel C)
    [r.IsMonoidal] (hr : ∀ (X Y : C) (f g : X ⟶ Y), r f g → P.toFunctor.map f = P.toFunctor.map g)
    [hfull : (CategoryTheory.Quotient.lift r P.toFunctor hr).Full]
    [hfaithful : (CategoryTheory.Quotient.lift r P.toFunctor hr).Faithful]
    (hF : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), r f g → F.toFunctor.map f = F.toFunctor.map g) :
    (whiskeringLeft P E).essImage F := by
  have hL : (CategoryTheory.Quotient.lift r P.toFunctor hr).essImage.retractClosure = ⊤ :=
    top_le_iff.1 <| hP.ge.trans <| ObjectProperty.monotone_retractClosure fun _ ⟨X, i⟩ ↦
      ⟨(CategoryTheory.Quotient.functor r).obj X, i⟩
  have : (of (CategoryTheory.Quotient.lift r P.toFunctor hr)).toFunctor.Full := hfull
  have : (of (CategoryTheory.Quotient.lift r P.toFunctor hr)).toFunctor.Faithful := hfaithful
  obtain ⟨G, ⟨i⟩⟩ := (essSurj_whiskeringLeft_of_retractClosure_eq_top E
    (P := of (CategoryTheory.Quotient.lift r P.toFunctor hr)) hL).mem_essImage
      (of (CategoryTheory.Quotient.lift r F.toFunctor hF))
  let j : CategoryTheory.Quotient.lift r P.toFunctor hr ⋙ G.toFunctor ≅
      CategoryTheory.Quotient.lift r F.toFunctor hF := toFunctorIso i
  have hj : NatTrans.IsMonoidal j.hom := i.hom.hom.isMonoidal
  let l : P.toFunctor ⋙ G.toFunctor ≅ F.toFunctor :=
    isoWhiskerRight (CategoryTheory.Quotient.lift.isLift r P.toFunctor hr).symm G.toFunctor ≪≫
      associator (CategoryTheory.Quotient.functor r)
        (CategoryTheory.Quotient.lift r P.toFunctor hr) G.toFunctor ≪≫
      isoWhiskerLeft (CategoryTheory.Quotient.functor r) j ≪≫
      CategoryTheory.Quotient.lift.isLift r F.toFunctor hF
  have hl : NatTrans.IsMonoidal l.hom :=
    inferInstanceAs (NatTrans.IsMonoidal
      (whiskerRight (CategoryTheory.Quotient.lift.isLift r P.toFunctor hr).inv G.toFunctor ≫
        (associator (CategoryTheory.Quotient.functor r)
          (CategoryTheory.Quotient.lift r P.toFunctor hr) G.toFunctor).hom ≫
        whiskerLeft (CategoryTheory.Quotient.functor r) j.hom ≫
        (CategoryTheory.Quotient.lift.isLift r F.toFunctor hF).hom))
  exact ⟨G, ⟨@isoMk _ _ _ _ _ _ (of (P.toFunctor ⋙ G.toFunctor)) F l hl⟩⟩

/-- **Descent along a full monoidal functor.** Let `P` be a full strong monoidal functor such that
every object of `D` is a retract of an object `P.obj X`, and let `E` be idempotent complete. A
strong monoidal functor `F` on `C` extends along `P` to a strong monoidal functor on `D` exactly
when `F` identifies all morphisms that `P` identifies. -/
theorem essImage_whiskeringLeft_iff_of_retractClosure_eq_top [P.toFunctor.Full]
    (hP : P.toFunctor.essImage.retractClosure = ⊤) (F : MonoidalFunctor C E) :
    (whiskeringLeft P E).essImage F ↔ ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
      P.toFunctor.map f = P.toFunctor.map g → F.toFunctor.map f = F.toFunctor.map g := by
  refine ⟨fun ⟨G, ⟨i⟩⟩ X Y f g h ↦ ?_, fun h ↦ ?_⟩
  · let j : P.toFunctor ⋙ G.toFunctor ≅ F.toFunctor := toFunctorIso i
    rw [← NatIso.naturality_1 j f, ← NatIso.naturality_1 j g, Functor.comp_map, Functor.comp_map, h]
  · exact essImage_whiskeringLeft_of_quotient hP P.toFunctor.homRel (fun _ _ _ _ hfg ↦ hfg) h

section Extension

variable [P.toFunctor.Full] (hP : P.toFunctor.essImage.retractClosure = ⊤) (F : MonoidalFunctor C E)
  (hF : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), P.toFunctor.map f = P.toFunctor.map g →
    F.toFunctor.map f = F.toFunctor.map g)

/-- The extension along a full strong monoidal functor `P` of a strong monoidal functor `F` that
identifies all morphisms that `P` identifies. By
`full_whiskeringLeft_of_retractClosure_eq_top` and
`faithful_whiskeringLeft_of_retractClosure_eq_top` it is unique up to a unique isomorphism that is
compatible with `extensionIso`. -/
noncomputable def extension : MonoidalFunctor D E :=
  ((essImage_whiskeringLeft_iff_of_retractClosure_eq_top hP F).2 hF).witness

/-- The restriction of the extension of `F` along `P` is `F`. -/
noncomputable def extensionIso : (whiskeringLeft P E).obj (extension hP F hF) ≅ F :=
  ((essImage_whiskeringLeft_iff_of_retractClosure_eq_top hP F).2 hF).getIso

end Extension

end TauCeti.MonoidalFunctor
