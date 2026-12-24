/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Envelope.Karoubi.Functor
public import TauCeti.CategoryTheory.Monoidal.Functor.Restriction
public import TauCeti.CategoryTheory.Quotient.Monoidal
import TauCeti.CategoryTheory.Functor.Basic
import TauCeti.CategoryTheory.Quotient.Karoubi

/-!
# Descent of monoidal functors along a full monoidal functor

Let `P : C ⥤ D` be a full strong monoidal functor such that every object of `D` is a retract of an
object `P.obj X`, and let `E` be an idempotent complete monoidal category. A strong monoidal functor
`F : C ⥤ E` extends along `P` to a strong monoidal functor `D ⥤ E` exactly when `F` identifies all
morphisms that `P` identifies. If `P` is also faithful, restriction along `P` is an equivalence from
the strong monoidal functors `D ⥤ E` to the strong monoidal functors `C ⥤ E`.

For additive functors the condition says that `F` is zero on the kernel of `P`. No additivity is
needed here. The proof factors `P` through the quotient of `C` by the relation `P.map f = P.map g`.
The second factor is fully faithful, see `TauCeti.CategoryTheory.Quotient.Karoubi`. Its extension to
the idempotent completions is an equivalence, and `F` extends to the idempotent completion because
`E` is idempotent complete.

## Main declarations

* `TauCeti.MonoidalFunctor.isEquivalence_whiskeringLeft_of_retractClosure_eq_top`: the case of a
  fully faithful `P`.
* `TauCeti.MonoidalFunctor.essImage_whiskeringLeft_iff_of_retractClosure_eq_top`: the functors that
  extend along a full `P`.
* `TauCeti.MonoidalFunctor.extension` and `TauCeti.MonoidalFunctor.extensionIso`: the extension, and
  the isomorphism of its restriction with the given functor.
* `TauCeti.MonoidalFunctor.extensionHomEquiv` and `TauCeti.MonoidalFunctor.extensionUniqueIso`: the
  universal property of the extension, for morphisms into it and for a second extension.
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
    have he' : NatTrans.IsMonoidal e.symm.hom := inferInstanceAs (NatTrans.IsMonoidal e.inv)
    -- The fully faithful embedding `C ⥤ Karoubi C` is recovered from `P` and `K.inverse`.
    let c : (P.toFunctor ⋙ toKaroubi D) ⋙ K.inverse ≅ toKaroubi C :=
      Iso.compInverseIso (H := K) e.symm
    have hc : NatTrans.IsMonoidal c.hom := NatTrans.IsMonoidal.isMonoidal_compInverseIso_hom e.symm
    let i : P.toFunctor ⋙ toKaroubi D ⋙ K.inverse ⋙ G ≅ F.toFunctor :=
      (associator P.toFunctor (toKaroubi D) (K.inverse ⋙ G)).symm ≪≫
        (associator (P.toFunctor ⋙ toKaroubi D) K.inverse G).symm ≪≫
        isoWhiskerRight c G ≪≫ F.toFunctor.toKaroubiCompFunctorExtensionIso
    have hi : NatTrans.IsMonoidal i.hom := by
      simp only [i, Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom]
      infer_instance
    -- Instance search does not see through the bundled composite `(whiskeringLeft P E).obj _`, so
    -- `isoMk` gets its source and the monoidality of `i` explicitly.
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

/-- The extension of `F` along `P`, when `r` is a monoidal relation that relates exactly the
morphisms that `P` identifies. -/
private theorem essImage_whiskeringLeft_of_quotient [P.toFunctor.Full]
    (hP : P.toFunctor.essImage.retractClosure = ⊤) {F : MonoidalFunctor C E} (r : HomRel C)
    [r.IsMonoidal] (hr : ∀ (X Y : C) (f g : X ⟶ Y), r f g → P.toFunctor.map f = P.toFunctor.map g)
    (hr' : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), P.toFunctor.map f = P.toFunctor.map g → r f g)
    (hF : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), r f g → F.toFunctor.map f = F.toFunctor.map g) :
    (whiskeringLeft P E).essImage F := by
  have : (of (CategoryTheory.Quotient.lift r P.toFunctor hr)).toFunctor.Full :=
    CategoryTheory.Quotient.full_lift r P.toFunctor hr
  have : (of (CategoryTheory.Quotient.lift r P.toFunctor hr)).toFunctor.Faithful :=
    CategoryTheory.Quotient.faithful_lift r P.toFunctor hr hr'
  obtain ⟨G, ⟨i⟩⟩ := (essSurj_whiskeringLeft_of_retractClosure_eq_top E
    (P := of (CategoryTheory.Quotient.lift r P.toFunctor hr))
      (CategoryTheory.Quotient.retractClosure_essImage_lift_eq_top hr hP)).mem_essImage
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
  have hl : NatTrans.IsMonoidal l.hom := by
    simp only [l, Iso.trans_hom, Iso.symm_hom, isoWhiskerRight_hom, isoWhiskerLeft_hom]
    infer_instance
  -- As above, `isoMk` gets its source and the monoidality of `l` explicitly.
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
    exact (Functor.map_eq_map_iff_of_iso j).1 (by simp only [Functor.comp_map, h])
  · exact essImage_whiskeringLeft_of_quotient hP P.toFunctor.homRel (fun _ _ _ _ hfg ↦ hfg)
      (fun _ _ _ _ hfg ↦ hfg) h

section Extension

variable [P.toFunctor.Full] (hP : P.toFunctor.essImage.retractClosure = ⊤) (F : MonoidalFunctor C E)
  (hF : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), P.toFunctor.map f = P.toFunctor.map g →
    F.toFunctor.map f = F.toFunctor.map g)

/-- The extension along a full strong monoidal functor `P` of a strong monoidal functor `F` that
identifies all morphisms that `P` identifies. Its universal property is `extensionHomEquiv`. By
`extensionUniqueIso` it is unique up to an isomorphism that is compatible with `extensionIso`, and
by `extension_hom_ext` this isomorphism is unique. -/
noncomputable def extension : MonoidalFunctor D E :=
  ((essImage_whiskeringLeft_iff_of_retractClosure_eq_top hP F).2 hF).witness

/-- The restriction of the extension of `F` along `P` is `F`. -/
noncomputable def extensionIso : (whiskeringLeft P E).obj (extension hP F hF) ≅ F :=
  ((essImage_whiskeringLeft_iff_of_retractClosure_eq_top hP F).2 hF).getIso

variable {F} {G : MonoidalFunctor D E}

/-- **The universal property of the extension.** Morphisms from `G` to the extension of `F` along
`P` correspond to morphisms from the restriction of `G` to `F`. -/
noncomputable def extensionHomEquiv :
    (G ⟶ extension hP F hF) ≃ ((whiskeringLeft P E).obj G ⟶ F) :=
  have := full_whiskeringLeft_of_retractClosure_eq_top E hP
  have := faithful_whiskeringLeft_of_retractClosure_eq_top E hP
  (FullyFaithful.ofFullyFaithful (whiskeringLeft P E)).homEquiv.trans
    (extensionIso hP F hF).homToEquiv

@[simp]
theorem extensionHomEquiv_apply (τ : G ⟶ extension hP F hF) :
    extensionHomEquiv hP hF τ = (whiskeringLeft P E).map τ ≫ (extensionIso hP F hF).hom :=
  (rfl)

@[reassoc (attr := simp)]
theorem map_extensionHomEquiv_symm_comp (α : (whiskeringLeft P E).obj G ⟶ F) :
    (whiskeringLeft P E).map ((extensionHomEquiv hP hF).symm α) ≫ (extensionIso hP F hF).hom = α :=
  (extensionHomEquiv hP hF).apply_symm_apply α

/-- Two morphisms into the extension are equal if their restrictions along `P` agree after
composition with `extensionIso`. -/
theorem extension_hom_ext {τ σ : G ⟶ extension hP F hF}
    (h : (whiskeringLeft P E).map τ ≫ (extensionIso hP F hF).hom =
      (whiskeringLeft P E).map σ ≫ (extensionIso hP F hF).hom) : τ = σ :=
  (extensionHomEquiv hP hF).injective h

/-- Each functor `G` whose restriction along `P` is isomorphic to `F` is isomorphic to the extension
of `F`. -/
noncomputable def extensionUniqueIso (i : (whiskeringLeft P E).obj G ≅ F) :
    G ≅ extension hP F hF :=
  have := full_whiskeringLeft_of_retractClosure_eq_top E hP
  have := faithful_whiskeringLeft_of_retractClosure_eq_top E hP
  (whiskeringLeft P E).preimageIso (i ≪≫ (extensionIso hP F hF).symm)

@[reassoc (attr := simp)]
theorem map_extensionUniqueIso_hom_comp (i : (whiskeringLeft P E).obj G ≅ F) :
    (whiskeringLeft P E).map (extensionUniqueIso hP hF i).hom ≫ (extensionIso hP F hF).hom =
      i.hom := by
  simp [extensionUniqueIso]

end Extension

end TauCeti.MonoidalFunctor
