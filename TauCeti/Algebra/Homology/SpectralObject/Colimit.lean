/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import TauCeti.Algebra.Homology.SpectralSequence.Colimit
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory

/-!
# Colimits of spectral objects

Let `C` be an abelian category in which colimits of shape `J` exist and are exact. Then a diagram
`F : J ⥤ SpectralObject C ι` of spectral objects has a colimit, computed objectwise: `H^n(f)` of
the colimit is the colimit of the `H^n(f)` of the spectral objects `F.obj j`, its connecting maps
are the colimits of the connecting maps, and its long exact sequences are exact since colimits of
shape `J` are.

The spectral sequence of a spectral object is compatible with these colimits
(`CategoryTheory.Abelian.SpectralObject.preservesColimitsOfShape_spectralSequenceFunctor`), since
the objects of its pages are homology objects `E^n(f₁, f₂, f₃)` of connecting maps. So a colimit of
spectral sequences of spectral objects, taken page by page, is again the spectral sequence of a
spectral object, and the convergence theorems for spectral objects apply to it. In particular it
has an abutment, the colimit of the abutments, with a filtration.

## Main definitions

* `CategoryTheory.Abelian.SpectralObject.HFunctor C ι n`: the functor `X ↦ X.H n`.
* `CategoryTheory.Abelian.SpectralObject.EFunctor C f₁ f₂ f₃ n₀ n₁ n₂`: the functor
  `X ↦ X.E f₁ f₂ f₃ n₀ n₁ n₂`.
* `CategoryTheory.Abelian.SpectralObject.spectralSequenceFunctor C data`: the functor sending a
  spectral object to its spectral sequence.

## Main results

* `CategoryTheory.Abelian.SpectralObject.isColimitOfH`: a cocone of spectral objects is a colimit
  as soon as its cocones of objects `H^n(f)` are.
* `CategoryTheory.Abelian.SpectralObject.hasColimitsOfShape`,
  `CategoryTheory.Abelian.SpectralObject.preservesColimitsOfShape_HFunctor`,
  `CategoryTheory.Abelian.SpectralObject.preservesColimitsOfShape_EFunctor`: spectral objects have
  the exact colimits of `C`, and the functors `H^n` and `E^n(f₁, f₂, f₃)` preserve them.
* `CategoryTheory.Abelian.SpectralObject.preservesColimitsOfShape_spectralSequenceFunctor`: the
  spectral sequence of a colimit of spectral objects is the colimit of their spectral sequences.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Theorem 2.6.15 (filtered colimits of modules are exact).
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

section HFunctor

variable (C ι : Type*) [Category* C] [Abelian C] [Category* ι]

/-- The functor sending a spectral object `X` to the functor `X.H n`. -/
@[expose, implicit_reducible, simps]
def HFunctor (n : ℤ) : SpectralObject C ι ⥤ ComposableArrows ι 1 ⥤ C where
  obj X := X.H n
  map φ := φ.hom n

end HFunctor

section Colimit

variable {C ι J : Type*} [Category* C] [Abelian C] [Category* ι] [Category* J]
  {F : J ⥤ SpectralObject C ι}

/-- **A cocone of spectral objects is a colimit if its cocones of objects `H^n(f)` are.** -/
noncomputable def isColimitOfH (s : Cocone F)
    (hs : ∀ n D, IsColimit ((HFunctor C ι n ⋙ (evaluation _ _).obj D).mapCocone s)) :
    IsColimit s :=
  have hH (n : ℤ) : IsColimit ((HFunctor C ι n).mapCocone s) :=
    evaluationJointlyReflectsColimits _ (hs n)
{ desc t :=
    { hom n := (hH n).desc ((HFunctor C ι n).mapCocone t)
      comm n₀ n₁ hn₁ i j k f g := by
        -- The maps `H^{n₀}(g)` of the legs of `s` are jointly epimorphic.
        refine (hs n₀ (mk₁ g)).hom_ext fun l ↦ ?_
        have h (n : ℤ) (D : ComposableArrows ι 1) : ((s.ι.app l).hom n).app D ≫
            ((hH n).desc ((HFunctor C ι n).mapCocone t)).app D = ((t.ι.app l).hom n).app D :=
          NatTrans.congr_app ((hH n).fac ((HFunctor C ι n).mapCocone t) l) D
        have hsl := (s.ι.app l).comm n₀ n₁ hn₁ f g
        have htl := (t.ι.app l).comm n₀ n₁ hn₁ f g
        dsimp at hsl htl ⊢
        rw [← reassoc_of% hsl, h, reassoc_of% h, htl] }
  fac t j := Hom.ext (funext fun n ↦ (hH n).fac ((HFunctor C ι n).mapCocone t) j)
  uniq t m hm := Hom.ext (funext fun n ↦
    (hH n).uniq ((HFunctor C ι n).mapCocone t) (m.hom n) fun j ↦
      congrArg (fun φ ↦ φ.hom n) (hm j)) }

variable [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- Exact colimits of a diagram of exact sequences are exact. -/
private lemma exact_mk₂_colimMap {P Q R : J ⥤ C} (φ : P ⟶ Q) (ψ : Q ⟶ R)
    (h : ∀ j, (mk₂ (φ.app j) (ψ.app j)).Exact) :
    (mk₂ (colim.map φ) (colim.map ψ)).Exact := by
  have w : φ ≫ ψ = 0 := by
    ext j
    exact (h j).zero 0
  have hS : (ShortComplex.mk φ ψ w).Exact :=
    (ShortComplex.exact_iff_evaluation _).2 fun j ↦ (h j).exact 0
  have := HasExactColimitsOfShape.preservesFiniteLimits (J := J) (C := C)
  exact (hS.map colim).exact_toComposableArrows

variable (F) in
/-- The connecting maps of the spectral objects of a diagram, as a natural transformation of
diagrams in `C`. -/
@[simps]
private def δNatTrans (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) {i k l : ι} (f : i ⟶ k) (g : k ⟶ l) :
    (F ⋙ HFunctor C ι n₀).flip.obj (mk₁ g) ⟶ (F ⋙ HFunctor C ι n₁).flip.obj (mk₁ f) where
  app j := (F.obj j).δ f g n₀ n₁ h
  naturality _ _ φ := ((F.map φ).comm n₀ n₁ h f g).symm

variable (F) in
/-- The objectwise colimit of a diagram of spectral objects, when colimits of shape `J` are
exact. -/
private noncomputable def colimitObj : SpectralObject C ι where
  H n := (F ⋙ HFunctor C ι n).flip ⋙ colim
  δ' n₀ n₁ h :=
    { app D := colim.map
        { app j := ((F.obj j).δ' n₀ n₁ h).app D
          naturality := by
            obtain ⟨_, _, _, f, g, rfl⟩ := mk₂_surjective D
            exact (δNatTrans F n₀ n₁ h f g).naturality }
      naturality D D' φ :=
        (colim.map_comp _ _).symm.trans ((congrArg colim.map (NatTrans.ext (funext fun j ↦
          ((F.obj j).δ' n₀ n₁ h).naturality φ))).trans (colim.map_comp _ _)) }
  exact₁' n₀ n₁ h D := exact_mk₂_colimMap _ _ fun j ↦ (F.obj j).exact₁' n₀ n₁ h D
  exact₂' n D := exact_mk₂_colimMap _ _ fun j ↦ (F.obj j).exact₂' n D
  exact₃' n₀ n₁ h D := exact_mk₂_colimMap _ _ fun j ↦ (F.obj j).exact₃' n₀ n₁ h D

variable (F) in
/-- The objectwise colimit cocone of a diagram of spectral objects. -/
private noncomputable def colimitCocone : Cocone F where
  pt := colimitObj F
  ι :=
    { app j :=
        { hom n := { app D := colimit.ι ((F ⋙ HFunctor C ι n).flip.obj D) j
                     naturality _ _ φ := (colimit.ι_map ((F ⋙ HFunctor C ι n).flip.map φ) j).symm }
          comm n₀ n₁ h _ _ _ f g := (colimit.ι_map (δNatTrans F n₀ n₁ h f g) j).symm }
      naturality _ _ f := Hom.ext (funext fun n ↦ NatTrans.ext (funext fun D ↦
        (colimit.w ((F ⋙ HFunctor C ι n).flip.obj D) f).trans (Category.comp_id _).symm)) }

variable (F) in
/-- The objects `H^n(D)` of the objectwise colimit cocone form a colimit cocone. -/
private noncomputable def isColimitMapCoconeColimitCocone (n : ℤ) (D : ComposableArrows ι 1) :
    IsColimit ((HFunctor C ι n ⋙ (evaluation _ _).obj D).mapCocone (colimitCocone F)) :=
  (colimit.isColimit ((F ⋙ HFunctor C ι n).flip.obj D)).ofIsoColimit
    (Cocone.ext (Iso.refl _) fun _ ↦ Category.comp_id _)

/-- When colimits of shape `J` in `C` exist and are exact, so do colimits of shape `J` of spectral
objects in `C`. -/
instance hasColimitsOfShape : HasColimitsOfShape J (SpectralObject C ι) where
  has_colimit F :=
    ⟨⟨⟨colimitCocone F, isColimitOfH _ (isColimitMapCoconeColimitCocone F)⟩⟩⟩

/-- When colimits of shape `J` are exact, the functors `H^n` preserve them: `H^n(f)` of a colimit
of spectral objects is the colimit of the objects `H^n(f)`. -/
instance preservesColimitsOfShape_HFunctor (n : ℤ) :
    PreservesColimitsOfShape J (HFunctor C ι n) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone
    (isColimitOfH _ (isColimitMapCoconeColimitCocone F))
    (evaluationJointlyReflectsColimits _ (isColimitMapCoconeColimitCocone F n))

end Colimit

section E

variable (C : Type*) {ι : Type*} [Category* C] [Abelian C] [Category* ι]
  {i j k l : ι} (f₁ : i ⟶ j) (f₂ : j ⟶ k) (f₃ : k ⟶ l) (n₀ n₁ n₂ : ℤ)

/-- The functor sending a spectral object `X` to its object `E^{n₁}(f₁, f₂, f₃)`. -/
@[expose, implicit_reducible, simps]
noncomputable def EFunctor (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    SpectralObject C ι ⥤ C where
  obj X := X.E f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂
  map φ := EMap φ f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂
  map_id _ := EMap_id ..
  map_comp _ _ := EMap_comp ..

variable (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂)

/-- The functor sending a spectral object to the short complex of connecting maps whose homology
is `E^{n₁}(f₁, f₂, f₃)`. -/
@[simps]
private noncomputable def shortComplexFunctor : SpectralObject C ι ⥤ ShortComplex C where
  obj X := X.shortComplex f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂
  map φ := shortComplexMapOfHom φ f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂
  map_id _ := shortComplexMapOfHom_id ..
  map_comp _ _ := shortComplexMapOfHom_comp ..

variable {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- The functor `shortComplexFunctor` preserves exact colimits, since its three terms are objects
`H^n(f)`. -/
private instance preservesColimitsOfShape_shortComplexFunctor :
    PreservesColimitsOfShape J (shortComplexFunctor C f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) where
  preservesColimit := ⟨fun hs ↦
    have h (m : ℤ) {a b : ι} (f : a ⟶ b) (G : SpectralObject C ι ⥤ C)
        (e : HFunctor C ι m ⋙ (evaluation _ _).obj (mk₁ f) ≅ G) :=
      have := preservesColimitsOfShape_of_natIso (J := J) e
      isColimitOfPreserves G hs
    ⟨ShortComplex.isColimitOfIsColimitπ _
      (h n₀ f₃ (shortComplexFunctor C f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ⋙ ShortComplex.π₁)
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ (Category.comp_id _).trans
          ((shortComplexMapOfHom_τ₁ φ f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).symm.trans
            (Category.id_comp _).symm)))
      (h n₁ f₂ (shortComplexFunctor C f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ⋙ ShortComplex.π₂)
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ (Category.comp_id _).trans
          ((shortComplexMapOfHom_τ₂ φ f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).symm.trans
            (Category.id_comp _).symm)))
      (h n₂ f₁ (shortComplexFunctor C f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ⋙ ShortComplex.π₃)
        (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦ (Category.comp_id _).trans
          ((shortComplexMapOfHom_τ₃ φ f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂).symm.trans
            (Category.id_comp _).symm)))⟩⟩

/-- When colimits of shape `J` are exact, the object `E^n(f₁, f₂, f₃)` of a colimit of spectral
objects is the colimit of their objects `E^n(f₁, f₂, f₃)`, since homology commutes with exact
colimits. -/
instance preservesColimitsOfShape_EFunctor :
    PreservesColimitsOfShape J (EFunctor C f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂) :=
  preservesColimitsOfShape_of_natIso (F := shortComplexFunctor C f₁ f₂ f₃ n₀ n₁ n₂ hn₁ hn₂ ⋙
    ShortComplex.homologyFunctor C) (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun φ ↦
      (Category.comp_id _).trans
        ((EMap_eq_homologyMap φ ..).symm.trans (Category.id_comp _).symm))

end E

section SpectralSequence

variable {ι κ : Type*} (C : Type*) [Category* C] [Abelian C] [Preorder ι] {c : ℤ → ComplexShape κ}
  {r₀ : ℤ} (data : SpectralSequenceDataCore ι c r₀)
  [∀ X : SpectralObject C ι, X.HasSpectralSequence data]

/-- The functor sending a spectral object to its spectral sequence, for a recipe `data` that
applies to every spectral object, such as `coreE₂Cohomological`. -/
@[expose, implicit_reducible, simps]
noncomputable def spectralSequenceFunctor : SpectralObject C ι ⥤ SpectralSequence C c r₀ where
  obj X := X.spectralSequence data
  map φ := spectralSequenceMap data φ
  map_id _ := spectralSequenceMap_id data
  map_comp φ ψ := spectralSequenceMap_comp data φ ψ

/-- The object at `pq` of the page `r` of the spectral sequence of a spectral object `X` is an
object `E^n(f₁, f₂, f₃)` of `X`, naturally in `X`. -/
private noncomputable def pageXNatIso (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    spectralSequenceFunctor C data ⋙ SpectralSequence.pageFunctor C c r₀ r hr ⋙
        HomologicalComplex.eval C (c r) pq ≅
      EFunctor C (homOfLE (data.le₀₁ r pq)) (homOfLE (data.le₁₂ pq)) (homOfLE (data.le₂₃ r pq))
        (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) :=
  NatIso.ofComponents (fun X ↦ X.spectralSequencePageXIso data r hr pq _ _ _ _ rfl rfl rfl rfl
      (data.deg pq - 1) _ (data.deg pq + 1) rfl (by lia) rfl)
    fun φ ↦ by
      simpa using (spectralSequencePageXIso_hom_comp_EMap data φ r hr pq _ _ _ _ rfl rfl rfl rfl
        (data.deg pq - 1) _ (data.deg pq + 1) rfl (by lia) rfl).symm

/-- **The spectral sequence of a colimit of spectral objects.** When colimits of shape `J` in `C`
are exact, the spectral sequence of a colimit of spectral objects is the colimit of their spectral
sequences. -/
instance preservesColimitsOfShape_spectralSequenceFunctor {J : Type*} [Category* J]
    [HasColimitsOfShape J C] [HasExactColimitsOfShape J C] :
    PreservesColimitsOfShape J (spectralSequenceFunctor C data) where
  preservesColimit := ⟨fun hs ↦
    ⟨SpectralSequence.isColimitOfPage _ fun r hr ↦ HomologicalComplex.isColimitOfEval _ _ fun pq ↦
      have := preservesColimitsOfShape_of_natIso (J := J) (pageXNatIso C data r hr pq).symm
      isColimitOfPreserves (spectralSequenceFunctor C data ⋙
        SpectralSequence.pageFunctor C c r₀ r hr ⋙ HomologicalComplex.eval C (c r) pq) hs⟩⟩

end SpectralSequence

end CategoryTheory.Abelian.SpectralObject
