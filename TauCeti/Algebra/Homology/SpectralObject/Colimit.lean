/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import TauCeti.Algebra.Homology.SpectralObject.ConvergenceBounds
public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import TauCeti.Algebra.Homology.SpectralSequence.Colimit
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Colimits of spectral objects

Let `C` be an abelian category in which colimits of shape `J` exist and are exact. Then a diagram
`F : J ⥤ SpectralObject C ι` of spectral objects has a colimit, computed pointwise: its functor
`H^n` is the pointwise colimit of the functors `H^n` of the spectral objects `F.obj j`, and its
connecting maps are the induced maps of colimits. The long exact sequences of the colimit are
exact because colimits of shape `J` are exact. So every functor `X ↦ X.H n`
(`CategoryTheory.Abelian.SpectralObject.hFunctor`) preserves colimits of shape `J`.

For spectral objects indexed by a preorder and a recipe `data` with a first page computation,
such as `coreE₂Cohomological` for spectral objects indexed by `EInt`, the spectral sequence of a
colimit is the colimit of the spectral sequences
(`CategoryTheory.Abelian.SpectralObject.preservesColimitsOfShape_spectralSequenceFunctor`): the
first page of the spectral sequence of a spectral object has the objects `H^n(f)`, compatibly with
morphisms, so the cocone of first pages is a colimit, and then so are the cocones of all later
pages (`CategoryTheory.SpectralSequence.reflectsColimitsOfShape_pageFunctor`).

Convergence bounds pass to colimits
(`CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.of_isColimit`): a colimit of zero
objects is zero, and a colimit of isomorphisms is an isomorphism. Hence a colimit of spectral
objects with common convergence bounds has a strongly convergent spectral sequence, which is the
colimit of the spectral sequences. This is how the spectral sequence of a direct limit of
filtered complexes with uniformly bounded filtrations, such as the Čech hypercohomology of a
bounded-below complex as a colimit over covers, is shown to converge.

## Main definitions

* `CategoryTheory.Abelian.SpectralObject.hFunctor n`: the functor `X ↦ X.H n`.
* `CategoryTheory.Abelian.SpectralObject.spectralSequenceFunctor data`: the functor sending a
  spectral object to its spectral sequence.

## Main results

* `CategoryTheory.Abelian.SpectralObject.hasColimitsOfShape`: spectral objects have colimits of
  every shape `J` whose colimits exist and are exact in `C`.
* `CategoryTheory.Abelian.SpectralObject.preservesColimitsOfShape_hFunctor`: they are computed
  pointwise.
* `CategoryTheory.Abelian.SpectralObject.preservesColimitsOfShape_spectralSequenceFunctor`: the
  spectral sequence of a colimit is the colimit of the spectral sequences.
* `CategoryTheory.Abelian.SpectralObject.HasConvergenceBounds.of_isColimit`: common convergence
  bounds of the spectral objects of a diagram are convergence bounds of its colimit.
-/

public section

namespace CategoryTheory.Abelian.SpectralObject

open ComposableArrows Limits

variable {C : Type*} [Category* C] [Abelian C]

section Category

variable {ι : Type*} [Category* ι]

/-- The functor sending a spectral object `X` to its functor `H^n`, and a morphism of spectral
objects to its component in degree `n`. -/
@[expose, simps]
def hFunctor (n : ℤ) : SpectralObject C ι ⥤ ComposableArrows ι 1 ⥤ C where
  obj X := X.H n
  map φ := φ.hom n

section Colimit

variable {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

/-- The colimit of a diagram of exact sequences `G₁ ⟶ G₂ ⟶ G₃` is exact, when colimits of shape `J`
are exact. -/
private lemma exact_mk₂_colimMap {G₁ G₂ G₃ : J ⥤ C} (a : G₁ ⟶ G₂) (b : G₂ ⟶ G₃)
    (h : ∀ j, (mk₂ (a.app j) (b.app j)).Exact) : (mk₂ (colimMap a) (colimMap b)).Exact := by
  let S : ShortComplex (J ⥤ C) := ShortComplex.mk a b (by ext j; exact (h j).toIsComplex.zero 0)
  exact ((ShortComplex.exact_of_forall_evaluation S fun j ↦ (h j).exact 0).map
    colim).exact_toComposableArrows

variable (F : J ⥤ SpectralObject C ι)

/-- The connecting maps at `D` of the spectral objects of a diagram `F`, as a morphism of
diagrams. -/
@[simps]
private def δDiagram (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) (D : ComposableArrows ι 2) :
    (F ⋙ hFunctor n₀).flip.obj ((functorArrows ι 1 2 2).obj D) ⟶
      (F ⋙ hFunctor n₁).flip.obj ((functorArrows ι 0 1 2).obj D) where
  app j := ((F.obj j).δ' n₀ n₁ h).app D
  naturality j j' f := by
    obtain ⟨_, _, _, f₁, g₁, rfl⟩ := mk₂_surjective D
    exact ((F.map f).comm n₀ n₁ h f₁ g₁).symm

/-- The pointwise colimit of a diagram of spectral objects: its functor `H^n` is the pointwise
colimit of the functors `H^n`, and its connecting maps are the induced maps of colimits. -/
private noncomputable def colimitCoconePt : SpectralObject C ι where
  H n := (F ⋙ hFunctor n).flip ⋙ colim
  δ' n₀ n₁ h :=
    { app D := colimMap (δDiagram F n₀ n₁ h D)
      naturality D D' α := colimit.hom_ext fun j ↦ by
        have := ((F.obj j).δ' n₀ n₁ h).naturality_assoc α
          (colimit.ι ((F ⋙ hFunctor n₁).flip.obj ((functorArrows ι 0 1 2).obj D')) j)
        simp only [Functor.comp_map] at this
        simp only [Functor.comp_map, colim_map, ι_colimMap, ι_colimMap_assoc, Functor.flip_map_app,
          δDiagram_app, Functor.comp_obj]
        exact this }
  exact₁' n₀ n₁ h D := exact_mk₂_colimMap _ _ fun j ↦ (F.obj j).exact₁' n₀ n₁ h D
  exact₂' n D := exact_mk₂_colimMap _ _ fun j ↦ (F.obj j).exact₂' n D
  exact₃' n₀ n₁ h D := exact_mk₂_colimMap _ _ fun j ↦ (F.obj j).exact₃' n₀ n₁ h D

/-- The pointwise colimit cocone of a diagram of spectral objects. -/
private noncomputable def colimitCocone : Cocone F where
  pt := colimitCoconePt F
  ι :=
    { app j :=
        { hom n := (pointwiseCocone (F ⋙ hFunctor n)).ι.app j
          comm n₀ n₁ h i k l f g := (ι_colimMap (δDiagram F n₀ n₁ h (mk₂ f g)) j).symm }
      naturality j j' f := Hom.ext <| funext fun n ↦ by
        exact (pointwiseCocone (F ⋙ hFunctor n)).ι.naturality f }

/-- The pointwise colimit cocone of a diagram of spectral objects is a colimit cocone. -/
private noncomputable def isColimitColimitCocone : IsColimit (colimitCocone F) where
  desc s :=
    { hom n := (pointwiseIsColimit (F ⋙ hFunctor n)).desc ((hFunctor n).mapCocone s)
      comm n₀ n₁ h i k l f g := colimit.hom_ext fun j ↦ by
        have h₀ := NatTrans.congr_app ((pointwiseIsColimit (F ⋙ hFunctor n₀)).fac
          ((hFunctor n₀).mapCocone s) j) (mk₁ g)
        have h₁ := NatTrans.congr_app ((pointwiseIsColimit (F ⋙ hFunctor n₁)).fac
          ((hFunctor n₁).mapCocone s) j) (mk₁ f)
        dsimp only [colimitCocone, colimitCoconePt, SpectralObject.δ] at h₀ h₁ ⊢
        simp only [NatTrans.comp_app, pointwiseCocone_ι_app_app, Functor.mapCocone_ι_app,
          hFunctor_map] at h₀ h₁
        rw [ι_colimMap_assoc, δDiagram_app]
        exact (congrArg (_ ≫ ·) h₁).trans (((s.ι.app j).comm n₀ n₁ h f g).trans
          ((h₀ =≫ _).symm.trans (Category.assoc _ _ _))) }
  fac s j := Hom.ext <| funext fun n ↦
     (pointwiseIsColimit (F ⋙ hFunctor n)).fac ((hFunctor n).mapCocone s) j
  uniq s m hm := Hom.ext <| funext fun n ↦
     (pointwiseIsColimit (F ⋙ hFunctor n)).uniq ((hFunctor n).mapCocone s) (m.hom n)
      fun j ↦ congrArg (fun φ ↦ Hom.hom φ n) (hm j)

/-- When colimits of shape `J` in `C` exist and are exact, so do colimits of shape `J` of spectral
objects in `C`, computed pointwise. -/
instance hasColimitsOfShape : HasColimitsOfShape J (SpectralObject C ι) where
  has_colimit F := ⟨⟨⟨colimitCocone F, isColimitColimitCocone F⟩⟩⟩

/-- When colimits of shape `J` are exact, the functor `H^n` of a colimit of spectral objects is the
colimit of the functors `H^n`. -/
instance preservesColimitsOfShape_hFunctor (n : ℤ) :
    PreservesColimitsOfShape J (hFunctor (C := C) (ι := ι) n) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone
    (isColimitColimitCocone F) (pointwiseIsColimit (F ⋙ hFunctor n))

end Colimit

end Category

section SpectralSequence

variable {ι κ : Type*} [Preorder ι] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (data : SpectralSequenceDataCore ι c r₀) [∀ X : SpectralObject C ι, X.HasSpectralSequence data]

/-- The functor sending a spectral object to its spectral sequence for the recipe `data`, and a
morphism of spectral objects to the induced morphism of spectral sequences. -/
@[expose, simps]
noncomputable def spectralSequenceFunctor : SpectralObject C ι ⥤ SpectralSequence C c r₀ where
  obj X := X.spectralSequence data
  map φ := spectralSequenceMap data φ

variable {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
  [data.HasFirstPageComputation]

/-- Through the identifications of the first pages with objects `H^n(f)`, the morphism of first
pages induced by a morphism of spectral objects is its component, written with the inverses of
these identifications. -/
private lemma firstPageXIso_inv_naturality {X Y : SpectralObject C ι} (φ : X ⟶ Y) (pq : κ) :
    (φ.hom (data.deg pq)).app (mk₁ (homOfLE (data.le₁₂' pq rfl rfl))) ≫
        (Y.spectralSequenceFirstPageXIso data pq _ _ rfl rfl (data.deg pq) rfl).inv =
      (X.spectralSequenceFirstPageXIso data pq _ _ rfl rfl (data.deg pq) rfl).inv ≫
        ((spectralSequenceMap data φ).hom r₀ le_rfl).f pq := by
  rw [spectralSequenceMap_hom, spectralSequencePageMap_f, Iso.comp_inv_eq, Category.assoc,
    spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom, Iso.inv_hom_id_assoc]

/-- The cocone of objects at `pq` of the first pages of the spectral sequences of a colimit cocone
of spectral objects is a colimit cocone: through the identifications of the first pages with
objects `H^n(f)`, it is the cocone of the objects `H^n(f)`, which is a colimit since colimits of
spectral objects are computed pointwise. -/
private noncomputable def isColimitFirstPageX {F : J ⥤ SpectralObject C ι} {s : Cocone F}
    (hs : IsColimit s) (pq : κ) :
    IsColimit ((HomologicalComplex.eval C (c r₀) pq).mapCocone
      ((SpectralSequence.pageFunctor C c r₀ r₀ le_rfl).mapCocone
        ((spectralSequenceFunctor data).mapCocone s))) :=
  -- the identifications of the first pages with the objects `H^n(f)`, natural in the stage
  let e : F ⋙ hFunctor (data.deg pq) ⋙ (evaluation _ C).obj (mk₁ (homOfLE (data.le₁₂' pq rfl rfl)))
      ≅ F ⋙ spectralSequenceFunctor data ⋙ SpectralSequence.pageFunctor C c r₀ r₀ le_rfl ⋙
        HomologicalComplex.eval C (c r₀) pq :=
    NatIso.ofComponents (fun j ↦ ((F.obj j).spectralSequenceFirstPageXIso data pq _ _ rfl rfl
      (data.deg pq) rfl).symm) fun f ↦ firstPageXIso_inv_naturality data (F.map f) pq
  IsColimit.equivOfNatIsoOfIso e
    ((evaluation _ C).obj (mk₁ (homOfLE (data.le₁₂' pq rfl rfl))) |>.mapCocone
      ((hFunctor (data.deg pq)).mapCocone s))
    ((HomologicalComplex.eval C (c r₀) pq).mapCocone
      ((SpectralSequence.pageFunctor C c r₀ r₀ le_rfl).mapCocone
        ((spectralSequenceFunctor data).mapCocone s)))
    (Cocone.ext (s.pt.spectralSequenceFirstPageXIso data pq _ _ rfl rfl (data.deg pq) rfl).symm
      fun j ↦ (Category.assoc _ _ _).trans ((congrArg
        (((F.obj j).spectralSequenceFirstPageXIso data pq _ _ rfl rfl (data.deg pq) rfl).hom ≫ ·)
          (firstPageXIso_inv_naturality data (s.ι.app j) pq)).trans (Iso.hom_inv_id_assoc _ _)))
    (isColimitOfPreserves ((evaluation _ C).obj (mk₁ (homOfLE (data.le₁₂' pq rfl rfl))))
      (isColimitOfPreserves (hFunctor (data.deg pq)) hs))

/-- When colimits of shape `J` are exact and the recipe `data` has a first page computation, the
spectral sequence of a colimit of spectral objects is the colimit of their spectral sequences. -/
instance preservesColimitsOfShape_spectralSequenceFunctor :
    PreservesColimitsOfShape J (spectralSequenceFunctor (C := C) data) where
  preservesColimit {F} := preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
    (isColimitOfReflects (SpectralSequence.pageFunctor C c r₀ r₀ le_rfl)
      (HomologicalComplex.isColimitOfEval _ _ (isColimitFirstPageX data (colimit.isColimit F))))

end SpectralSequence

section Convergence

variable {J : Type*} [Category* J] [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]
  {F : J ⥤ SpectralObject C EInt} {s : Cocone F} (hs : IsColimit s)

include hs in
/-- **Convergence bounds pass to colimits.** When colimits of shape `J` are exact, common
convergence bounds `a, b` in degree `n` of the spectral objects of a diagram are convergence
bounds of its colimit. -/
theorem HasConvergenceBounds.of_isColimit {n a b : ℤ}
    (h : ∀ j, (F.obj j).HasConvergenceBounds n a b) : s.pt.HasConvergenceBounds n a b := by
  -- evaluating `H^m` at `D` is a colimit
  have hsD (m : ℤ) (D : ComposableArrows EInt 1) :=
    isColimitOfPreserves ((evaluation _ C).obj D) (isColimitOfPreserves (hFunctor m) hs)
  refine ⟨fun i hi ↦ (hsD n _).isZero_pt (Functor.isZero _ fun j ↦ (h j).isZero_H i hi),
    fun i hi ↦ (hsD (n + 1) _).isZero_pt (Functor.isZero _ fun j ↦ (h j).isZero_H_add_one i hi),
    fun j hj ↦ ?_⟩
  -- the map of colimits induced by the isomorphisms `H^n(⊥ ≤ j) ⟶ H^n(⊥ ≤ ⊤)`
  let e := IsColimit.coconePointsIsoOfNatIso (hsD n _) (hsD n _)
    (NatIso.ofComponents (fun k ↦ @asIso _ _ _ _ _ ((h k).isIso_H_map j hj))
      fun f ↦ (((F.map f).hom n).naturality _).symm)
  have : e.hom = (s.pt.H n).map (twoδ₂Toδ₁ (homOfLE (bot_le : (⊥ : EInt) ≤ j))
      (homOfLE (le_top : (j : EInt) ≤ ⊤)) (homOfLE bot_le) (Subsingleton.elim _ _)) :=
    (hsD n _).hom_ext fun k ↦ by
      rw [IsColimit.comp_coconePointsIsoOfNatIso_hom]
      exact ((s.ι.app k).hom n).naturality _
  rw [← this]
  exact e.isIso_hom

end Convergence

end CategoryTheory.Abelian.SpectralObject
