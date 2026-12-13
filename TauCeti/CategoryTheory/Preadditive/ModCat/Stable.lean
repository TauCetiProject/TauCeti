/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Stable.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Proj
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Equivalence

/-!
# Finitely presented functors modulo projectives

For a preadditive category `C`, the stable category of finitely presented functors is the
quotient by maps factoring through finitely generated projectives. The inclusion
`ModCat.ofFinitelyPresented` induces a fully faithful functor to the projective stable category
of `ModCat.{v} C`, where the value universe `v` is the hom universe of `C`. A factorization
through a projective lifts along a finite free epimorphism onto the target by
`ExactStructure.mem_projectiveStableIdeal_iff_of_isDeflation`. The comparison then uses
`MorphismIdeal.map`. The ring analogue is `FGModuleCat.projectiveStableIdeal_eq_comap`.

A morphism between finitely generated projectives determines an object of the finite stable
category by taking its cokernel. The construction uses the cokernel closure from
`IsFinitelyPresentedFunctor.cokernel`, and
`ModCat.isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation` supplies such a
representative for every object. These objects are the inputs to stable transpose duality.
Functorially in the presentation, `ModCat.StableFP.ofPresentationFunctor` is full and
essentially surjective, and `ModCat.StableFP.ofPresentationFunctor_map_eq_zero_iff` describes
its kernel: a morphism `a : f ⟶ g` of presentations vanishes stably exactly when
`f ≫ a.right = f ≫ s ≫ g` for some `s`. In the projective stable category of all modules, a
stable map `u` between classes of presentations becomes a stable map of the cokernels
(`ModCat.StableFP.cokernelProjectiveStableMap`), the class of the induced map of cokernels when `u`
comes from a morphism of presentations.

## References

* M. Auslander and M. Bridger, *Stable module theory*, Mem. Amer. Math. Soc. 94 (1969),
  Definition 1.43 and Lemma 2.2, for the projective stabilization and the finite projective
  factorization over rings.
-/

public section

open CategoryTheory Limits

noncomputable section

universe v u

namespace TauCeti.ModCat

variable (C : Type u) [Category.{v} C] [Preadditive C]

/-- The category of finitely presented functors modulo maps through finitely generated
projective modules. -/
abbrev StableFP := (projInMod C).factorIdeal.Quotient

/-- The quotient functor to the stable category of finitely presented functors. -/
abbrev stableFPFunctor : (isFinitelyPresentedFunctor C).FullSubcategory ⥤ StableFP C :=
  (projInMod C).factorIdeal.quotientFunctor

/-- A morphism vanishes in the stable quotient exactly when it factors through a finitely
generated projective. -/
@[simp high]
theorem stableFPFunctor_map_eq_zero_iff {X Y : (isFinitelyPresentedFunctor C).FullSubcategory}
    {f : X ⟶ Y} :
    (stableFPFunctor C).map f = 0 ↔ (projInMod C).FactorsThrough f := by
  have : HasBinaryBiproducts (isFinitelyPresentedFunctor C).FullSubcategory := .of_hasBinaryProducts
  rw [MorphismIdeal.quotientFunctor_map_eq_zero_iff, ObjectProperty.mem_factorIdeal_iff]

/-- An object vanishes in the stable quotient exactly when its underlying module is
projective. -/
@[simp high]
theorem isZero_stableFPFunctor_obj_iff (X : (isFinitelyPresentedFunctor C).FullSubcategory) :
    IsZero ((stableFPFunctor C).obj X) ↔ Projective ((ofFinitelyPresented C).obj X) := by
  rw [IsZero.iff_id_eq_zero, ← (stableFPFunctor C).map_id, stableFPFunctor_map_eq_zero_iff,
    ObjectProperty.factorsThrough_id_iff, projInMod_iff]

/-- Between finitely presented modules, the ideal of maps through finitely generated projectives
is the restriction of the ambient projective stable ideal. -/
theorem projInMod_factorIdeal_eq_comap :
    (projInMod C).factorIdeal =
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableIdeal.comap
        (ofFinitelyPresented C) := by
  let F := ofFinitelyPresented C
  let E := ExactStructure.abelian (ModCat.{v} C)
  have hProj : projInMod C = E.isProjective.inverseImage F := by
    funext X
    exact propext ((projInMod_iff C X).trans (ExactStructure.abelian_isProjective_iff _).symm)
  rw [hProj]
  apply E.factorIdeal_inverseImage_isProjective_eq_comap F
  intro Y
  have hY : IsFinitelyPresentedFunctor (F.obj Y).obj := by
    simpa only [F, ObjectProperty.ιOfLE_obj_obj] using Y.property
  obtain ⟨Q, hQ, p, hp⟩ :=
    isFinitelyGeneratedFunctor_iff_exists_epi_finiteFree.1 hY.isFinitelyGeneratedFunctor
  let P : (isFinitelyPresentedFunctor C).FullSubcategory :=
    ⟨Q.obj, isFinitelyPresentedFunctor_of_isFiniteFree hQ⟩
  have hP : F.obj P = Q := ObjectProperty.FullSubcategory.ext (ObjectProperty.ιOfLE_obj_obj _ _)
  let e := eqToIso hP
  refine ⟨P, F.preimage (e.hom ≫ p), ?_, ?_⟩
  · exact hP.symm ▸
      (ExactStructure.abelian_isProjective_iff Q).2 (projective_of_isFiniteFree hQ)
  · rw [Functor.map_preimage]
    exact E.isDeflation_comp _ _ (E.deflations.of_isIso e.hom)
      ((ExactStructure.abelian_isDeflation_iff p).2 hp)

/-- The inclusion of finitely presented functors induces a functor to the projective stable
category of `ModCat.{v} C`, where the module value universe `v` is the hom universe of `C`. -/
def stableFPToProjectiveStable :
    StableFP C ⥤ (ExactStructure.abelian (ModCat.{v} C)).ProjectiveStableCategory :=
  (projInMod C).factorIdeal.map _ (ofFinitelyPresented C)
    (projInMod_factorIdeal_eq_comap C).le

/-- The stable comparison composed with the quotient functor is the inclusion followed by the
ambient stable quotient. -/
@[simp]
theorem stableFPFunctor_comp_stableFPToProjectiveStable :
    stableFPFunctor C ⋙ stableFPToProjectiveStable C =
      ofFinitelyPresented C ⋙ (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor :=
  MorphismIdeal.quotientFunctor_comp_map _ _ _ _

instance : (stableFPToProjectiveStable C).Additive := by
  unfold stableFPToProjectiveStable
  infer_instance

instance : (stableFPToProjectiveStable C).Full := by
  unfold stableFPToProjectiveStable
  infer_instance

instance : (stableFPToProjectiveStable C).Faithful := by
  unfold stableFPToProjectiveStable
  exact (MorphismIdeal.faithful_map_iff _ _ _ _).2 (projInMod_factorIdeal_eq_comap C).ge

/-- The stable comparison takes an object to the class of its underlying module. -/
@[simp]
theorem stableFPToProjectiveStable_obj (X : StableFP C) :
    (stableFPToProjectiveStable C).obj X =
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj
        ((ofFinitelyPresented C).obj X.as) := by
  rw [← (projInMod C).factorIdeal.quotientFunctor_obj_as X]
  exact MorphismIdeal.map_obj_quotientFunctor_obj _ _ _ _ _

/-- The stable comparison sends a morphism class to the class of the underlying module
morphism. -/
@[simp]
theorem stableFPToProjectiveStable_map_stableFPFunctor_map
    {X Y : (isFinitelyPresentedFunctor C).FullSubcategory} (f : X ⟶ Y) :
    (stableFPToProjectiveStable C).map ((stableFPFunctor C).map f) ≫
        eqToHom (stableFPToProjectiveStable_obj C ((stableFPFunctor C).obj Y)) =
      eqToHom (stableFPToProjectiveStable_obj C ((stableFPFunctor C).obj X)) ≫
        (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map
          ((ofFinitelyPresented C).map f) :=
  MorphismIdeal.map_map_quotientFunctor_map _ _ _ _ _

variable {C}

/-- The stable class of the cokernel of a morphism from a finitely generated module to a
finitely presented module. -/
def StableFP.ofCokernel {M N : ModCat.{v} C} (f : M ⟶ N)
    (hM : IsFinitelyGeneratedFunctor M.obj) (hN : IsFinitelyPresentedFunctor N.obj) :
    StableFP C := by
  let F := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).ι
  have := (additiveFunctor Cᵒᵖ AddCommGrpCat.{v}).preservesCokernels_ι f
  exact (stableFPFunctor C).obj ⟨(cokernel f).obj,
    (IsFinitelyPresentedFunctor.cokernel (F.map f) hM hN).of_iso (PreservesCokernel.iso F f).symm⟩

/-- The class of the cokernel of a presentation by finitely generated projectives. -/
abbrev StableFP.ofPresentation {P₁ P₀ : (proj C).FullSubcategory} (f : P₁ ⟶ P₀) : StableFP C :=
  ofCokernel f.hom (isFinitelyGeneratedFunctor_of_proj P₁)
    (proj_iff_projective_and_isFinitelyPresentedFunctor.1 P₀.property).2

/-- The module representing a stable cokernel class is the original cokernel. -/
@[simp]
theorem StableFP.ofFinitelyPresented_obj_ofCokernel_as {M N : ModCat.{v} C} (f : M ⟶ N)
    (hM : IsFinitelyGeneratedFunctor M.obj) (hN : IsFinitelyPresentedFunctor N.obj) :
    (ofFinitelyPresented C).obj (ofCokernel f hM hN).as = cokernel f := by
  unfold ofCokernel
  exact ObjectProperty.FullSubcategory.ext (ObjectProperty.ιOfLE_obj_obj _ _)

/-- Every object of the finite stable category is isomorphic to the class of a cokernel
of a morphism between finitely generated projectives. -/
theorem StableFP.exists_iso_ofPresentation (X : StableFP C) :
    ∃ (P₁ P₀ : (proj C).FullSubcategory) (f : P₁ ⟶ P₀),
      Nonempty (ofPresentation f ≅ X) := by
  let M := (ofFinitelyPresented C).obj X.as
  have hM : IsFinitelyPresentedFunctor M.obj := by
    simpa only [M, ObjectProperty.ιOfLE_obj_obj] using X.as.property
  obtain ⟨U, V, hU, hV, d, _, _, ⟨hc⟩⟩ :=
    isFinitelyPresentedFunctor_iff_exists_finiteFree_presentation.1 hM
  let P₁ : (proj C).FullSubcategory := ⟨U, proj_of_isFiniteFree hU⟩
  let P₀ : (proj C).FullSubcategory := ⟨V, proj_of_isFiniteFree hV⟩
  refine ⟨P₁, P₀, ObjectProperty.homMk d, ⟨(stableFPToProjectiveStable C).preimageIso ?_⟩⟩
  simp only [stableFPToProjectiveStable_obj, ofPresentation, ofFinitelyPresented_obj_ofCokernel_as]
  exact (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.mapIso
    ((cokernelIsCokernel d).coconePointUniqueUpToIso hc)

namespace StableFP

variable (C) in
/-- The class in the finite stable category `underline{mod C}` of the cokernel of a
presentation by finitely generated projectives. -/
def ofPresentationFunctor : Arrow (proj C).FullSubcategory ⥤ StableFP C :=
  presentationCokernel C ⋙ stableFPFunctor C

/-- The functor `ofPresentationFunctor` is the cokernel followed by the stable quotient. -/
theorem ofPresentationFunctor_eq :
    ofPresentationFunctor C = presentationCokernel C ⋙ stableFPFunctor C := by
  rw [ofPresentationFunctor]

instance : (ofPresentationFunctor C).Additive := by
  rw [ofPresentationFunctor_eq]
  infer_instance

/-- The functor `ofPresentationFunctor` takes a presentation to the class of its cokernel. -/
@[simp]
theorem ofPresentationFunctor_obj (f : Arrow (proj C).FullSubcategory) :
    (ofPresentationFunctor C).obj f = ofPresentation f.hom := by
  rw [ofPresentationFunctor_eq,
    ← (projInMod C).factorIdeal.quotientFunctor_obj_as (ofPresentation f.hom)]
  exact congrArg (stableFPFunctor C).obj (ObjectProperty.FullSubcategory.ext
    (congrArg ObjectProperty.FullSubcategory.obj (ofFinitelyPresented_obj_ofCokernel_as f.hom.hom
      (isFinitelyGeneratedFunctor_of_proj f.left)
      (proj_iff_projective_and_isFinitelyPresentedFunctor.1 f.right.property).2)).symm)

/-- Every stable map between cokernels of presentations is induced by a morphism of
presentations. -/
instance : (ofPresentationFunctor C).Full := by
  rw [ofPresentationFunctor_eq]
  refine ⟨fun {f g} φ ↦ ?_⟩
  obtain ⟨m, rfl⟩ := (stableFPFunctor C).map_surjective φ
  let m' : cokernel f.hom.hom ⟶ cokernel g.hom.hom := ObjectProperty.homMk m.hom
  let a₀ := Projective.factorThru (cokernel.π f.hom.hom ≫ m') (cokernel.π g.hom.hom)
  have h₀ : (f.hom.hom ≫ a₀) ≫ cokernel.π g.hom.hom = 0 := by
    simp [a₀]
  let a₁ := (ShortComplex.exact_cokernel g.hom.hom).liftFromProjective _ h₀
  have h₁ : a₁ ≫ g.hom.hom = f.hom.hom ≫ a₀ :=
    (ShortComplex.exact_cokernel g.hom.hom).liftFromProjective_comp _ h₀
  refine ⟨Arrow.homMk (ObjectProperty.homMk a₁) (ObjectProperty.homMk a₀)
    (ObjectProperty.hom_ext _ h₁), ?_⟩
  refine congrArg (stableFPFunctor C).map (ObjectProperty.hom_ext _ ?_)
  -- `m'` repackages `m.hom` as a morphism of modules, with the same underlying map.
  have hm : m'.hom = m.hom := ObjectProperty.homMk_hom _
  rw [presentationCokernel_map_hom, ← hm]
  refine congrArg InducedCategory.Hom.hom (coequalizer.hom_ext ?_)
  simp [a₀, m']

instance : (ofPresentationFunctor C).EssSurj where
  mem_essImage X := by
    obtain ⟨P₁, P₀, f, ⟨e⟩⟩ := exists_iso_ofPresentation X
    exact ⟨Arrow.mk f, ⟨eqToIso (ofPresentationFunctor_obj (Arrow.mk f)) ≪≫ e⟩⟩

/-- A morphism `a : f ⟶ g` of presentations vanishes in the finite stable category exactly when
`f ≫ a.right` factors as `f ≫ s ≫ g`, that is, when `a` is homotopic to a morphism whose right
component kills `f`. -/
theorem ofPresentationFunctor_map_eq_zero_iff {f g : Arrow (proj C).FullSubcategory}
    (a : f ⟶ g) :
    (ofPresentationFunctor C).map a = 0 ↔
      ∃ s : f.right ⟶ g.left, f.hom ≫ s ≫ g.hom = f.hom ≫ a.right := by
  have hg := ShortComplex.exact_cokernel g.hom.hom
  let m := (coker (ModCat.{v} C)).map ((proj C).ι.mapArrow.map a)
  rw [ofPresentationFunctor_eq, Functor.comp_map, stableFPFunctor_map_eq_zero_iff,
    ObjectProperty.factorsThrough_iff]
  constructor
  · -- A factorization through a projective `Q` lifts along the cokernel projection
    -- `g.right ⟶ coker g`, since `Q` is projective.
    rintro ⟨Q, hQ, i, p, hip⟩
    rw [projInMod_iff] at hQ
    let ψ := Projective.factorThru (ObjectProperty.homMk p.hom :
      (ofFinitelyPresented C).obj Q ⟶ cokernel g.hom.hom) (cokernel.π g.hom.hom)
    let t := cokernel.π f.hom.hom ≫
      (ObjectProperty.homMk i.hom : cokernel f.hom.hom ⟶ (ofFinitelyPresented C).obj Q) ≫ ψ
    have hm : m = (ObjectProperty.homMk i.hom :
        cokernel f.hom.hom ⟶ (ofFinitelyPresented C).obj Q) ≫ ObjectProperty.homMk p.hom :=
      ObjectProperty.hom_ext _ (congrArg
        (fun φ : (presentationCokernel C).obj f ⟶ (presentationCokernel C).obj g ↦ φ.hom) hip)
    have ht : (a.right.hom - t) ≫ cokernel.π g.hom.hom = 0 := by
      have : a.right.hom ≫ cokernel.π g.hom.hom = cokernel.π f.hom.hom ≫ m := by simp [m]
      simp [t, ψ, this, hm]
    have hl : hg.liftFromProjective _ ht ≫ g.hom.hom = a.right.hom - t :=
      hg.liftFromProjective_comp _ ht
    refine ⟨ObjectProperty.homMk (hg.liftFromProjective _ ht), ObjectProperty.hom_ext _ ?_⟩
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
    simp [hl, Preadditive.comp_sub, t]
  · -- Conversely `a.right - s ≫ g` kills `f`, so the map of cokernels factors through
    -- the projective `g.right`.
    rintro ⟨s, hs⟩
    have hs' : f.hom.hom ≫ (a.right.hom - s.hom ≫ g.hom.hom) = 0 := by
      have := congrArg InducedCategory.Hom.hom hs
      simp only [ObjectProperty.FullSubcategory.comp_hom] at this
      simp [Preadditive.comp_sub, this]
    let ψ := cokernel.desc f.hom.hom _ hs'
    let Q : (isFinitelyPresentedFunctor C).FullSubcategory := ⟨g.right.obj.obj,
      (proj_iff_projective_and_isFinitelyPresentedFunctor.1 g.right.property).2⟩
    refine ⟨Q, (projInMod_iff C Q).2 (inferInstanceAs (Projective g.right.obj)),
      ObjectProperty.homMk ψ.hom, ObjectProperty.homMk (cokernel.π g.hom.hom).hom, ?_⟩
    have h : m = ψ ≫ cokernel.π g.hom.hom := by
      refine coequalizer.hom_ext ?_
      simp [m, ψ, Preadditive.sub_comp]
    exact ObjectProperty.hom_ext _
      (congrArg (fun φ : cokernel f.hom.hom ⟶ cokernel g.hom.hom ↦ φ.hom) h)

variable (C) in
/-- In the projective stable category of all modules, the class of the cokernel of a presentation
is the stable class of the cokernel, naturally in the presentation. -/
def ofPresentationFunctorCompStableFPToProjectiveStableIso :
    ofPresentationFunctor C ⋙ stableFPToProjectiveStable C ≅
      presentationCokernel C ⋙ ofFinitelyPresented C ⋙
        (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor :=
  eqToIso (by
    rw [ofPresentationFunctor_eq, Functor.assoc, stableFPFunctor_comp_stableFPToProjectiveStable])

/-- A stable map `u : coker g ⟶ coker f` between cokernels of presentations, as a map in the
projective stable category of all modules. -/
def cokernelProjectiveStableMap {f g : Arrow (proj C).FullSubcategory}
    (u : (ofPresentationFunctor C).obj g ⟶ (ofPresentationFunctor C).obj f) :
    (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel g.hom.hom) ⟶
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.obj (cokernel f.hom.hom) :=
  (ofPresentationFunctorCompStableFPToProjectiveStableIso C).inv.app g ≫
    (stableFPToProjectiveStable C).map u ≫
      (ofPresentationFunctorCompStableFPToProjectiveStableIso C).hom.app f

/-- The stable class of a morphism `a` of presentations is the stable class of the induced map
of cokernels. -/
@[simp]
theorem cokernelProjectiveStableMap_ofPresentationFunctor_map
    {f g : Arrow (proj C).FullSubcategory} (a : g ⟶ f) :
    cokernelProjectiveStableMap ((ofPresentationFunctor C).map a) =
      (ExactStructure.abelian (ModCat.{v} C)).projectiveStableFunctor.map
        ((ofFinitelyPresented C).map ((presentationCokernel C).map a)) := by
  have h := (ofPresentationFunctorCompStableFPToProjectiveStableIso C).hom.naturality a
  dsimp only [Functor.comp_map] at h
  -- The objects of the two composites agree only up to unfolding the functors, so the
  -- naturality square is applied by unification rather than by rewriting.
  exact (congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_app_assoc _ _ _)

/-- The cokernel stable map of the identity is the identity. -/
@[simp]
theorem cokernelProjectiveStableMap_id (f : Arrow (proj C).FullSubcategory) :
    cokernelProjectiveStableMap (𝟙 ((ofPresentationFunctor C).obj f)) = 𝟙 _ := by
  rw [← (ofPresentationFunctor C).map_id, cokernelProjectiveStableMap_ofPresentationFunctor_map]
  simp only [CategoryTheory.Functor.map_id]
  rfl

/-- The cokernel stable map preserves composition. -/
@[simp]
theorem cokernelProjectiveStableMap_comp {f g h : Arrow (proj C).FullSubcategory}
    (u : (ofPresentationFunctor C).obj h ⟶ (ofPresentationFunctor C).obj g)
    (u' : (ofPresentationFunctor C).obj g ⟶ (ofPresentationFunctor C).obj f) :
    cokernelProjectiveStableMap (u ≫ u') =
      cokernelProjectiveStableMap u ≫ cokernelProjectiveStableMap u' := by
  obtain ⟨a, rfl⟩ := (ofPresentationFunctor C).map_surjective u
  obtain ⟨a', rfl⟩ := (ofPresentationFunctor C).map_surjective u'
  rw [← Functor.map_comp, cokernelProjectiveStableMap_ofPresentationFunctor_map,
    cokernelProjectiveStableMap_ofPresentationFunctor_map,
    cokernelProjectiveStableMap_ofPresentationFunctor_map]
  simp only [Functor.map_comp]
  rfl

/-- The cokernel stable map of zero is zero. -/
@[simp]
theorem cokernelProjectiveStableMap_zero (f g : Arrow (proj C).FullSubcategory) :
    cokernelProjectiveStableMap
        (0 : (ofPresentationFunctor C).obj g ⟶ (ofPresentationFunctor C).obj f) = 0 := by
  rw [← (ofPresentationFunctor C).map_zero, cokernelProjectiveStableMap_ofPresentationFunctor_map]
  simp only [Functor.map_zero]
  rfl

/-- The cokernel stable map preserves addition. -/
@[simp]
theorem cokernelProjectiveStableMap_add {f g : Arrow (proj C).FullSubcategory}
    (u u' : (ofPresentationFunctor C).obj g ⟶ (ofPresentationFunctor C).obj f) :
    cokernelProjectiveStableMap (u + u') =
      cokernelProjectiveStableMap u + cokernelProjectiveStableMap u' := by
  obtain ⟨a, rfl⟩ := (ofPresentationFunctor C).map_surjective u
  obtain ⟨a', rfl⟩ := (ofPresentationFunctor C).map_surjective u'
  rw [← Functor.map_add, cokernelProjectiveStableMap_ofPresentationFunctor_map,
    cokernelProjectiveStableMap_ofPresentationFunctor_map,
    cokernelProjectiveStableMap_ofPresentationFunctor_map]
  simp only [Functor.map_add]
  rfl

end StableFP

end TauCeti.ModCat
