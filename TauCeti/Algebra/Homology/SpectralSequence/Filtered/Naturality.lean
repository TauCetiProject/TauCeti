/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
public import TauCeti.Algebra.Homology.SpectralObject.Basic
public import TauCeti.Algebra.Homology.SpectralObject.Naturality
public import TauCeti.Algebra.Homology.SpectralObject.SpectralSequenceMap
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Convergence
public import TauCeti.Algebra.Homology.SpectralSequence.Filtered.Page

/-!
# Naturality of the spectral object and spectral sequence of a filtered complex

A natural transformation `α : F ⟶ G` of functors `ι ⥤ CochainComplex C ℤ` induces a morphism of
spectral objects `CochainComplex.spectralObjectMap α` (in
`TauCeti.Algebra.Homology.SpectralSequence.Filtered.SpectralObject`), which on `H^n(f)` is the map
in cohomology of the induced morphism of mapping cones. When `F.map f` and `G.map f` are
monomorphisms, for instance for a morphism of filtrations, it is the map in cohomology of the
induced morphism of cokernels, that is, of graded pieces
(`CochainComplex.spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom`).

A morphism of complexes `f : K ⟶ L` sending each piece `F n` of an increasing filtration of `K`
into the piece `G n` of an increasing filtration of `L` induces a morphism of their functors
`CochainComplex.filtrationFunctorMap f hf : filtrationFunctor F hF ⟶ filtrationFunctor G hG`,
compatibly with identities and composition, and hence, through `spectralObjectMap`, a morphism of
their spectral sequences. On the first page, whose objects are the cohomology of graded pieces,
that morphism is the map in cohomology of the induced morphisms of graded pieces
(`CochainComplex.spectralSequenceFirstPageXIsoCokernel_hom_naturality`).
On a later page `r`, whose object at `(p, q)` is represented by elements of the cohomology of the
quotient `F_{q+1}/F_{q-r+2}` (in `TauCeti.Algebra.Homology.SpectralSequence.Filtered.Page`), the
morphism sends the element represented by `x` to the element represented by the image of `x` under
the induced morphism of quotients (`CochainComplex.toSpectralSequencePageX_naturality`), and
dually through the embeddings (`CochainComplex.fromSpectralSequencePageX_naturality`). On the
abutment, identified with the cohomology of the filtered complex by `filtrationAbutmentIso`, the
morphism of spectral objects is the map in cohomology of the morphism of complexes
(`CochainComplex.spectralObjectMap_filtrationFunctorMap_hom_app_comp_filtrationAbutmentIso_hom`),
and on the pieces of the image filtrations it is the map `H^n(F_q) ⟶ H^n(G_q)`
(`CochainComplex.toFiltrationAbutmentFiltration_naturality`). For finite filtrations, the morphism
of spectral sequences induced by a morphism of filtrations is the induced map on the graded pieces
of the abutments (`CochainComplex.filtrationSpectralSequencePageXIsoGradedOfFinite_hom_naturality`).

A natural transformation whose components are quasi-isomorphisms induces an isomorphism of
spectral objects (`CochainComplex.isIso_spectralObjectMap`): on each `H^n(f)` it is the map in
cohomology of a morphism of mapping cones, which is a quasi-isomorphism by the five lemma
(`CochainComplex.mappingCone.quasiIso_map`).

## Main definitions

* `CochainComplex.filtrationFunctorMap`: the morphism of filtration functors induced by a
  morphism of filtered complexes.
* `CochainComplex.filtrationSpectralSequenceIso`: the isomorphism of spectral sequences induced by
  an isomorphism of filtered complexes.

## Main results

* `CochainComplex.isIso_spectralObjectMap`: a natural transformation by quasi-isomorphisms induces
  an isomorphism of spectral objects.
* `CochainComplex.spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom`: on graded pieces,
  the morphism of spectral objects is the map in cohomology of the morphism of cokernels.
* `CochainComplex.spectralObjectMap_hom_app_spectralObjectHBotIso_hom`: on `H^n(⊥ ≤ a)`, when
  the objects at `⊥` are zero, the morphism of spectral objects is the map in cohomology of the
  component at `a`.
* `CochainComplex.spectralSequenceFirstPageXIsoCokernel_hom_naturality`:
  on the first page, the morphism of spectral sequences is the map in cohomology of the morphism
  of graded pieces.
* `CochainComplex.toSpectralSequencePageX_naturality`,
  `CochainComplex.fromSpectralSequencePageX_naturality`: on every page `r ≥ 2`, the morphism of
  spectral sequences is the map in cohomology of the morphism of quotients, on representatives and
  through the embeddings.
* `CochainComplex.filtrationFunctorMap_id`, `CochainComplex.filtrationFunctorMap_comp`:
  functoriality of `filtrationFunctorMap`.
* `CochainComplex.quasiIso_filtrationFunctorMap_app`: a quasi-isomorphism of filtered complexes
  restricting to quasi-isomorphisms of the stages indexed by `ℤ` does so on all stages.
* `CochainComplex.spectralObjectMap_filtrationFunctorMap_hom_app_comp_filtrationAbutmentIso_hom`:
  on the abutment, the morphism of spectral objects is the map in cohomology of the morphism of
  complexes.
* `CochainComplex.filtrationAbutmentIso_trans_extendHomologyIso_hom_naturality`: the same for
  complexes extended along an embedding of complex shapes, through the identification of the
  abutment with the homology of the unextended complex.
* `CochainComplex.toFiltrationAbutmentFiltration_naturality`,
  `CochainComplex.filtrationSpectralSequencePageXIsoGradedOfFinite_hom_naturality`: naturality of
  the filtration of the abutment and of strong convergence for finite filtrations.
-/

public section

open CategoryTheory Limits ComposableArrows Abelian.SpectralObject

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] {ι : Type*} [Category* ι]
  {F G : ι ⥤ CochainComplex C ℤ}

/-- On `H^n(f)`, for monomorphisms `F.map f` and `G.map f`, the morphism of spectral objects
induced by `α` is the map in cohomology of the induced morphism of cokernels. -/
lemma spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom (α : F ⟶ G) {i j : ι}
    (f : i ⟶ j) [Mono (F.map f)] [Mono (G.map f)] (n : ℤ) :
    ((spectralObjectMap α).hom n).app (mk₁ f) ≫ (spectralObjectHIsoCokernel G f n).hom =
      (spectralObjectHIsoCokernel F f n).hom ≫
        HomologicalComplex.homologyMap
          (cokernel.map (F.map f) (G.map f) (α.app i) (α.app j) (α.naturality f).symm) n := by
  -- The square of mapping cones and cokernels, from `mappingCone.map_descShortComplex`.
  have key₀ := mappingCone.map_descShortComplex (ShortComplex.cokernelSequence (F.map f))
    (ShortComplex.cokernelSequence (G.map f))
    { τ₁ := α.app i
      τ₂ := α.app j
      τ₃ := cokernel.map (F.map f) (G.map f) (α.app i) (α.app j) (α.naturality f).symm
      comm₁₂ := (α.naturality f).symm
      comm₂₃ := (cokernel.π_desc _ _ _).symm }
  have key := (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    ((congrArg (HomologicalComplex.homologyMap · n) key₀).trans
      (HomologicalComplex.homologyMap_comp _ _ n))
  rw [spectralObjectHIsoCokernel_hom, spectralObjectHIsoCokernel_hom]
  exact (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (spectralObjectMap_hom_app_hIso α f n)).trans <|
    (Category.assoc _ _ _).trans <|
    (congrArg ((spectralObjectHIso F f n).hom ≫ ·) key).trans (Category.assoc _ _ _).symm

/-- Through `spectralObjectHBotIso`, which identifies `H^n(⊥ ≤ a)` with `H^n` of the object at
`a` when the object at `⊥` is zero, the morphism of spectral objects induced by `α` is the map in
cohomology of `α.app a`. -/
@[reassoc]
lemma spectralObjectMap_hom_app_spectralObjectHBotIso_hom {F G : EInt ⥤ CochainComplex C ℤ}
    (hF : IsZero (F.obj ⊥)) (hG : IsZero (G.obj ⊥)) (α : F ⟶ G) (a : EInt) (n : ℤ) :
    ((spectralObjectMap α).hom n).app (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ a))) ≫
        (spectralObjectHBotIso G hG a n).hom =
      (spectralObjectHBotIso F hF a n).hom ≫ HomologicalComplex.homologyMap (α.app a) n := by
  have := mono_of_source_iso_zero (F.map (homOfLE (bot_le : (⊥ : EInt) ≤ a))) hF.isoZero
  have := mono_of_source_iso_zero (G.map (homOfLE (bot_le : (⊥ : EInt) ≤ a))) hG.isoZero
  rw [spectralObjectHBotIso_hom, spectralObjectHBotIso_hom, ← Category.assoc,
    spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom, Category.assoc, Category.assoc,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 2
  rw [← cancel_epi (cokernel.π _)]
  simp

/-- **A quasi-isomorphism of functors to cochain complexes induces an isomorphism of spectral
objects.** If every component of `α : F ⟶ G` is a quasi-isomorphism, then `spectralObjectMap α`
is an isomorphism. -/
instance isIso_spectralObjectMap (α : F ⟶ G) [∀ i, QuasiIso (α.app i)] :
    IsIso (spectralObjectMap α) := by
  refine Abelian.SpectralObject.isIso_of_isIso_hom_app _ fun n i j f ↦ ?_
  have h := spectralObjectMap_hom_app_hIso α f n
  rw [← Iso.eq_comp_inv] at h
  rw [h]
  infer_instance

section FiltrationMap

variable {K L N : CochainComplex C ℤ} {F : ℤ → Subobject K} {hF : Monotone F}
  {G : ℤ → Subobject L} {hG : Monotone G} {H : ℤ → Subobject N} {hH : Monotone H}

variable (hF hG) in
/-- **The morphism of filtration functors induced by a morphism of filtered complexes**: a
morphism `f : K ⟶ L` sending each piece `F n` into `G n` restricts to morphisms
`F n ⟶ G n`, natural in `n`. -/
noncomputable def filtrationFunctorMap (f : K ⟶ L) (hf : ∀ n, (G n).Factors ((F n).arrow ≫ f)) :
    filtrationFunctor F hF ⟶ filtrationFunctor G hG where
  app a := (filtrationFunctorObjIso F hF a).hom ≫
    (filtrationEInt G a).factorThru _ (factors_filtrationEInt f hf a) ≫
      (filtrationFunctorObjIso G hG a).inv
  naturality a b g := by
    rw [← cancel_mono (filtrationFunctorArrow G hG b),
      Category.assoc _ ((filtrationFunctor G hG).map g), filtrationFunctor_map_comp_arrow]
    simp only [filtrationFunctorArrow, Category.assoc, Iso.inv_hom_id_assoc,
      Subobject.factorThru_arrow]
    rw [← Category.assoc, filtrationFunctor_map_comp_objIso_hom, Category.assoc,
      ← Category.assoc _ _ f, Subobject.ofLE_arrow]

/-- The components of `filtrationFunctorMap f hf` are the restrictions of `f`. -/
@[reassoc (attr := simp)]
lemma filtrationFunctorMap_app_comp (f : K ⟶ L) (hf : ∀ n, (G n).Factors ((F n).arrow ≫ f))
    (a : EInt) :
    (filtrationFunctorMap hF hG f hf).app a ≫ (filtrationFunctorObjIso G hG a).hom ≫
        (filtrationEInt G a).arrow =
      (filtrationFunctorObjIso F hF a).hom ≫ (filtrationEInt F a).arrow ≫ f := by
  simp [filtrationFunctorMap]

/-- At a stage represented by monomorphisms, a commuting square computes the induced map
between the chosen representatives. -/
@[reassoc]
lemma filtrationFunctorMap_app_comp_objIsoOfEqMk_hom
    {f : K ⟶ L} {hf : ∀ n, (G n).Factors ((F n).arrow ≫ f)}
    {p : ℤ} {X Y : CochainComplex C ℤ} {i : X ⟶ K} {j : Y ⟶ L} [Mono i] [Mono j]
    {hi : F p = Subobject.mk i} {hj : G p = Subobject.mk j} {g : X ⟶ Y}
    (w : g ≫ j = i ≫ f) :
    (filtrationFunctorMap hF hG f hf).app p ≫ (filtrationFunctorObjIsoOfEqMk G hG j hj).hom =
      (filtrationFunctorObjIsoOfEqMk F hF i hi).hom ≫ g := by
  refine (cancel_mono j).1 ?_
  rw [Category.assoc, Category.assoc, filtrationFunctorObjIsoOfEqMk_hom_comp, w,
    filtrationFunctorObjIsoOfEqMk_hom_comp_assoc]
  exact filtrationFunctorMap_app_comp f hf p

/-- `filtrationFunctorMap` only depends on the morphism of complexes. -/
lemma filtrationFunctorMap_congr {f f' : K ⟶ L} (e : f = f')
    (hf : ∀ n, (G n).Factors ((F n).arrow ≫ f)) :
    filtrationFunctorMap hF hG f hf = filtrationFunctorMap hF hG f' (e ▸ hf) := by
  subst e
  rfl

/-- The identity of a filtered complex induces the identity of its filtration functor. -/
@[simp]
lemma filtrationFunctorMap_id (hf : ∀ n, (F n).Factors ((F n).arrow ≫ 𝟙 K)) :
    filtrationFunctorMap hF hF (𝟙 K) hf = 𝟙 _ := by
  ext a : 2
  rw [← cancel_mono (filtrationFunctorArrow F hF a), filtrationFunctorArrow,
    filtrationFunctorMap_app_comp,
    NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- A composite of morphisms of filtered complexes induces the composite of the morphisms of
filtration functors.  Not `@[simp]`: the intermediate filtration cannot be inferred from the
left-hand side. -/
lemma filtrationFunctorMap_comp (f : K ⟶ L) (g : L ⟶ N)
    (hf : ∀ n, (G n).Factors ((F n).arrow ≫ f)) (hg : ∀ n, (H n).Factors ((G n).arrow ≫ g))
    (hfg : ∀ n, (H n).Factors ((F n).arrow ≫ f ≫ g)) :
    filtrationFunctorMap hF hH (f ≫ g) hfg =
      filtrationFunctorMap hF hG f hf ≫ filtrationFunctorMap hG hH g hg := by
  ext a : 2
  rw [← cancel_mono (filtrationFunctorArrow H hH a), filtrationFunctorArrow,
    filtrationFunctorMap_app_comp,
    NatTrans.comp_app, Category.assoc, filtrationFunctorMap_app_comp,
    filtrationFunctorMap_app_comp_assoc]

/-- A commutative square of morphisms of filtered complexes induces a commutative square of
morphisms of spectral sequences. -/
@[reassoc]
lemma spectralSequenceMap_filtrationFunctorMap_comm {L' : CochainComplex C ℤ}
    {G' : ℤ → Subobject L'} {hG' : Monotone G'} {f : K ⟶ L} {g : L ⟶ N} {f' : K ⟶ L'}
    {g' : L' ⟶ N} (w : f ≫ g = f' ≫ g') (hf : ∀ n, (G n).Factors ((F n).arrow ≫ f))
    (hg : ∀ n, (H n).Factors ((G n).arrow ≫ g)) (hf' : ∀ n, (G' n).Factors ((F n).arrow ≫ f'))
    (hg' : ∀ n, (H n).Factors ((G' n).arrow ≫ g')) :
    spectralSequenceMap coreE₂Cohomological
          (spectralObjectMap (filtrationFunctorMap hF hG f hf)) ≫
        spectralSequenceMap coreE₂Cohomological
          (spectralObjectMap (filtrationFunctorMap hG hH g hg)) =
      spectralSequenceMap coreE₂Cohomological
          (spectralObjectMap (filtrationFunctorMap hF hG' f' hf')) ≫
        spectralSequenceMap coreE₂Cohomological
          (spectralObjectMap (filtrationFunctorMap hG' hH g' hg')) := by
  have hfg (n : ℤ) : (H n).Factors ((F n).arrow ≫ f ≫ g) := by
    rw [← Category.assoc, ← (G n).factorThru_arrow _ (hf n), Category.assoc]
    exact Subobject.factors_of_factors_right _ (hg n)
  simp only [← spectralSequenceMap_comp, ← spectralObjectMap_comp]
  rw [← filtrationFunctorMap_comp f g hf hg hfg, filtrationFunctorMap_congr w,
    filtrationFunctorMap_comp f' g' hf' hg']

variable (hF hG) in
/-- **An isomorphism of filtered complexes induces an isomorphism of spectral sequences.** If an
isomorphism `e : K ≅ L` sends each piece `F n` into `G n` and its inverse sends each piece `G n`
into `F n`, the morphisms of spectral sequences induced by `e.hom` and `e.inv` are inverse to each
other. -/
noncomputable def filtrationSpectralSequenceIso (e : K ≅ L)
    (he : ∀ n, (G n).Factors ((F n).arrow ≫ e.hom))
    (he' : ∀ n, (F n).Factors ((G n).arrow ≫ e.inv)) :
    spectralSequence (filtrationFunctor F hF) ≅ spectralSequence (filtrationFunctor G hG) where
  hom := spectralSequenceMap coreE₂Cohomological
    (spectralObjectMap (filtrationFunctorMap hF hG e.hom he))
  inv := spectralSequenceMap coreE₂Cohomological
    (spectralObjectMap (filtrationFunctorMap hG hF e.inv he'))
  hom_inv_id := by
    rw [← spectralSequenceMap_comp, ← spectralObjectMap_comp,
      ← filtrationFunctorMap_comp _ _ _ _ fun n ↦ by simp [Subobject.factors_self],
      filtrationFunctorMap_congr e.hom_inv_id, filtrationFunctorMap_id, spectralObjectMap_id,
      spectralSequenceMap_id]
  inv_hom_id := by
    rw [← spectralSequenceMap_comp, ← spectralObjectMap_comp,
      ← filtrationFunctorMap_comp _ _ _ _ fun n ↦ by simp [Subobject.factors_self],
      filtrationFunctorMap_congr e.inv_hom_id, filtrationFunctorMap_id, spectralObjectMap_id,
      spectralSequenceMap_id]

/-- The isomorphism `filtrationSpectralSequenceIso e he he'` is the morphism of spectral sequences
induced by `e.hom`. -/
lemma filtrationSpectralSequenceIso_hom (e : K ≅ L)
    (he : ∀ n, (G n).Factors ((F n).arrow ≫ e.hom))
    (he' : ∀ n, (F n).Factors ((G n).arrow ≫ e.inv)) :
    (filtrationSpectralSequenceIso hF hG e he he').hom =
      spectralSequenceMap coreE₂Cohomological
        (spectralObjectMap (filtrationFunctorMap hF hG e.hom he)) :=
  (rfl)

/-- The inverse of `filtrationSpectralSequenceIso e he he'` is the morphism of spectral sequences
induced by `e.inv`. -/
lemma filtrationSpectralSequenceIso_inv (e : K ≅ L)
    (he : ∀ n, (G n).Factors ((F n).arrow ≫ e.hom))
    (he' : ∀ n, (F n).Factors ((G n).arrow ≫ e.inv)) :
    (filtrationSpectralSequenceIso hF hG e he he').inv =
      spectralSequenceMap coreE₂Cohomological
        (spectralObjectMap (filtrationFunctorMap hG hF e.inv he')) :=
  (rfl)

/-- The stage at `⊤` of the morphism of filtration functors induced by `f : K ⟶ L` is a
quasi-isomorphism exactly when `f` is: the stages at `⊤` are `K` and `L`. -/
lemma quasiIso_filtrationFunctorMap_app_top_iff (f : K ⟶ L)
    (hf : ∀ n, (G n).Factors ((F n).arrow ≫ f)) :
    QuasiIso ((filtrationFunctorMap hF hG f hf).app ⊤) ↔ QuasiIso f := by
  have : IsIso (filtrationEInt F ⊤).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 (filtrationEInt_top _)
  have : IsIso (filtrationEInt G ⊤).arrow :=
    (Subobject.isIso_arrow_iff_eq_top _).2 (filtrationEInt_top _)
  rw [← quasiIso_iff_comp_right _
    ((filtrationFunctorObjIso G hG ⊤).hom ≫ (filtrationEInt G ⊤).arrow),
    filtrationFunctorMap_app_comp, ← Category.assoc, quasiIso_iff_comp_left]

/-- A quasi-isomorphism of filtered complexes `f : K ⟶ L` which restricts to quasi-isomorphisms
`F n ⟶ G n` on every stage restricts to quasi-isomorphisms on every stage indexed by `EInt`: the
stages at `⊥` are zero and those at `⊤` are `K` and `L`. -/
lemma quasiIso_filtrationFunctorMap_app (f : K ⟶ L) (hf : ∀ n, (G n).Factors ((F n).arrow ≫ f))
    [QuasiIso f] (h : ∀ n : ℤ, QuasiIso ((filtrationFunctorMap hF hG f hf).app n)) (a : EInt) :
    QuasiIso ((filtrationFunctorMap hF hG f hf).app a) := by
  induction a using WithBotTop.rec with
  | bot =>
    have : IsIso ((filtrationFunctorMap hF hG f hf).app ⊥) :=
      isIso_of_source_target_iso_zero _ (isZero_filtrationFunctor_obj_bot _ _).isoZero
        (isZero_filtrationFunctor_obj_bot _ _).isoZero
    infer_instance
  | coe n => exact h n
  | top => exact (quasiIso_filtrationFunctorMap_app_top_iff f hf).2 inferInstance

/-- **The induced morphism on the abutment.** Through `filtrationAbutmentIso`, which identifies
the abutment `H^n(⊥ ≤ ⊤)` with `H^n(K)`, the morphism of spectral objects induced by a morphism
`f : K ⟶ L` of filtered complexes is the map `H^n(f)`. -/
@[reassoc]
lemma spectralObjectMap_filtrationFunctorMap_hom_app_comp_filtrationAbutmentIso_hom (f : K ⟶ L)
    (hf : ∀ n, (G n).Factors ((F n).arrow ≫ f)) (n : ℤ) :
    ((spectralObjectMap (filtrationFunctorMap hF hG f hf)).hom n).app
        (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫ (filtrationAbutmentIso G hG n).hom =
      (filtrationAbutmentIso F hF n).hom ≫ HomologicalComplex.homologyMap f n := by
  rw [filtrationAbutmentIso_def, filtrationAbutmentIso_def, Iso.trans_hom, Iso.trans_hom,
    spectralObjectMap_hom_app_spectralObjectHBotIso_hom_assoc
      (isZero_filtrationFunctor_obj_bot F hF) (isZero_filtrationFunctor_obj_bot G hG)]
  simp only [HomologicalComplex.homologyMapIso_hom, asIso_hom,
    ← HomologicalComplex.homologyMap_comp, filtrationFunctorArrow, filtrationFunctorMap_app_comp,
    Category.assoc]

end FiltrationMap

section ExtendFiltrationMap

variable {ι' : Type*} {c : ComplexShape ι'} (e : c.Embedding (ComplexShape.up ℤ))
  {K L : HomologicalComplex C c} {F : ℤ → Subobject (K.extend e)} {hF : Monotone F}
  {G : ℤ → Subobject (L.extend e)} {hG : Monotone G}

/-- **The induced morphism on the abutment of an extended complex.** For filtered complexes
extended from complexes `K` and `L` along an embedding `e` of complex shapes, through
`filtrationAbutmentIso` followed by `HomologicalComplex.extendHomologyIso`, which identify the
abutment in degree `e.f j` with the homology of `K` in degree `j`, the morphism of spectral objects
induced by the extension of `φ : K ⟶ L` is the map induced by `φ` in homology. -/
@[reassoc]
lemma filtrationAbutmentIso_trans_extendHomologyIso_hom_naturality (φ : K ⟶ L)
    (hφ : ∀ n, (G n).Factors ((F n).arrow ≫ HomologicalComplex.extendMap φ e)) {j : ι'} {n : ℤ}
    (hj : e.f j = n) :
    ((spectralObjectMap (filtrationFunctorMap hF hG _ hφ)).hom n).app
        (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
        (filtrationAbutmentIso G hG n ≪≫ L.extendHomologyIso e hj).hom =
      (filtrationAbutmentIso F hF n ≪≫ K.extendHomologyIso e hj).hom ≫
        HomologicalComplex.homologyMap φ j := by
  rw [Iso.trans_hom, Iso.trans_hom,
    spectralObjectMap_filtrationFunctorMap_hom_app_comp_filtrationAbutmentIso_hom_assoc,
    Category.assoc, HomologicalComplex.extendHomologyIso_hom_naturality]

end ExtendFiltrationMap

section FirstPage

variable {F G : EInt ⥤ CochainComplex C ℤ}

/-- **The morphism of spectral sequences on the first page.** Let `α : F ⟶ G` be a morphism of
functors `EInt ⥤ CochainComplex C ℤ` whose transition maps `F_q ⟶ F_{q+1}` and `G_q ⟶ G_{q+1}`
are monomorphisms. On the first page, whose object at `(p, q)` is the cohomology
`H^{p+q}(F_{q+1}/F_q)` of a graded piece, the morphism of spectral sequences induced by `α` is the
map in cohomology of the induced morphism of graded pieces `F_{q+1}/F_q ⟶ G_{q+1}/G_q`. -/
@[reassoc]
lemma spectralSequenceFirstPageXIsoCokernel_hom_naturality
    (α : F ⟶ G) (pq : ℤ × ℤ) (i₁ i₂ : ℤ) (hi₁ : i₁ = pq.2) (hi₂ : i₂ = pq.2 + 1) (n : ℤ)
    (hn : n = pq.1 + pq.2) [Mono (F.map (homOfLE (coe_le_coe_of_eq_add_one hi₁ hi₂)))]
    [Mono (G.map (homOfLE (coe_le_coe_of_eq_add_one hi₁ hi₂)))] :
    ((spectralSequenceMap coreE₂Cohomological (spectralObjectMap α)).hom 2 le_rfl).f pq ≫
        (spectralSequenceFirstPageXIsoCokernel G pq i₁ i₂ hi₁ hi₂ n hn).hom =
      (spectralSequenceFirstPageXIsoCokernel F pq i₁ i₂ hi₁ hi₂ n hn).hom ≫
        HomologicalComplex.homologyMap
          (cokernel.map _ _ (α.app i₁) (α.app i₂) (α.naturality _).symm) n := by
  simp only [spectralSequenceMap_hom, spectralSequencePageMap_f,
    spectralSequenceFirstPageXIsoCokernel_eq, Iso.trans_hom]
  -- The degree of the recipe `coreE₂Cohomological` at `pq` is only definitionally
  -- `pq.1 + pq.2`, so the general first-page lemma is instantiated before rewriting with it.
  have h := spectralSequencePageXMap_comp_spectralSequenceFirstPageXIso_hom coreE₂Cohomological
    (spectralObjectMap α) pq (i₁ : EInt) (i₂ : EInt) (by simp [hi₁]) (by simp [hi₂]) n hn
  rw [reassoc_of% h, spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom]
  exact (Category.assoc _ _ _).symm

end FirstPage

section Page

open TauCeti (eIntHomOfLE)

variable {F G : EInt ⥤ CochainComplex C ℤ} [∀ {a b : EInt} (f : a ⟶ b), Mono (F.map f)]
  [∀ {a b : EInt} (f : a ⟶ b), Mono (G.map f)]

/-- **The morphism of spectral sequences on representatives.** Let `α : F ⟶ G` be a morphism of
functors `EInt ⥤ CochainComplex C ℤ` whose transition maps are monomorphisms. On page `r ≥ 2`, the
morphism of spectral sequences induced by `α` sends the element of the object at `(p, q)`
represented by `x ∈ H^n(F_{i₂}/F_{i₀})` to the element represented by the image of `x` in
`H^n(G_{i₂}/G_{i₀})`, where `i₀ = q - r + 2`, `i₂ = q + 1` and `n = p + q`. -/
@[reassoc]
lemma toSpectralSequencePageX_naturality (α : F ⟶ G) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (i₀ i₂ : ℤ) (h₀ : i₀ = pq.2 - r + 2) (h₂ : i₂ = pq.2 + 1) (n : ℤ) (hn : n = pq.1 + pq.2) :
    toSpectralSequencePageX F r hr pq i₀ i₂ h₀ h₂ n hn ≫
        ((spectralSequenceMap coreE₂Cohomological (spectralObjectMap α)).hom r hr).f pq =
      HomologicalComplex.homologyMap (cokernel.map (F.map (eIntHomOfLE (show i₀ ≤ i₂ by lia)))
          (G.map (eIntHomOfLE (show i₀ ≤ i₂ by lia))) (α.app i₀) (α.app i₂)
          (α.naturality _).symm) n ≫
        toSpectralSequencePageX G r hr pq i₀ i₂ h₀ h₂ n hn := by
  simp only [spectralSequenceMap_hom, spectralSequencePageMap_f]
  rw [toSpectralSequencePageX_eq F r hr pq i₀ i₂ h₀ h₂ n hn pq.2 (pq.2 + r - 1) rfl rfl (n - 1)
      (n + 1) rfl rfl,
    toSpectralSequencePageX_eq G r hr pq i₀ i₂ h₀ h₂ n hn pq.2 (pq.2 + r - 1) rfl rfl (n - 1)
      (n + 1) rfl rfl]
  simp only [Category.assoc]
  rw [← EMap_comp_spectralSequencePageXIso_inv coreE₂Cohomological (spectralObjectMap α) r hr pq
    i₀ pq.2 i₂ (pq.2 + r - 1 : ℤ) (by rw [h₀]; rfl) rfl (by rw [h₂]; rfl) rfl (n - 1) n (n + 1) hn,
    toE_EMap_assoc (n₀ := n - 1) (n₁ := n) (n₂ := n + 1) (hn₁ := by lia) (hn₂ := by lia)]
  have key := spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom α
    (eIntHomOfLE (show i₀ ≤ i₂ by lia)) n
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at key
  rw [reassoc_of% key]

/-- **The morphism of spectral sequences through the embeddings.** Let `α : F ⟶ G` be a morphism
of functors `EInt ⥤ CochainComplex C ℤ` whose transition maps are monomorphisms. On page `r ≥ 2`,
the morphism of spectral sequences induced by `α` at `(p, q)`, followed by the embedding of the
object into `H^n(G_{i₃}/G_{i₁})`, is the embedding into `H^n(F_{i₃}/F_{i₁})` followed by the map
in cohomology of the induced morphism of quotients, where `i₁ = q`, `i₃ = q + r - 1` and
`n = p + q`. -/
@[reassoc]
lemma fromSpectralSequencePageX_naturality (α : F ⟶ G) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (i₁ i₃ : ℤ) (h₁ : i₁ = pq.2) (h₃ : i₃ = pq.2 + r - 1) (n : ℤ) (hn : n = pq.1 + pq.2) :
    ((spectralSequenceMap coreE₂Cohomological (spectralObjectMap α)).hom r hr).f pq ≫
        fromSpectralSequencePageX G r hr pq i₁ i₃ h₁ h₃ n hn =
      fromSpectralSequencePageX F r hr pq i₁ i₃ h₁ h₃ n hn ≫
        HomologicalComplex.homologyMap (cokernel.map (F.map (eIntHomOfLE (show i₁ ≤ i₃ by lia)))
          (G.map (eIntHomOfLE (show i₁ ≤ i₃ by lia))) (α.app i₁) (α.app i₃)
          (α.naturality _).symm) n := by
  simp only [spectralSequenceMap_hom, spectralSequencePageMap_f]
  rw [fromSpectralSequencePageX_eq F r hr pq i₁ i₃ h₁ h₃ n hn (pq.2 - r + 2) (pq.2 + 1) rfl rfl
      (n - 1) (n + 1) rfl rfl,
    fromSpectralSequencePageX_eq G r hr pq i₁ i₃ h₁ h₃ n hn (pq.2 - r + 2) (pq.2 + 1) rfl rfl
      (n - 1) (n + 1) rfl rfl,
    ← spectralSequencePageXIso_hom_comp_EMap_assoc coreE₂Cohomological (spectralObjectMap α) r hr
      pq (pq.2 - r + 2 : ℤ) i₁ (pq.2 + 1 : ℤ) i₃ rfl (by rw [h₁]; rfl) rfl (by rw [h₃]; rfl)
      (n - 1) n (n + 1) hn,
    EMap_fromE_assoc (n₀ := n - 1) (n₁ := n) (n₂ := n + 1) (hn₁ := by lia) (hn₂ := by lia),
    spectralObjectMap_hom_app_spectralObjectHIsoCokernel_hom]
  simp only [Category.assoc]

end Page

section ConvergenceNaturality

variable {K L : CochainComplex C ℤ} {F : ℤ → Subobject K} {hF : Monotone F}
  {G : ℤ → Subobject L} {hG : Monotone G}

/-- **The filtration of the abutment is natural.** Let `f : K ⟶ L` send each piece `F_q` into
`G_q`. The epimorphisms `toFiltrationAbutmentFiltration` from `H^n(F_q)` and `H^n(G_q)` onto the
`q`th pieces of the filtrations of the abutments intertwine the map `H^n(F_q) ⟶ H^n(G_q)` induced
by the restriction of `f` with the map induced by `f` on these pieces. -/
@[reassoc]
lemma toFiltrationAbutmentFiltration_naturality (f : K ⟶ L)
    (hf : ∀ q, (G q).Factors ((F q).arrow ≫ f)) (q n : ℤ) :
    HomologicalComplex.homologyMap ((G q).factorThru _ (hf q)) n ≫
        toFiltrationAbutmentFiltration G hG q n =
      toFiltrationAbutmentFiltration F hF q n ≫
        opcyclesMapOfHom (spectralObjectMap (filtrationFunctorMap hF hG f hf))
          (homOfLE (bot_le : (⊥ : EInt) ≤ q)) (homOfLE (le_top : (q : EInt) ≤ ⊤)) n := by
  rw [← cancel_mono ((spectralObject (filtrationFunctor G hG)).abutmentFiltrationι q n ≫
    (filtrationAbutmentIso G hG n).hom)]
  simp only [Category.assoc, toFiltrationAbutmentFiltration_comp_filtrationAbutmentIso_hom,
    abutmentFiltrationι_naturality_assoc,
    spectralObjectMap_filtrationFunctorMap_hom_app_comp_filtrationAbutmentIso_hom,
    toFiltrationAbutmentFiltration_comp_filtrationAbutmentIso_hom_assoc,
    ← HomologicalComplex.homologyMap_comp, Subobject.factorThru_arrow]

/-- **Strong convergence for finite filtrations is natural.** Let `α` be a morphism between the
functors of increasing filtrations `F` of `K` and `G` of `L` with `F_a = G_a = ⊥` and
`F_b = G_b = ⊤`. Through `filtrationSpectralSequencePageXIsoGradedOfFinite`, the morphism of
spectral sequences induced by `α` is, on the object at `(p, q)` of every page `r ≥ 2` with
`q - r + 2 ≤ a` and `b ≤ q + r - 1`, the map induced by `α` on the graded pieces
`F_{q+1} H^{p+q} / F_q H^{p+q}` of the filtrations of the abutments. -/
@[reassoc]
lemma filtrationSpectralSequencePageXIsoGradedOfFinite_hom_naturality
    (α : filtrationFunctor F hF ⟶ filtrationFunctor G hG) {a b : ℤ} (hFa : F a = ⊥)
    (hGa : G a = ⊥) (hFb : F b = ⊤) (hGb : G b = ⊤) (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ)
    (hra : pq.2 - r + 2 ≤ a) (hrb : b ≤ pq.2 + r - 1) :
    ((spectralSequenceMap coreE₂Cohomological (spectralObjectMap α)).hom r hr).f pq ≫
        (filtrationSpectralSequencePageXIsoGradedOfFinite G hG hGa hGb r hr pq hra hrb).hom =
      (filtrationSpectralSequencePageXIsoGradedOfFinite F hF hFa hFb r hr pq hra hrb).hom ≫
        abutmentGradedMap (spectralObjectMap α) pq.2 (pq.1 + pq.2) := by
  simp only [filtrationSpectralSequencePageXIsoGradedOfFinite_hom,
    filtrationSpectralSequencePageXIsoEInftyOfFinite_hom, spectralSequenceMap_hom,
    spectralSequencePageMap_f]
  rw [Category.assoc, spectralSequencePageXToEInfty_comp_EInftyIsoCokernel_hom_naturality]

end ConvergenceNaturality

end CochainComplex
