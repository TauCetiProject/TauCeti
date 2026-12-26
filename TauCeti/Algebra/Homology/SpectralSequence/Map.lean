/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.SpectralSequence.Tower
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-!
# The image of a spectral sequence under an exact functor

An exact functor `F : C ⥤ D` between abelian categories commutes with homology. It therefore sends a
spectral sequence in `C` to a spectral sequence in `D`, by applying `F` to every page. Examples are
restriction of scalars and flat base change for modules.

## Main definitions

* `CategoryTheory.Functor.mapSpectralSequence`: the functor `SpectralSequence C c r₀ ⥤
  SpectralSequence D c r₀` induced by `F`.

## Main results

* `CategoryTheory.SpectralSequence.DegeneratesAt.map`: the image of a spectral sequence that
  degenerates at page `r` degenerates at page `r`.
* `CategoryTheory.SpectralSequence.degeneratesAt_map_iff`: the converse holds if `F` is faithful.
-/

public section

noncomputable section

open CategoryTheory Limits

variable {C D κ : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {c : ℤ → ComplexShape κ} {r₀ : ℤ}

namespace CategoryTheory

variable (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

variable (c r₀) in
/-- The functor on spectral sequences given by applying an exact functor `F` to every page. -/
-- Exposed, as `mapHomologicalComplex` is, so that the pages of the image are its values by
-- definition.
@[expose]
def Functor.mapSpectralSequence : SpectralSequence C c r₀ ⥤ SpectralSequence D c r₀ where
  obj E :=
    { page r hr := (F.mapHomologicalComplex (c r)).obj (E.page r hr)
      iso r r' pq hrr' hr :=
        (F.mapHomologicalComplexCompHomologyFunctorIso (c r) pq).app (E.page r hr) ≪≫
          F.mapIso (E.iso r r' pq hrr' hr) }
  map {E E'} f :=
    { hom r hr := (F.mapHomologicalComplex (c r)).map (f.hom r hr)
      comm r r' pq hrr' hr := by
        have h := (F.mapHomologicalComplexCompHomologyFunctorIso (c r) pq).hom.naturality_assoc
          (f.hom r hr) (F.map (E'.iso r r' pq hrr' hr).hom)
        refine h.trans ?_
        rw [Functor.comp_map, HomologicalComplex.homologyFunctor_map, ← F.map_comp,
          f.comm r r' pq hrr' hr, F.map_comp, Iso.trans_hom, Category.assoc]
        -- the short complex of the mapped page is the image of that of the page only by unfolding
        rfl }
  map_id E := SpectralSequence.hom_ext fun r hr ↦
    (F.mapHomologicalComplex (c r)).map_id (E.page r hr)
  map_comp f g := SpectralSequence.hom_ext fun r hr ↦
    (F.mapHomologicalComplex (c r)).map_comp (f.hom r hr) (g.hom r hr)

/-- The pages of the image of `E` under `F` are the images of the pages of `E`. -/
@[simp]
theorem Functor.mapSpectralSequence_obj_page (E : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r) :
    ((F.mapSpectralSequence c r₀).obj E).page r hr =
      (F.mapHomologicalComplex (c r)).obj (E.page r hr) :=
  rfl

/-- The homology of a page of the image of `E` is identified with the next page by the
corresponding isomorphism for `E` and the compatibility of `F` with homology. -/
@[simp]
theorem Functor.mapSpectralSequence_obj_iso (E : SpectralSequence C c r₀) (r r' : ℤ) (pq : κ)
    (hrr' : r + 1 = r') (hr : r₀ ≤ r) :
    ((F.mapSpectralSequence c r₀).obj E).iso r r' pq hrr' hr =
      (F.mapHomologicalComplexCompHomologyFunctorIso (c r) pq).app (E.page r hr) ≪≫
        F.mapIso (E.iso r r' pq hrr' hr) :=
  rfl

/-- On pages, the image of a morphism `f` is the image of the maps of pages given by `f`. -/
@[simp]
theorem Functor.mapSpectralSequence_map_hom {E E' : SpectralSequence C c r₀} (f : E ⟶ E') (r : ℤ)
    (hr : r₀ ≤ r) :
    ((F.mapSpectralSequence c r₀).map f).hom r hr =
      (F.mapHomologicalComplex (c r)).map (f.hom r hr) :=
  rfl

namespace SpectralSequence

/-- The differentials of the image of `E` under `F` are the images of the differentials of `E`. -/
theorem mapSpectralSequence_obj_page_d (E : SpectralSequence C c r₀) (r : ℤ) (hr : r₀ ≤ r)
    (i j : κ) :
    (((F.mapSpectralSequence c r₀).obj E).page r hr).d i j = F.map ((E.page r hr).d i j) :=
  F.mapHomologicalComplex_obj_d _ _ _ _

variable {E : SpectralSequence C c r₀}

/-- The image under an exact functor of a spectral sequence that degenerates at page `r`
degenerates at page `r`. -/
theorem DegeneratesAt.map {r : ℤ} (hr : r₀ ≤ r) (h : E.DegeneratesAt r hr) :
    ((F.mapSpectralSequence c r₀).obj E).DegeneratesAt r hr :=
  (degeneratesAt_iff _ r hr).mpr fun s hs i j ↦
    (mapSpectralSequence_obj_page_d F E s (hr.trans hs) i j).trans <|
      (congrArg F.map ((E.degeneratesAt_iff r hr).mp h s hs i j)).trans (F.map_zero _ _)

/-- For a faithful exact functor `F`, a spectral sequence degenerates at page `r` if and only if its
image under `F` does. -/
theorem degeneratesAt_map_iff [F.Faithful] {r : ℤ} (hr : r₀ ≤ r) :
    ((F.mapSpectralSequence c r₀).obj E).DegeneratesAt r hr ↔ E.DegeneratesAt r hr :=
  ⟨fun h ↦ (E.degeneratesAt_iff r hr).mpr fun s hs i j ↦
    F.map_injective <| (mapSpectralSequence_obj_page_d F E s (hr.trans hs) i j).symm.trans <|
      ((degeneratesAt_iff _ r hr).mp h s hs i j).trans (F.map_zero _ _).symm, .map F hr⟩

end SpectralSequence

end CategoryTheory
