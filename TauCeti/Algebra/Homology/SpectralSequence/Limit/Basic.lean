/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import TauCeti.Algebra.Homology.ShortComplex.Limit

/-!
# Limits of spectral sequences

Let `C` be an abelian category in which limits of shape `J` exist and are exact, such as products
in a category of modules. A cone of spectral sequences in `C` is a limit as soon as its cones of
pages are (`CategoryTheory.SpectralSequence.isLimitOfPage`), and as soon as its cone of initial
pages is: the homology of a limit page is then the limit of the homologies of the pages, which is
the limit of the next pages, so every later cone of pages is a limit as well
(`CategoryTheory.SpectralSequence.isLimitPageOfLE`). So the initial page functor reflects limits
of shape `J`, and diagrams of shape `J` have limits computed page by page.

Reflecting limits is how a cohomological spectral sequence of a space is split as a product, for
instance the cohomological Serre spectral sequence over a base with several path components as the
product of the spectral sequences over the components: a product decomposition of the first page
splits all the pages. It is the exact-limit dual of
`TauCeti.Algebra.Homology.SpectralSequence.Colimit`.

For a single diagram `F` whose shape need not have exact limits, it is enough that homology
preserves the limits of the pages of `F`. This applies to towers of spectral sequences with Artinian
entries.

## Main results

* `CategoryTheory.SpectralSequence.isLimitOfPage`: a cone of spectral sequences whose cones of
  pages are limits is a limit.
* `CategoryTheory.SpectralSequence.isLimitPageOfLE`: if the cone of `r`th pages of a cone of
  spectral sequences is a limit, so is its cone of `r'`th pages for every `r ≤ r'`.
* `CategoryTheory.SpectralSequence.hasLimit_of_preservesLimit_homologyFunctor` and
  `CategoryTheory.SpectralSequence.preservesLimit_pageFunctor`: if homology preserves the limits of
  the pages of `F`, then `F` has a limit, whose pages are the limits of the pages.
* `CategoryTheory.SpectralSequence.reflectsLimitsOfShape_pageFunctor`: the functor of the initial
  page reflects limits of shape `J`.
-/

public section

namespace CategoryTheory.SpectralSequence

open Limits

variable {C : Type*} [Category* C] [Abelian C] {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {J : Type*} [Category* J] {F : J ⥤ SpectralSequence C c r₀}

section IsLimit

variable [HasLimitsOfShape J C]

/-- Morphisms of pages from the cone point of `t` to that of `s`, compatible with the legs,
commute with the identifications of the homology of a page with the next page, provided the cone
of `r'`th pages of `s` is a limit: followed by each leg of `s`, both sides become the
identification for `t.pt` followed by the leg of `t`. -/
private lemma comm_of_isLimit {s t : Cone F}
    (D : ∀ (r : ℤ) (hr : r₀ ≤ r), t.pt.page r hr ⟶ s.pt.page r hr)
    (hD : ∀ j (r : ℤ) (hr : r₀ ≤ r), D r hr ≫ (s.π.app j).hom r hr = (t.π.app j).hom r hr)
    (r r' : ℤ) (pq : κ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (hs : IsLimit ((pageFunctor C c r₀ r' (by lia)).mapCone s)) :
    HomologicalComplex.homologyMap (D r hr) pq ≫ (s.pt.iso r r' pq).hom =
      (t.pt.iso r r' pq).hom ≫ (D r' (by lia)).f pq := by
  -- The legs of the evaluated cone are the components of the legs of `s` up to unfolding
  -- `Functor.mapCone`; the ascription states the goal with them so that `hD` applies.
  refine (isLimitOfPreserves (HomologicalComplex.eval C (c r') pq) hs).hom_ext
    (fun j ↦ (?_ : _ ≫ ((s.π.app j).hom r' (by lia)).f pq = _ ≫ ((s.π.app j).hom r' (by lia)).f pq))
  -- `Hom.comm` for the legs of `s` and of `t` reduces both sides to the leg of `t`.
  rw [Category.assoc, ← Hom.comm (E := s.pt) (s.π.app j) r r' pq hrr' hr,
    ← HomologicalComplex.homologyMap_comp_assoc, hD, Category.assoc,
    ← HomologicalComplex.comp_f, hD]
  exact Hom.comm (E := t.pt) (t.π.app j) r r' pq hrr' hr

/-- **A cone of spectral sequences is a limit if its cones of pages are.** The lifted morphism is
the lifted morphism of pages on every page. -/
noncomputable def isLimitOfPage (s : Cone F)
    (hs : ∀ (r : ℤ) (hr : r₀ ≤ r), IsLimit ((pageFunctor C c r₀ r hr).mapCone s)) :
    IsLimit s where
  lift t :=
    { hom r hr := (hs r hr).lift ((pageFunctor C c r₀ r hr).mapCone t)
      comm r r' pq hrr' hr :=
        comm_of_isLimit (fun r hr ↦ (hs r hr).lift ((pageFunctor C c r₀ r hr).mapCone t))
          (fun j r hr ↦ (hs r hr).fac ((pageFunctor C c r₀ r hr).mapCone t) j) r r' pq hrr' hr
          (hs r' (by lia)) }
  fac t j := by
    ext r hr : 1
    exact (hs r hr).fac ((pageFunctor C c r₀ r hr).mapCone t) j
  uniq t m hm := by
    ext r hr : 1
    exact (hs r hr).uniq ((pageFunctor C c r₀ r hr).mapCone t) (m.hom r) fun j ↦
      (comp_hom m (s.π.app j) r hr).symm.trans (congrArg (fun f ↦ f.hom r hr) (hm j))

end IsLimit

section PreservesHomology

variable [HasLimitsOfShape J C]

/-- The cone of `r'`th pages of a cone `s` of spectral sequences is a limit if its cone of `r`th
pages is, for `r + 1 = r'`, and homology preserves the limit of the `r`th pages: in each position,
the homology of the limit page is the limit of the homologies, and it is identified with the next
page, compatibly with the legs. -/
private noncomputable def isLimitPageOfSucc (s : Cone F) (r r' : ℤ) (hrr' : r + 1 = r')
    (hr : r₀ ≤ r) (hs : IsLimit ((pageFunctor C c r₀ r hr).mapCone s))
    [∀ pq, PreservesLimit (F ⋙ pageFunctor C c r₀ r hr)
      (HomologicalComplex.homologyFunctor C (c r) pq)] :
    IsLimit ((pageFunctor C c r₀ r' (by lia)).mapCone s) :=
  HomologicalComplex.isLimitOfEval _ _ fun pq ↦
    (IsLimit.equivOfNatIsoOfIso
        (Functor.isoWhiskerLeft F (pageHomologyNatIso C c r₀ r r' pq hrr' hr))
        ((HomologicalComplex.homologyFunctor C (c r) pq).mapCone
          ((pageFunctor C c r₀ r hr).mapCone s))
        ((HomologicalComplex.eval C (c r') pq).mapCone
          ((pageFunctor C c r₀ r' (by lia)).mapCone s))
        -- The components of `pageHomologyNatIso` are the isomorphisms `(F.obj j).iso`, by
        -- `NatIso.ofComponents`, and the legs are those of `s` evaluated at `pq`, so the
        -- compatibility is `Hom.comm` for the leg at `j`.
        (Cone.ext (s.pt.iso r r' pq hrr' hr) fun j ↦ (s.π.app j).comm r r' pq hrr' hr))
      (isLimitOfPreserves (HomologicalComplex.homologyFunctor C (c r) pq) hs)

variable [∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), PreservesLimit (F ⋙ pageFunctor C c r₀ r hr)
  (HomologicalComplex.homologyFunctor C (c r) pq)]

/-- **Later pages of a limit.** When homology preserves the limits of the pages of `F`, for instance
because limits of shape `J` are exact, if the cone of `r`th pages of a cone over `F` is a limit,
then so is its cone of `r'`th pages for every `r' ≥ r`. -/
noncomputable def isLimitPageOfLE (s : Cone F) (r : ℤ) (hr : r₀ ≤ r)
    (hs : IsLimit ((pageFunctor C c r₀ r hr).mapCone s)) (r' : ℤ) (hrr' : r ≤ r') :
    IsLimit ((pageFunctor C c r₀ r' (hr.trans hrr')).mapCone s) := by
  induction r', hrr' using Int.leInduction with
  | base => exact hs
  | succ r' hrr' ih => exact isLimitPageOfSucc s r' (r' + 1) rfl (hr.trans hrr') ih

variable (F) in
/-- The identification of the homology of the limit of the `r`th pages of a diagram of spectral
sequences with the limit of the `r'`th pages, for `r + 1 = r'`: both are limits of the pointwise
homology of the `r`th pages. -/
private noncomputable def limitPageHomologyIso (r r' : ℤ) (pq : κ) (hrr' : r + 1 = r')
    (hr : r₀ ≤ r) :
    (limit (F ⋙ pageFunctor C c r₀ r)).homology pq ≅
      (limit (F ⋙ pageFunctor C c r₀ r' (by lia))).X pq :=
  IsLimit.conePointsIsoOfNatIso
    (isLimitOfPreserves (HomologicalComplex.homologyFunctor C (c r) pq)
      (limit.isLimit (F ⋙ pageFunctor C c r₀ r hr)))
    (isLimitOfPreserves (HomologicalComplex.eval C (c r') pq)
      (limit.isLimit (F ⋙ pageFunctor C c r₀ r' (by lia))))
    (Functor.isoWhiskerLeft F (pageHomologyNatIso C c r₀ r r' pq hrr' hr))

variable (F) in
/-- The projections from the limit of the `r`th pages and of the `r'`th pages are compatible with
`limitPageHomologyIso` and the identifications for the `F.obj j`. The statement is that of
`IsLimit.conePointsIsoOfNatIso_hom_comp` with the components of `pageHomologyNatIso` and the legs
of the evaluated limit cones unfolded. -/
private lemma homologyMap_π_limitPageHomologyIso_hom (r r' : ℤ) (pq : κ) (hrr' : r + 1 = r')
    (hr : r₀ ≤ r) (j : J) :
    HomologicalComplex.homologyMap (limit.π (F ⋙ pageFunctor C c r₀ r) j) pq ≫
        ((F.obj j).iso r r' pq).hom =
      (limitPageHomologyIso F r r' pq hrr' hr).hom ≫
        (limit.π (F ⋙ pageFunctor C c r₀ r' (by lia)) j).f pq :=
  (IsLimit.conePointsIsoOfNatIso_hom_comp
    (isLimitOfPreserves (HomologicalComplex.homologyFunctor C (c r) pq)
      (limit.isLimit (F ⋙ pageFunctor C c r₀ r hr)))
    (isLimitOfPreserves (HomologicalComplex.eval C (c r') pq)
      (limit.isLimit (F ⋙ pageFunctor C c r₀ r' (by lia))))
    (Functor.isoWhiskerLeft F (pageHomologyNatIso C c r₀ r r' pq hrr' hr)) j).symm

variable (F) in
/-- The pagewise limit of a diagram `F` of spectral sequences, when homology preserves the limits
of its pages: its `r`th page is the limit of the `r`th pages of the spectral sequences `F.obj j`,
and its legs are the projections of pages. -/
private noncomputable def limitCone : Cone F where
  pt :=
    { page r hr := limit (F ⋙ pageFunctor C c r₀ r hr)
      iso r r' pq hrr' hr := limitPageHomologyIso F r r' pq hrr' hr }
  π :=
    { app j :=
        { hom r hr := limit.π (F ⋙ pageFunctor C c r₀ r hr) j
          comm r r' pq hrr' hr := homologyMap_π_limitPageHomologyIso_hom F r r' pq hrr' hr j }
      naturality j j' f := by
        ext r hr : 1
        simp only [Functor.const_obj_obj, Functor.const_obj_map, comp_hom,
          Category.id_comp]
        exact (limit.w (F ⋙ pageFunctor C c r₀ r hr) f).symm }

variable (F) in
/-- The pagewise limit cone of a diagram of spectral sequences is a limit cone. -/
private noncomputable def isLimitLimitCone : IsLimit (limitCone F) :=
  isLimitOfPage _ fun r hr ↦ limit.isLimit (F ⋙ pageFunctor C c r₀ r hr)

variable (F) in
/-- **Limits of spectral sequences.** A diagram of spectral sequences has a limit, computed page by
page, when homology preserves the limits of its pages. -/
theorem hasLimit_of_preservesLimit_homologyFunctor : HasLimit F :=
  ⟨⟨⟨limitCone F, isLimitLimitCone F⟩⟩⟩

variable (F) in
/-- Every page of a limit of spectral sequences is the limit of the pages, when homology preserves
the limits of the pages. -/
theorem preservesLimit_pageFunctor (r : ℤ) (hr : r₀ ≤ r) :
    PreservesLimit F (pageFunctor C c r₀ r hr) :=
  preservesLimit_of_preserves_limit_cone (isLimitLimitCone F)
    (limit.isLimit (F ⋙ pageFunctor C c r₀ r hr))

end PreservesHomology

section Exact

variable [HasLimitsOfShape J C] [HasExactLimitsOfShape J C]

/-- When limits of shape `J` in `C` exist and are exact, so do limits of shape `J` of spectral
sequences in `C`. -/
instance hasLimitsOfShape : HasLimitsOfShape J (SpectralSequence C c r₀) where
  has_limit F := hasLimit_of_preservesLimit_homologyFunctor F

/-- When limits of shape `J` are exact, every page of a limit of spectral sequences is the limit of
the pages. -/
instance preservesLimitsOfShape_pageFunctor (r : ℤ) (hr : r₀ ≤ r) :
    PreservesLimitsOfShape J (pageFunctor C c r₀ r hr) where
  preservesLimit {F} := preservesLimit_pageFunctor F r hr

/-- When limits of shape `J` are exact, the functor sending a spectral sequence to its initial page
reflects limits of shape `J`: a cone of spectral sequences whose cone of initial pages is a limit
is a limit. -/
instance reflectsLimitsOfShape_pageFunctor :
    ReflectsLimitsOfShape J (pageFunctor C c r₀ r₀) where
  reflectsLimit {_} := ⟨fun {s} hs ↦ ⟨isLimitOfPage s fun r hr ↦
    isLimitPageOfLE s r₀ le_rfl hs r hr⟩⟩

end Exact

end CategoryTheory.SpectralSequence
