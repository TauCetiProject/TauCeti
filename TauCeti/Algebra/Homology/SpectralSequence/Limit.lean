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
of shape `J`.

This is how a cohomological spectral sequence of a space is split as a product, for instance the
cohomological Serre spectral sequence over a base with several path components as the product of
the spectral sequences over the components: a product decomposition of the first page splits all
the pages. It is the exact-limit dual of `TauCeti.Algebra.Homology.SpectralSequence.Colimit`.

## Main results

* `CategoryTheory.SpectralSequence.isLimitOfPage`: a cone of spectral sequences whose cones of
  pages are limits is a limit.
* `CategoryTheory.SpectralSequence.isLimitPageOfLE`: if the cone of `r`th pages of a cone of
  spectral sequences is a limit, so is its cone of `r'`th pages for every `r ≤ r'`.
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

section Exact

variable [HasLimitsOfShape J C] [HasExactLimitsOfShape J C]

/-- The cone of `r'`th pages of a cone `s` of spectral sequences is a limit if its cone of `r`th
pages is, for `r + 1 = r'`: in each position, the homology of the limit page is the limit of the
homologies, since homology commutes with exact limits, and it is identified with the next page,
compatibly with the legs. -/
private noncomputable def isLimitPageOfSucc (s : Cone F) (r r' : ℤ) (hrr' : r + 1 = r')
    (hr : r₀ ≤ r) (hs : IsLimit ((pageFunctor C c r₀ r hr).mapCone s)) :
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

/-- **Later pages of a limit.** When limits of shape `J` are exact, if the cone of `r`th pages of a
cone of spectral sequences is a limit, then so is its cone of `r'`th pages for every `r' ≥ r`. -/
noncomputable def isLimitPageOfLE (s : Cone F) (r : ℤ) (hr : r₀ ≤ r)
    (hs : IsLimit ((pageFunctor C c r₀ r hr).mapCone s)) (r' : ℤ) (hrr' : r ≤ r') :
    IsLimit ((pageFunctor C c r₀ r' (hr.trans hrr')).mapCone s) := by
  induction r', hrr' using Int.leInduction with
  | base => exact hs
  | succ r' hrr' ih => exact isLimitPageOfSucc s r' (r' + 1) rfl (hr.trans hrr') ih

/-- When limits of shape `J` are exact, the functor sending a spectral sequence to its initial page
reflects limits of shape `J`: a cone of spectral sequences whose cone of initial pages is a limit
is a limit. -/
instance reflectsLimitsOfShape_pageFunctor :
    ReflectsLimitsOfShape J (pageFunctor C c r₀ r₀) where
  reflectsLimit {_} := ⟨fun {s} hs ↦ ⟨isLimitOfPage s fun r hr ↦
    isLimitPageOfLE s r₀ le_rfl hs r hr⟩⟩

end Exact

end CategoryTheory.SpectralSequence
