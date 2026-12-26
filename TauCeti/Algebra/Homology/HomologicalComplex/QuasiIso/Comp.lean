/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Quasi-isomorphisms between isomorphisms

A quasi-isomorphism `U : K' ⟶ F.obj L` of homological complexes, preceded by the inverse of an
isomorphism `e : K' ≅ K` and followed by the image under a functor `F` of the composite of an
isomorphism `f` and of `g.hom` for an isomorphism `g`, is again a quasi-isomorphism. The facts that
`U` is a quasi-isomorphism and `f` an isomorphism are explicit arguments, so the lemma applies when
the objects between the factors agree only up to unfolding definitions, where instance search would
not find them.

## Main results

* `HomologicalComplex.quasiIso_inv_comp_comp_map_comp`: the composite
  `e.inv ≫ U ≫ F.map (f ≫ g.hom)` is a quasi-isomorphism.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} {C : Type*} [Category* C] [HasZeroMorphisms C]
  {D : Type*} [Category* D]

/-- **A quasi-isomorphism between isomorphisms is a quasi-isomorphism**: for isomorphisms `e`, `f`
and `g`, a quasi-isomorphism `U` and a functor `F`, the composite `e.inv ≫ U ≫ F.map (f ≫ g.hom)`
is a quasi-isomorphism. -/
theorem quasiIso_inv_comp_comp_map_comp (F : D ⥤ HomologicalComplex C c)
    {K K' : HomologicalComplex C c} {L M B : D} [∀ i, K.HasHomology i] [∀ i, K'.HasHomology i]
    [∀ i, (F.obj L).HasHomology i] [∀ i, (F.obj B).HasHomology i] (e : K' ≅ K)
    (U : K' ⟶ F.obj L) (hU : QuasiIso U) (f : L ⟶ M) (hf : IsIso f) (g : M ≅ B) :
    QuasiIso (e.inv ≫ U ≫ F.map (f ≫ g.hom)) :=
  have : IsIso (f ≫ g.hom) := IsIso.comp_isIso' hf inferInstance
  quasiIso_comp _ _ (hφ' := quasiIso_comp _ _ (hφ := hU))

end HomologicalComplex
