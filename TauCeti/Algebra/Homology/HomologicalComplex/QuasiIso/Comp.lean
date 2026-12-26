/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Quasi-isomorphisms between isomorphisms

A quasi-isomorphism `U : K' ⟶ L` of homological complexes, preceded by an isomorphism `a : K ⟶ K'`
and followed by an isomorphism `b : L ⟶ L'`, is again a quasi-isomorphism. The facts that `a` and
`b` are isomorphisms and that `U` is a quasi-isomorphism are explicit arguments, so the lemma
applies when the objects between the factors agree only up to unfolding definitions, where instance
search would not find them.

## Main results

* `HomologicalComplex.quasiIso_comp_comp_of_isIso`: the composite `a ≫ U ≫ b` is a
  quasi-isomorphism.
-/

public section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} {C : Type*} [Category* C] [HasZeroMorphisms C]

/-- **A quasi-isomorphism between isomorphisms is a quasi-isomorphism**: for isomorphisms `a` and
`b` and a quasi-isomorphism `U`, the composite `a ≫ U ≫ b` is a quasi-isomorphism. -/
theorem quasiIso_comp_comp_of_isIso {K K' L L' : HomologicalComplex C c}
    [∀ i, K.HasHomology i] [∀ i, K'.HasHomology i] [∀ i, L.HasHomology i]
    [∀ i, L'.HasHomology i] (a : K ⟶ K') (ha : IsIso a) (U : K' ⟶ L) (hU : QuasiIso U)
    (b : L ⟶ L') (hb : IsIso b) :
    QuasiIso (a ≫ U ≫ b) :=
  have := ha
  have := hb
  quasiIso_comp _ _ (hφ' := quasiIso_comp _ _ (hφ := hU))

end HomologicalComplex
