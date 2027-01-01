/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Projection
import TauCeti.AlgebraicGeometry.GroupScheme.Unramified

/-!
# Étale finite flat commutative group schemes

Étaleness of a finite locally free commutative group scheme is preserved by base change
(`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.etale_structureMap_baseChange`), and every
homomorphism from a connected finite locally free commutative group scheme to an étale one is
trivial (`TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.hom_eq_zero_of_etale`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {S T : Scheme.{u}} {H Q : FiniteFlatCommGroupScheme S}

/-- The base change of an étale finite flat group scheme is étale. -/
instance etale_structureMap_baseChange (G : FiniteFlatCommGroupScheme S) (f : T ⟶ S)
    [Etale G.structureMap] :
    Etale (G.baseChange f).structureMap :=
  MorphismProperty.of_isPullback (P := @Etale) (G.isPullback_baseChangeπ f) inferInstance

/-- A homomorphism from a connected finite flat group scheme to an étale one is trivial. -/
theorem hom_eq_zero_of_etale [PreconnectedSpace H.carrier] [Etale Q.structureMap] (f : H ⟶ Q) :
    f.hom = 0 :=
  -- `H.carrier` and `Q.structureMap` are the underlying scheme of `H.toOver` and the structure
  -- morphism of `Q.toOver` by definition.
  have : PreconnectedSpace H.toOver.left := ‹PreconnectedSpace H.carrier›
  have : Etale Q.toOver.hom := ‹Etale Q.structureMap›
  have : IsFinite Q.toOver.hom := inferInstanceAs (IsFinite Q.structureMap)
  CategoryTheory.Grp.eq_zero_of_preconnectedSpace_of_formallyUnramified f.hom

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme
