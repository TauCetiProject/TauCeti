/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.ModelWithCorners.Perfect

/-!
# Finite-dimensional models of charted spaces

* `Continuous.finiteDimensional_source_of_finrank_eq` recovers finite-dimensionality of the
  source model of a continuous injection when the source is nonempty, the target model is
  finite-dimensional and the model finranks agree.
-/

public section

open Module

/-- A continuous injection between charted spaces modelled with corners has a finite-dimensional
source model if the source is nonempty, the target model is finite-dimensional and the model
finranks agree. -/
theorem Continuous.finiteDimensional_source_of_finrank_eq {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E'] [TopologicalSpace H']
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
    [TopologicalSpace N] [ChartedSpace H' N] {f : M → N} (hf : Continuous f)
    (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H')
    (hEE' : finrank 𝕜 E = finrank 𝕜 E') (hinj : Function.Injective f) :
    FiniteDimensional 𝕜 E := by
  by_contra hE
  -- An infinite-dimensional source model has finrank zero, so the target is discrete.
  have : Subsingleton E' := Module.finrank_zero_iff.1
    (hEE' ▸ Module.finrank_of_not_finite hE)
  have : Subsingleton H' := I'.injective.subsingleton
  have : DiscreteTopology N := ChartedSpace.discreteTopology H' N
  have : DiscreteTopology M := .of_continuous_injective hf hinj
  have : Nontrivial E := by
    by_contra h
    have : Subsingleton E := not_nontrivial_iff_subsingleton.1 h
    exact hE Module.Finite.of_finite
  have : PerfectSpace H := I.perfectSpace H
  exact (ChartedSpace.isEmpty_of_discreteTopology H M).false ‹ChartedSpace H M›
