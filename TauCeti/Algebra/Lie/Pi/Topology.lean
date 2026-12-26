/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Pi.Basic
public import Mathlib.Topology.Constructions

/-!
# Continuous coordinate maps for products of Lie algebras

The product topology makes the coordinate projections and inclusions continuous, so they
can be used to pull back continuous cochains without any hypotheses on the brackets.
-/

public section

namespace LieHom

variable {ι R : Type*} {L : ι → Type*} [CommRing R] [∀ i, LieRing (L i)]
  [∀ i, LieAlgebra R (L i)] [∀ i, TopologicalSpace (L i)]

/-- Projection to one factor is continuous for the product topology. -/
@[fun_prop]
theorem continuous_proj (i : ι) : Continuous (proj (R := R) (L := L) i) :=
  (continuous_apply i).congr fun x ↦ (proj_apply i x).symm

/-- Inclusion as a single coordinate is continuous for the product topology. -/
@[fun_prop]
theorem continuous_single [DecidableEq ι] (i : ι) : Continuous (single R L i) :=
  (_root_.continuous_single i).congr fun x ↦ (single_apply i x).symm

end LieHom
