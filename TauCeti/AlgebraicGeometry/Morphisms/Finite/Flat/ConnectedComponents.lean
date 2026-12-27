/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Topology.Connected.CardComponents

/-!
# Connected components of finite locally free schemes

A finite flat morphism locally of finite presentation is open and closed with finite fibres. Hence
its source has finitely many connected components as soon as its target does, and these components
are open (`AlgebraicGeometry.Scheme.Hom.isOpen_connectedComponent_of_flat`). No noetherian or local
connectedness hypothesis is needed.
-/

public section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
  [Finite (ConnectedComponents Y)]

include f

/-- A scheme finite locally free over a scheme with finitely many connected components has finitely
many connected components. -/
theorem finite_connectedComponents_of_flat : Finite (ConnectedComponents X) :=
  f.isOpenMap.finite_connectedComponents_of_finite_preimage_singleton f.isClosedMap f.continuous
    fun y ↦ f.finite_preimage_singleton y

/-- The connected components of a scheme finite locally free over a scheme with finitely many
connected components are open. -/
theorem isOpen_connectedComponent_of_flat (x : X) : IsOpen (connectedComponent x) :=
  have := f.finite_connectedComponents_of_flat
  ConnectedComponents.discreteTopology_iff.mp inferInstance x

end AlgebraicGeometry.Scheme.Hom
