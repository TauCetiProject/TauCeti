/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Paulo Duarte
-/
module

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Connected.Unicoherent.Examples
import TauCeti.Topology.Connected.Unicoherent.Logarithm

/-!
# Examples: continuous logarithms on the plane and on the circle

Every continuous map from a unicoherent, locally connected space to the circle has a continuous real
logarithm (`ContinuousMap.exists_circleExp_eq`).

* The plane is unicoherent and locally connected, so every continuous map from it to the circle has
  a continuous logarithm.
* The circle is connected, locally connected and normal but not unicoherent, and its identity map
  has no continuous logarithm. So unicoherence cannot be dropped from the theorem.
-/

open TauCeti

-- Every continuous map from the plane to the circle has a continuous logarithm.
example (f : C(ℂ, Circle)) : ∃ g : C(ℂ, ℝ), ∀ z, Circle.exp (g z) = f z :=
  f.exists_circleExp_eq

-- The circle is not unicoherent, and its identity map has no continuous logarithm.
example : ¬ UnicoherentSpace Circle ∧
    ¬ ∃ g : C(Circle, ℝ), ∀ z, Circle.exp (g z) = ContinuousMap.id Circle z :=
  ⟨not_unicoherentSpace_circle, fun ⟨g, hg⟩ ↦
    not_exists_continuous_circleExp_eq ⟨g, g.continuous, hg⟩⟩
