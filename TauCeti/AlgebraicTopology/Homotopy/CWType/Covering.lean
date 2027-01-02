/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Covering.Basic
public import TauCeti.Topology.CWComplex.Classical.CWType
import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.CWComplex
import TauCeti.AlgebraicTopology.UniversalCover.PathComponent
import TauCeti.Topology.CWComplex.Classical.DeltaGenerated
import TauCeti.Topology.CWComplex.Comparison
import TauCeti.Topology.Covering.Pullback

/-!
# Simply connected coverings of spaces of CW type

A space `X` of the homotopy type of a CW complex need not be locally path-connected, so the
based-path construction of the universal cover does not apply to it. It still has enough simply
connected coverings: the universal cover of a path component of a CW complex homotopy equivalent to
`X` pulls back to a covering of `X`, and the pullback is homotopy equivalent to this universal
cover.

## Main results

* `TauCeti.CWType.exists_isCoveringMap_simplyConnectedSpace`: every point of a space of CW type is
  in the image of a covering map from a simply connected space.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section 1.3.
-/

public section

open CategoryTheory Topology

universe u

namespace TauCeti

/-- **Spaces of CW type have simply connected coverings**: every point of a space `X` of CW type is
in the image of a covering map from a simply connected space. It is the base change to `X` of the
universal cover of a path component of a CW complex homotopy equivalent to `X`. -/
theorem CWType.exists_isCoveringMap_simplyConnectedSpace {X : Type u} [TopologicalSpace X]
    [CWType X] (x : X) :
    ∃ (E : TopCat.{u}) (q : E ⟶ TopCat.of X), SimplyConnectedSpace E ∧ IsCoveringMap q ∧
      x ∈ Set.range q := by
  obtain ⟨Z, _, _, C, _, ⟨e⟩⟩ := CWType.exists_homotopyEquiv (X := X)
  let := cwComplexUniv C
  have hp := UniversalCover.isCoveringMap_pathComponentCoverProj (e x)
  obtain ⟨z, hz⟩ : e x ∈ Set.range (UniversalCover.pathComponentCoverProj (e x)) := by
    rw [UniversalCover.range_pathComponentCoverProj]
    exact mem_pathComponent_self _
  have hq := hp.pullback_fst e.continuous
  exact ⟨TopCat.of (Function.Pullback e (UniversalCover.pathComponentCoverProj (e x))),
    TopCat.ofHom ⟨_, hq.continuous⟩, (hp.pullbackHomotopyEquiv e).simplyConnectedSpace, hq,
    ⟨⟨(x, z), hz.symm⟩, rfl⟩⟩

end TauCeti
