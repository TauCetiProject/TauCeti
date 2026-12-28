/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.RepresentationTheory.Quiver.Zigzag.Orientation

/-!
# Darts and nontrivial connected components

A dart specifies a component containing an edge. The darts chosen by any orientation
still cover all such components, so data constant on these components can be recovered
from their values on the chosen darts.
-/

public section

open TauCeti

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The nontrivial component containing a dart. -/
def Dart.nontrivialComponent (d : G.Dart) :
    {C : G.ConnectedComponent // C.supp.Nontrivial} :=
  ⟨G.connectedComponentMk d.fst, nontrivial_supp_connectedComponentMk_iff.mpr ⟨_, d.adj⟩⟩

@[simp]
theorem Dart.nontrivialComponent_val (d : G.Dart) :
    d.nontrivialComponent.val = G.connectedComponentMk d.fst := (rfl)

@[simp]
theorem Dart.nontrivialComponent_symm (d : G.Dart) :
    d.symm.nontrivialComponent = d.nontrivialComponent := by
  apply Subtype.ext
  exact ConnectedComponent.connectedComponentMk_eq_of_adj d.adj.symm

/-- Every component with at least two vertices contains a chosen dart. -/
theorem _root_.TauCeti.DoubledQuiver.Orientation.nontrivialComponent_surjective
    (O : DoubledQuiver.Orientation G) :
    Function.Surjective (fun e : O.carrier ↦ e.val.nontrivialComponent) := by
  rintro ⟨C, hC⟩
  obtain ⟨x, rfl⟩ := C.exists_rep
  obtain ⟨y, hxy⟩ := nontrivial_supp_connectedComponentMk_iff.mp hC
  let d : G.Dart := ⟨(x, y), hxy⟩
  by_cases hd : d ∈ O
  · exact ⟨⟨d, hd⟩, rfl⟩
  · exact ⟨⟨d.symm, (O.symm_mem_iff_notMem d).mpr hd⟩, d.nontrivialComponent_symm⟩

end SimpleGraph
