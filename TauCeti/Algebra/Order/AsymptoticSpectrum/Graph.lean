/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Order.Defs.Unbundled
public import TauCeti.Combinatorics.SimpleGraph.StrongProduct

/-!
# Finite graphs and the cohomomorphism preorder

On `TauCeti.FinGraph`, addition is `SimpleGraph.sum` and multiplication is
`SimpleGraph.strongProd`. The relation `TauCeti.cohomLE` orders finite graphs by the existence
of homomorphisms between their complements, as in Zuiddam, *The asymptotic spectrum of graphs
and the Shannon capacity*, §4.
-/

public section

namespace TauCeti

open SimpleGraph

/-- A `SimpleGraph` bundled with a finite vertex type. -/
structure FinGraph where
  /-- The vertex type. -/
  V : Type
  /-- A finite enumeration of the vertices. -/
  [fintype : Fintype V]
  /-- The simple graph on the vertex type `V`. -/
  G : SimpleGraph V

attribute [instance] FinGraph.fintype

namespace FinGraph

/-- Zero is the edgeless graph on `Fin 0`. -/
instance : Zero FinGraph := ⟨⟨Fin 0, ⊥⟩⟩

@[simp] theorem V_zero : (0 : FinGraph).V = Fin 0 := rfl
@[simp] theorem G_zero : (0 : FinGraph).G = ⊥ := rfl

/-- One is the edgeless graph on `Fin 1`. -/
instance : One FinGraph := ⟨⟨Fin 1, ⊥⟩⟩

@[simp] theorem V_one : (1 : FinGraph).V = Fin 1 := rfl
@[simp] theorem G_one : (1 : FinGraph).G = ⊥ := rfl

/-- Addition is `SimpleGraph.sum` on the sum of the vertex types. -/
instance : Add FinGraph := ⟨fun G H => ⟨G.V ⊕ H.V, G.G.sum H.G⟩⟩

@[simp] theorem V_add (G H : FinGraph) : (G + H).V = (G.V ⊕ H.V) := rfl
@[simp] theorem G_add (G H : FinGraph) : (G + H).G = G.G.sum H.G := rfl

/-- Multiplication is `SimpleGraph.strongProd` on the product of the vertex types. -/
instance : Mul FinGraph := ⟨fun G H => ⟨G.V × H.V, G.G.strongProd H.G⟩⟩

@[simp] theorem V_mul (G H : FinGraph) : (G * H).V = (G.V × H.V) := rfl
@[simp] theorem G_mul (G H : FinGraph) : (G * H).G = G.G.strongProd H.G := rfl

end FinGraph

/-- `cohomLE G H` means that there is a graph homomorphism from the complement of `G` to
the complement of `H`. -/
def cohomLE (G H : FinGraph) : Prop :=
  Nonempty (G.Gᶜ →g H.Gᶜ)

/-- The relation `cohomLE` is the existence of a homomorphism between the complements. -/
@[simp]
theorem cohomLE_iff {G H : FinGraph} : cohomLE G H ↔ Nonempty (G.Gᶜ →g H.Gᶜ) :=
  Iff.rfl

/-- The relation `cohomLE` is a preorder by identity and composition of graph homomorphisms. -/
instance isPreorder_cohomLE : IsPreorder FinGraph cohomLE where
  refl G := cohomLE_iff.mpr ⟨Hom.id⟩
  trans G H K hGH hHK := by
    obtain ⟨f⟩ := cohomLE_iff.mp hGH
    obtain ⟨g⟩ := cohomLE_iff.mp hHK
    exact cohomLE_iff.mpr ⟨g.comp f⟩

end TauCeti
