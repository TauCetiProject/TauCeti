/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity

/-!
# Multigraph vertex-connectivity examples

These examples distinguish the empty graph, a singleton with arbitrarily many loops, and two
vertices joined by a nonempty edge set. The ambient types are infinite; the last example also
allows infinitely many parallel edges. Only the actual vertex set determines the size bound for
vertex connectivity.
-/

open Graph Set

example : (⊥ : Graph ℕ ℕ).vertexConnectivity = 0 := by
  have : IsEmpty V((⊥ : Graph ℕ ℕ)) := by rw [vertexSet_bot]; infer_instance
  simp

example : ¬(⊥ : Graph ℕ ℕ).IsVertexConnected 0 := by
  simp

example (F : Set ℕ) : (bouquet (7 : ℕ) F).vertexConnectivity = 0 := by
  have : Subsingleton V(bouquet (7 : ℕ) F) := by
    rw [vertexSet_bouquet]
    infer_instance
  simp

example (F : Set ℕ) : ¬(bouquet (7 : ℕ) F).IsVertexConnected 1 := by
  simp

-- This includes a single edge (`F = {37}`) and infinitely many parallel edges (`F = univ`).
example (F : Set ℕ) (hF : F.Nonempty) :
    (banana (0 : ℕ) 1 F).vertexConnectivity = 1 :=
  vertexConnectivity_banana (by decide) hF
