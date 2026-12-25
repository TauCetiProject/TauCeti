/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.JansonStefansson

/-!
# Examples of the Janson–Stefánsson bijection

Small plane trees and their Janson–Stefánsson trees. Vertices of even depth are white and vertices
of odd depth are black. The labels show where each vertex goes: the white vertices become the
leaves. The last example is a family: a white root with `n` black leaves becomes a path with `n`
edges. For `n ≥ 1` this is the tree that codes the bipartite map with two vertices and `n` parallel
edges.
-/

public section

namespace TauCeti.Examples.JansonStefansson

open PlaneTree

variable {α : Type*}

/-- The tree with one edge keeps its shape, and its two vertices are exchanged. -/
example (w b : α) : (node w [leaf b]).jsWhite = node b [leaf w] := by simp

/-- The path with two edges from a white end becomes a black root with two white leaves. -/
example (w b w₁ : α) : (node w [node b [leaf w₁]]).jsWhite = node b [leaf w₁, leaf w] := by simp

/-- Conversely, a white root with two black leaves becomes the path with two edges that ends at the
white vertex. -/
example (w b₁ b₂ : α) : (node w [leaf b₁, leaf b₂]).jsWhite = node b₁ [node b₂ [leaf w]] := by simp

/-- A black vertex with two white children and a white parent becomes a vertex with three white
children, the parent last. -/
example (w b w₁ w₂ : α) :
    (node w [node b [leaf w₁, leaf w₂]]).jsWhite = node b [leaf w₁, leaf w₂, leaf w] := by simp

/-- A white root with two black children, of which only the second has a child: the root of the new
tree is the first black child, with one child. -/
example (w b₁ b₂ w₁ : α) :
    (node w [leaf b₁, node b₂ [leaf w₁]]).jsWhite = node b₁ [node b₂ [leaf w₁, leaf w]] := by simp

/-- The image of the previous tree has two leaves, one for each of its vertices `w` and `w₁` of even
depth. -/
example (w b₁ b₂ w₁ : α) :
    (node w [leaf b₁, node b₂ [leaf w₁]]).jsWhite.degrees.count 0 = 2 := by simp

/-- The same image has one vertex with two children. It is `b₂`, the only vertex of odd depth that
has one child in the original tree. -/
example (w b₁ b₂ w₁ : α) :
    (node w [leaf b₁, node b₂ [leaf w₁]]).jsWhite.degrees.count 2 = 1 := by simp

/-- A white root with the black leaves `bs` becomes the path through `bs`, in order, that ends at
the white vertex. For `bs = []` both trees have one vertex. -/
example (w : α) (bs : List α) :
    (node w (bs.map leaf)).jsWhite = bs.foldr (fun b t ↦ node b [t]) (leaf w) := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [ih]

end TauCeti.Examples.JansonStefansson
