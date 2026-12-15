/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.ClosedWeb.Planar

/-!
# The tetrahedral web

The link of a singular vertex of a foam is a closed web with four trivalent vertices and six
edges, one between each pair of vertices: the one-skeleton of a tetrahedron drawn on the sphere.
This file supplies it as a `TauCeti.ClosedWeb` and the predicate
`TauCeti.ClosedWeb.IsTetrahedral` of being isomorphic to it or to its mirror image.

`TauCeti.ClosedWeb.tetrahedron` has two merges and two splits. With edges labelled `a`, `b`, `c`,
`a + b`, `a + b + c` and `b + c`, its vertices carry the ordered equations `a + b = a + b`,
`(a + b) + c = a + b + c`, `a + (b + c) = a + b + c` and `b + c = b + c`, in the slot order of
`TauCeti.ClosedWeb`. This is the associativity configuration at a singular vertex. The web is
compatibly planar (`TauCeti.ClosedWeb.isCompatiblyPlanar_tetrahedron`): its four faces are
triangles, so `V - E + F = 4 - 6 + 4 = 2`.

The two chiralities of a singular vertex have mirror links, so `IsTetrahedral` allows both. It is
invariant under isomorphism, mirror reversal and orientation reversal: orientation reversal turns
the tetrahedral web into its mirror (`TauCeti.ClosedWeb.tetrahedronReverseIso`).

## References

* L.-H. Robert, E. Wagner, *A closed formula for the evaluation of foams*, Quantum Topology 11
  (2020), arXiv:1702.04140v3, Definition 2.1 and Remark 2.2.
* F. Goertz, L. Marino, P. Wedrich, *Monoidal 2-categories from foam evaluation*,
  arXiv:2602.11120v1, Definition 2.1.
-/

public section

namespace TauCeti

universe u v

namespace ClosedWeb

/-- The oriented tetrahedral web. Vertices `0` and `1` are merges and `2` and `3` splits. Edges
`0`, `1`, `2`, `3`, `4`, `5` play the roles of the labels `a`, `b`, `c`, `a + b`, `a + b + c` and
`b + c`: edge `3` runs from merge `0` to merge `1`, edge `4` from merge `1` to split `2`, edge `5`
from split `2` to split `3`, and the edges `0`, `1`, `2` run from the splits back to the merges.
Each vertex lists its odd end and then the two other ends in the order of the ordered vertex rule
`a + b = c`. -/
abbrev tetrahedron : ClosedWeb where
  Vertex := Fin 4
  Edge := Fin 6
  Circle := PEmpty
  ends :=
    { toFun := fun x ↦
        ![![(3, false), (0, true), (1, true)], ![(4, false), (3, true), (2, true)],
          ![(4, true), (0, false), (5, false)], ![(5, true), (1, false), (2, false)]] x.1 x.2
      invFun := fun d ↦ cond d.2
        (![(0, 1), (0, 2), (1, 2), (1, 1), (2, 0), (3, 0)] d.1)
        (![(2, 1), (3, 1), (3, 2), (0, 0), (1, 0), (2, 2)] d.1)
      left_inv := by decide
      right_inv := by decide }
  orientation_one := by decide
  orientation_two := by decide

/-- The effective rotation of the tetrahedral web, tabulated by edge and end. -/
private def tetrahedronRotation (d : Fin 6 × Bool) : Fin 6 × Bool :=
  cond d.2 (![(3, false), (0, true), (3, true), (4, false), (0, false), (1, false)] d.1)
    (![(5, false), (2, false), (5, true), (1, true), (2, true), (4, true)] d.1)

private theorem rotation_tetrahedron_apply (d : tetrahedron.End) :
    tetrahedron.rotation d = tetrahedronRotation d := by
  have hm : ∀ v : Fin 4, tetrahedron.IsMerge v ↔ v < 2 := by
    intro v
    rw [isMerge_def]
    revert v
    decide
  obtain ⟨⟨v, i⟩, rfl⟩ := tetrahedron.ends.surjective d
  by_cases hv : v < 2
  · rw [rotation_ends_of_isMerge _ ((hm v).2 hv)]
    revert v i
    decide
  · rw [rotation_ends_of_isSplit _ ((not_isMerge_iff _ v).1 (mt (hm v).1 hv))]
    revert v i
    decide

/-- The faces of the tetrahedral web are triangles. -/
theorem facePerm_tetrahedron_pow_three : tetrahedron.facePerm ^ 3 = 1 := by
  refine Equiv.ext fun d ↦ ?_
  simp only [pow_three, Equiv.Perm.mul_apply, facePerm_apply, endSwap_apply,
    rotation_tetrahedron_apply, Equiv.Perm.one_apply]
  revert d
  decide

/-- No interval end of the tetrahedral web is fixed by the face traversal. -/
theorem facePerm_tetrahedron_ne_self (d : tetrahedron.End) : tetrahedron.facePerm d ≠ d := by
  rw [facePerm_apply, endSwap_apply, rotation_tetrahedron_apply]
  revert d
  decide

/-- The tetrahedral web has four faces. -/
@[simp] theorem faceCount_tetrahedron : tetrahedron.faceCount = 4 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := tetrahedron.mul_faceCount_eq_card_end facePerm_tetrahedron_pow_three
    facePerm_tetrahedron_ne_self
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool] at h
  omega

/-- The tetrahedral web is connected: it has a single component. -/
@[simp] theorem card_component_tetrahedron : Fintype.card tetrahedron.Component = 1 := by
  -- Every pair of vertices is joined by an edge, so every end is reached from a fixed end by
  -- turning around its vertex, crossing one edge and turning again.
  have h : ∀ y : Fin 6 × Bool, ∃ j k : Fin 3, ∃ b : Bool,
      tetrahedronRotation^[k] (cond b (fun d ↦ (d.1, !d.2)) id
        (tetrahedronRotation^[j] ((3 : Fin 6), false))) = y := by
    decide
  have hrot : ⇑tetrahedron.rotation = tetrahedronRotation := funext rotation_tetrahedron_apply
  refine card_component_eq_one ((3 : Fin 6), false) fun y ↦ ?_
  obtain ⟨j, k, b, rfl⟩ := h y
  have hR (n : ℕ) : tetrahedron.rotation ^ n ∈ tetrahedron.toRibbonGraph.rotationGroup :=
    pow_mem tetrahedron.toRibbonGraph.rotB_mem_rotationGroup n
  cases b
  · refine ⟨tetrahedron.rotation ^ (k : ℕ) * tetrahedron.rotation ^ (j : ℕ),
      mul_mem (hR k) (hR j), ?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_pow, hrot, Bool.cond_false, id]
  · refine ⟨tetrahedron.rotation ^ (k : ℕ) * tetrahedron.endSwap * tetrahedron.rotation ^ (j : ℕ),
      mul_mem (mul_mem (hR k) tetrahedron.toRibbonGraph.rotW_mem_rotationGroup) (hR j), ?_⟩
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.coe_pow, hrot, endSwap_apply, Bool.cond_true]

/-- **The tetrahedral web is compatibly planar**: it has `V - E + F = 4 - 6 + 4 = 2`. -/
theorem isCompatiblyPlanar_tetrahedron : tetrahedron.IsCompatiblyPlanar := by
  rw [isCompatiblyPlanar_def, eulerChar_def, faceCount_tetrahedron, card_component_tetrahedron]
  simp

/-- Orientation reversal turns the tetrahedral web into its mirror image. The vertices `0`, `1`,
`2`, `3` go to `3`, `2`, `1`, `0`, and the edges `a`, `c`, `a + b`, `b + c` go to `c`, `a`,
`b + c`, `a + b`, while `b` and `a + b + c` are fixed. -/
def tetrahedronReverseIso : tetrahedron.reverse.Iso tetrahedron.mirror where
  vertex := Fin.revPerm
  edge :=
    { toFun := ![2, 1, 0, 5, 4, 3]
      invFun := ![2, 1, 0, 5, 4, 3]
      left_inv := by decide
      right_inv := by decide }
  circle := Equiv.refl _
  map_ends := by decide

/-- A closed web is **tetrahedral** when it is isomorphic to the tetrahedral web or to its mirror
image. These are the links of the two chiralities of a singular vertex of a foam. -/
def IsTetrahedral (W : ClosedWeb.{u}) : Prop :=
  Nonempty (W.Iso tetrahedron) ∨ Nonempty (W.Iso tetrahedron.mirror)

theorem isTetrahedral_def (W : ClosedWeb.{u}) :
    W.IsTetrahedral ↔
      Nonempty (W.Iso tetrahedron) ∨ Nonempty (W.Iso tetrahedron.mirror) :=
  Iff.rfl

/-- The tetrahedral web is tetrahedral. -/
@[simp] theorem isTetrahedral_tetrahedron : tetrahedron.IsTetrahedral := .inl ⟨Iso.refl _⟩

/-- The mirror image of the tetrahedral web is tetrahedral. -/
theorem isTetrahedral_tetrahedron_mirror : tetrahedron.mirror.IsTetrahedral :=
  .inr ⟨Iso.refl _⟩

/-- Being tetrahedral is invariant under isomorphism. -/
theorem Iso.isTetrahedral_iff {W : ClosedWeb.{u}} {V : ClosedWeb.{v}} (f : W.Iso V) :
    W.IsTetrahedral ↔ V.IsTetrahedral := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact h.imp (fun ⟨g⟩ ↦ ⟨f.symm.trans g⟩) (fun ⟨g⟩ ↦ ⟨f.symm.trans g⟩)
  · exact h.imp (fun ⟨g⟩ ↦ ⟨f.trans g⟩) (fun ⟨g⟩ ↦ ⟨f.trans g⟩)

/-- A tetrahedral web has no vertex-free circles. -/
theorem IsTetrahedral.isEmpty_circle {W : ClosedWeb.{u}} (h : W.IsTetrahedral) :
    IsEmpty W.Circle := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ <;> exact f.circle.isEmpty

/-- The mirror image of a tetrahedral web is tetrahedral. -/
theorem IsTetrahedral.mirror {W : ClosedWeb.{u}} (h : W.IsTetrahedral) :
    W.mirror.IsTetrahedral := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact .inr ⟨f.mirror⟩
  · exact .inl ⟨tetrahedron.mirror_mirror ▸ f.mirror⟩

/-- The orientation reversal of a tetrahedral web is tetrahedral. -/
theorem IsTetrahedral.reverse {W : ClosedWeb.{u}} (h : W.IsTetrahedral) :
    W.reverse.IsTetrahedral := by
  rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · exact .inr ⟨f.reverse.trans tetrahedronReverseIso⟩
  · exact .inl ⟨tetrahedron.mirror_mirror ▸ f.reverse.trans tetrahedronReverseIso.mirror⟩

/-- A web is tetrahedral exactly when its mirror image is. -/
@[simp] theorem isTetrahedral_mirror_iff {W : ClosedWeb.{u}} :
    W.mirror.IsTetrahedral ↔ W.IsTetrahedral :=
  ⟨fun h ↦ W.mirror_mirror ▸ h.mirror, .mirror⟩

/-- A web is tetrahedral exactly when its orientation reversal is. -/
@[simp] theorem isTetrahedral_reverse_iff {W : ClosedWeb.{u}} :
    W.reverse.IsTetrahedral ↔ W.IsTetrahedral :=
  ⟨fun h ↦ W.reverse_reverse ▸ h.reverse, .reverse⟩

end ClosedWeb

end TauCeti
