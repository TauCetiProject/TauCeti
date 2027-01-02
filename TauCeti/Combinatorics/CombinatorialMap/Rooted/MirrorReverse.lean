/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Rooted.RootSign
import TauCeti.Combinatorics.CombinatorialMap.Distance

/-!
# The mirror image of a pointed rooted map, with the root reversed

In a connected bipartite map with a marked vertex, the root dart points either away from the marked
vertex or towards it: this is the root sign `TauCeti.CombinatorialMap.PointedRootedClass.rootSign`.
Reversing the root exchanges the two signs, but it replaces the root face by the face on the other
side of the root edge. Taking the mirror image with the same root keeps the sign and also exchanges
these two faces. Doing both, `(σ, α, ρ) ↦ (σ⁻¹, α, α ρ)`, exchanges the signs and keeps the degree
of the root face. This transfers statements on the degree of the root face from the maps with one
root sign to those with the other.

Pointed rooted classes are classes of maps with a fixed root `r`, so the reversed root `α r` has to
be moved back to `r` by a relabelling. The class does not depend on which relabelling is used
(`TauCeti.CombinatorialMap.PointedRootedClass.mirrorReverse_mk_eq`). The definition uses `α` itself:
it gives the map with edge involution `α` and rotation `α σ⁻¹ α`, whose face permutation is the
inverse of that of the original map.

## Main definitions

* `TauCeti.CombinatorialMap.mirrorReverse`: the mirror image of a map, relabelled by `α`.
* `TauCeti.CombinatorialMap.PointedRootedClass.mirrorReverse`: the mirror image followed by root
  reversal, on the pointed rooted classes of maps with a property `P` that this operation preserves.

## Main statements

* `TauCeti.CombinatorialMap.PointedRootedClass.mirrorReverse_involutive`: `mirrorReverse` is an
  involution.
* `TauCeti.CombinatorialMap.PointedRootedClass.rootFaceDegree_forget_mirrorReverse`: it preserves
  the degree of the root face.
* `TauCeti.CombinatorialMap.PointedRootedClass.rootSign_mirrorReverse`: for connected bipartite
  maps, it exchanges the two root signs.

## References

* C. Marzouk, *On scaling limits of planar maps with stable face-degrees*, ALEA Lat. Am. J. Probab.
  Math. Stat. 15 (2018), 1089–1122, p. 8 of arXiv:1803.07899v1 (the mirror image and the reversal of
  the root edge of a pointed map, and their effect on the root face and on the root sign).
-/

open Equiv

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D)

/-! ### The operation on maps -/

/-- The **mirror image followed by root reversal**, as an operation on maps: the mirror image of
`M`, relabelled by the edge involution `α`. The relabelling carries the reversed root `α r` to `r`,
for every root `r`, so this map rooted at `r` is isomorphic to the mirror image rooted at `α r`. -/
def mirrorReverse : CombinatorialMap D := M.mirror.transport M.α

/-- The mirror image followed by root reversal is the mirror image, relabelled by the edge
involution. -/
theorem mirrorReverse_def : M.mirrorReverse = M.mirror.transport M.α := (rfl)

/-- The rotation of `M.mirrorReverse` is `α σ⁻¹ α`. -/
@[simp]
theorem mirrorReverse_σ : M.mirrorReverse.σ = M.α * M.σ⁻¹ * M.α := by
  rw [mirrorReverse_def, transport_σ, mirror_σ, permCongr_eq_mul, α_inv]

/-- The edge involution of `M.mirrorReverse` is that of `M`. -/
@[simp]
theorem mirrorReverse_α : M.mirrorReverse.α = M.α := by
  rw [mirrorReverse_def, transport_α, mirror_α, permCongr_eq_mul, mul_inv_cancel_right]

/-- The face permutation of `M.mirrorReverse` is the inverse of that of `M`. -/
@[simp]
theorem facePerm_mirrorReverse : M.mirrorReverse.facePerm = M.facePerm⁻¹ := by
  ext d
  simp [facePerm_def]

/-- Taking twice the mirror image followed by root reversal gives back the map. -/
@[simp]
theorem mirrorReverse_mirrorReverse : M.mirrorReverse.mirrorReverse = M := by
  ext <;> simp

/-- The mirror image followed by root reversal is an involution of the maps on a type of darts. -/
theorem mirrorReverse_involutive :
    Function.Involutive (mirrorReverse : CombinatorialMap D → CombinatorialMap D) :=
  mirrorReverse_mirrorReverse

/-- The mirror image followed by root reversal commutes with relabelling the darts. -/
@[simp]
theorem mirrorReverse_transport {D' : Type*} (e : D ≃ D') :
    (M.transport e).mirrorReverse = M.mirrorReverse.transport e := by
  ext <;> simp

/-- Two darts start at the same vertex of `M.mirrorReverse` iff the opposite darts start at the same
vertex of `M`. -/
@[simp]
theorem vertexOf_mirrorReverse_eq_iff {d d' : D} :
    M.mirrorReverse.vertexOf d = M.mirrorReverse.vertexOf d' ↔
      M.vertexOf (M.α d) = M.vertexOf (M.α d') := by
  rw [mirrorReverse_def]
  simp

/-- Two darts lie in the same face of `M.mirrorReverse` iff they lie in the same face of `M`. -/
@[simp]
theorem faceOf_mirrorReverse_eq_iff {d d' : D} :
    M.mirrorReverse.faceOf d = M.mirrorReverse.faceOf d' ↔ M.faceOf d = M.faceOf d' := by
  rw [mirrorReverse_def]
  simp

/-- `M.mirrorReverse` has as many vertices as `M`. -/
@[simp]
theorem vertexCount_mirrorReverse : M.mirrorReverse.vertexCount = M.vertexCount := by
  simp [mirrorReverse_def]

/-- `M.mirrorReverse` has as many edges as `M`. -/
@[simp]
theorem edgeCount_mirrorReverse : M.mirrorReverse.edgeCount = M.edgeCount := by
  simp [mirrorReverse_def]

/-- `M.mirrorReverse` has as many faces as `M`. -/
@[simp]
theorem faceCount_mirrorReverse : M.mirrorReverse.faceCount = M.faceCount := by
  simp [mirrorReverse_def]

/-- The degree of the vertex of a dart in `M.mirrorReverse` is the degree in `M` of the vertex of
the opposite dart. -/
@[simp]
theorem vertexDegree_mirrorReverse (d : D) :
    M.mirrorReverse.vertexDegree d = M.vertexDegree (M.α d) := by
  simp [mirrorReverse_def]

/-- The face of a dart has the same degree in `M.mirrorReverse` and in `M`. -/
@[simp]
theorem faceDegree_mirrorReverse (d : D) : M.mirrorReverse.faceDegree d = M.faceDegree d := by
  simp [mirrorReverse_def]

/-- The graph distance in `M.mirrorReverse` between the vertices of two darts is the distance in `M`
between the vertices of the opposite darts. -/
@[simp]
theorem dist_graph_mirrorReverse (d d' : D) :
    M.mirrorReverse.graph.dist (M.mirrorReverse.vertexOf d) (M.mirrorReverse.vertexOf d') =
      M.graph.dist (M.vertexOf (M.α d)) (M.vertexOf (M.α d')) := by
  rw [mirrorReverse_def]
  simp

/-- `M.mirrorReverse` is connected iff `M` is. -/
@[simp]
theorem isConnected_mirrorReverse_iff : M.mirrorReverse.IsConnected ↔ M.IsConnected := by
  simp [mirrorReverse_def]

/-- `M.mirrorReverse` is planar iff `M` is. -/
@[simp]
theorem isPlanar_mirrorReverse_iff [Finite D] : M.mirrorReverse.IsPlanar ↔ M.IsPlanar := by
  simp [mirrorReverse_def]

/-- `M.mirrorReverse` is bipartite iff `M` is. -/
@[simp]
theorem isBipartite_mirrorReverse_iff : M.mirrorReverse.IsBipartite ↔ M.IsBipartite := by
  simp [mirrorReverse_def]

/-- `M.mirrorReverse` is a quadrangulation iff `M` is. -/
@[simp]
theorem isQuadrangulation_mirrorReverse_iff :
    M.mirrorReverse.IsQuadrangulation ↔ M.IsQuadrangulation := by
  simp [mirrorReverse_def]

/-! ### The operation on pointed rooted classes -/

namespace PointedRootedClass

variable {P : CombinatorialMap D → Prop} {r : D}

/-- The **mirror image followed by root reversal** of a pointed rooted class. The class of `M`,
rooted at `r` and pointed at the vertex of `p`, goes to the class of the mirror image of `M`, rooted
at `α r` and pointed at the vertex of `p`. To have the root `r` again, the darts are relabelled by
`α`: this is the class of `M.mirrorReverse`, pointed at the vertex of `α p`. The property `P` of the
maps has to be preserved. -/
def mirrorReverse (hP : ∀ M, P M → P M.mirrorReverse) :
    PointedRootedClass P r → PointedRootedClass P r :=
  lift (fun M p ↦ mk r ⟨M.val.mirrorReverse, hP _ M.property⟩ (M.val.α p))
    fun ⟨M, _⟩ ⟨_, _⟩ p p' τ hr hτ hp ↦ mk_eq_mk_iff.2 ⟨τ, hr, by
      subst hτ
      simp, by
      subst hτ
      simpa using hp⟩

/-- The mirror image followed by root reversal, on the class of a map. -/
@[simp]
theorem mirrorReverse_mk (hP : ∀ M, P M → P M.mirrorReverse) (M : {M // P M}) (p : D) :
    mirrorReverse hP (mk r M p) =
      mk r ⟨M.val.mirrorReverse, hP _ M.property⟩ (M.val.α p) := by
  rw [mirrorReverse, lift_mk]

/-- The mirror image followed by root reversal can be computed with any relabelling `e` that moves
the reversed root `α r` back to `r`, for instance the transposition of `r` and `α r`. -/
theorem mirrorReverse_mk_eq (hP : ∀ M, P M → P M.mirrorReverse) (M : {M // P M}) (p : D)
    {e : Perm D} (he : e (M.val.α r) = r) (h : P (M.val.mirror.transport e)) :
    mirrorReverse hP (mk r M p) = mk r ⟨M.val.mirror.transport e, h⟩ (e p) := by
  rw [mirrorReverse_mk]
  exact mk_eq_mk_iff.2 ⟨M.val.α.trans e, he, by ext <;> simp, by simp⟩

/-- Taking twice the mirror image followed by root reversal gives back the pointed rooted class. -/
@[simp]
theorem mirrorReverse_mirrorReverse (hP : ∀ M, P M → P M.mirrorReverse)
    (c : PointedRootedClass P r) : mirrorReverse hP (mirrorReverse hP c) = c := by
  obtain ⟨M, p, rfl⟩ := c.exists_mk_eq
  simp

/-- **The mirror image followed by root reversal is an involution** of the pointed rooted
classes. -/
theorem mirrorReverse_involutive (hP : ∀ M, P M → P M.mirrorReverse) :
    Function.Involutive (mirrorReverse hP : PointedRootedClass P r → PointedRootedClass P r) :=
  mirrorReverse_mirrorReverse hP

/-- **The mirror image followed by root reversal preserves the degree of the root face.** -/
@[simp]
theorem rootFaceDegree_forget_mirrorReverse (hP : ∀ M, P M → P M.mirrorReverse)
    (c : PointedRootedClass P r) :
    (mirrorReverse hP c).forget.rootFaceDegree = c.forget.rootFaceDegree := by
  obtain ⟨M, p, rfl⟩ := c.exists_mk_eq
  simp

/-- **The mirror image followed by root reversal exchanges the two root signs** of the pointed
rooted connected bipartite maps. -/
theorem rootSign_mirrorReverse (hP : ∀ M, P M → P M.mirrorReverse)
    (hconn : ∀ M, P M → M.IsConnected) (hbip : ∀ M, P M → M.IsBipartite)
    (c : PointedRootedClass P r) : (mirrorReverse hP c).rootSign = !c.rootSign := by
  obtain ⟨M, p, rfl⟩ := c.exists_mk_eq
  have := (hconn _ M.property).dist_graph_vertexOf_α_eq_add_one_or (hbip _ M.property)
    (M.val.vertexOf p) r
  simp only [mirrorReverse_mk, rootSign_mk, mirrorReverse_α, dist_graph_mirrorReverse, α_α,
    ← decide_not, decide_eq_decide]
  omega

/-- The mirror image followed by root reversal commutes with transporting pointed rooted classes
along a bijection of the darts. -/
theorem mirrorReverse_transportEquiv {D' : Type*} {P' : CombinatorialMap D' → Prop}
    (hP : ∀ M, P M → P M.mirrorReverse) (hP' : ∀ M, P' M → P' M.mirrorReverse) (e : D ≃ D')
    (h : ∀ M, P M ↔ P' (M.transport e)) (c : PointedRootedClass P r) :
    mirrorReverse hP' (transportEquiv e h r c) = transportEquiv e h r (mirrorReverse hP c) := by
  obtain ⟨M, p, rfl⟩ := c.exists_mk_eq
  simp

end PointedRootedClass

end CombinatorialMap

end TauCeti
