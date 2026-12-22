/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex

/-!
# Null edges

An edge `f : x ⟶ y` of a simplicial set is *null* (`SSet.Edge.IsNull`) if it is the long edge of a
`2`-simplex whose middle vertex is a zero vertex, that is, if it is a composite `x ⟶ z ⟶ y`
through a zero object `z`. In a pointed quasicategory these are the null-homotopic morphisms, those
whose class in the homotopy category factors through a zero object. They are what a stable
quasicategory uses in place of zero morphisms: for instance a tower is stably pro-zero when each of
its terms receives a null transition from a later one.

Every edge out of or into a zero vertex is null (`SSet.Edge.isNull_of_isZeroVertex_src`,
`SSet.Edge.isNull_of_isZeroVertex_tgt`), and the image of a null edge under a map preserving zero
vertices is null (`SSet.Edge.IsNull.map`). In a quasicategory a composite with a null edge is null
(`SSet.Edge.CompStruct.isNull_of_isNull_left`, `SSet.Edge.CompStruct.isNull_of_isNull_right`), so
being null is invariant under homotopy (`SSet.Edge.isNull_iff_of_homotopyL`), and the identity of
`x` is null exactly when `x` is a zero vertex (`SSet.Edge.isNull_id_iff`): if `id x` factors
through a zero vertex `z` as `x ⟶ z ⟶ x`, then `z ⟶ x ⟶ z` is homotopic to the identity because
`z` is terminal, so `x ⟶ z` is an equivalence and `x` is a zero vertex by invariance of zero
vertices under equivalence.

In the nerve of a category with a zero object, the edge of a morphism is null exactly when the
morphism is zero (`CategoryTheory.nerve.isNull_edgeMk_iff`).

## References

* J. Lurie, *Higher Algebra*, §1.1.1 (zero objects and pointed ∞-categories).
-/

public section

universe v u

open CategoryTheory Limits Simplicial

namespace SSet

variable {X Y : SSet.{u}}

namespace Edge

variable {x y : X _⦋0⦌}

/-- An edge `f : x ⟶ y` is *null* if it is a composite `x ⟶ z ⟶ y` through a zero vertex `z`,
that is, the long edge of a `2`-simplex whose middle vertex is a zero vertex. -/
def IsNull (f : Edge x y) : Prop :=
  ∃ (z : X _⦋0⦌) (g : Edge x z) (h : Edge z y), X.IsZeroVertex z ∧ Nonempty (CompStruct g h f)

lemma isNull_iff (f : Edge x y) :
    f.IsNull ↔
      ∃ (z : X _⦋0⦌) (g : Edge x z) (h : Edge z y), X.IsZeroVertex z ∧
        Nonempty (CompStruct g h f) :=
  Iff.rfl

/-- The long edge of a `2`-simplex whose middle vertex is a zero vertex is null. -/
lemma CompStruct.isNull {z : X _⦋0⦌} {g : Edge x z} {h : Edge z y} {f : Edge x y}
    (H : CompStruct g h f) (hz : X.IsZeroVertex z) : f.IsNull :=
  ⟨z, g, h, hz, ⟨H⟩⟩

/-- Being null only depends on the underlying `1`-simplex. -/
lemma isNull_iff_of_edge_eq {x' y' : X _⦋0⦌} {f : Edge x y} {f' : Edge x' y'}
    (h : f.edge = f'.edge) : f.IsNull ↔ f'.IsNull := by
  obtain rfl : x = x' := by rw [← f.src_eq, ← f'.src_eq, h]
  obtain rfl : y = y' := by rw [← f.tgt_eq, ← f'.tgt_eq, h]
  obtain rfl : f = f' := Edge.ext h
  rfl

/-- Every edge out of a zero vertex is null. -/
lemma isNull_of_isZeroVertex_src (hx : X.IsZeroVertex x) (f : Edge x y) : f.IsNull :=
  (CompStruct.idComp f).isNull hx

/-- Every edge into a zero vertex is null. -/
lemma isNull_of_isZeroVertex_tgt (hy : X.IsZeroVertex y) (f : Edge x y) : f.IsNull :=
  (CompStruct.compId f).isNull hy

/-- The image of a null edge under a map sending zero vertices to zero vertices is null. -/
lemma IsNull.map {f : Edge x y} (hf : f.IsNull) (φ : X ⟶ Y)
    (hφ : ∀ z : X _⦋0⦌, X.IsZeroVertex z → Y.IsZeroVertex (φ.app _ z)) : (f.map φ).IsNull :=
  let ⟨z, _, _, hz, ⟨H⟩⟩ := hf
  (H.map φ).isNull (hφ z hz)

/-- In a quasicategory, a composite `x ⟶ y ⟶ w` whose first edge is null is null. -/
lemma CompStruct.isNull_of_isNull_left [X.Quasicategory] {w : X _⦋0⦌} {f : Edge x y}
    {g : Edge y w} {h : Edge x w} (H : CompStruct f g h) (hf : f.IsNull) : h.IsNull :=
  let ⟨_, _, b, hz, ⟨H'⟩⟩ := hf
  (assoc' H' (compStruct b g) H).isNull hz

/-- In a quasicategory, a composite `w ⟶ x ⟶ y` whose second edge is null is null. -/
lemma CompStruct.isNull_of_isNull_right [X.Quasicategory] {w : X _⦋0⦌} {f : Edge x y}
    {g : Edge w x} {h : Edge w y} (H : CompStruct g f h) (hf : f.IsNull) : h.IsNull :=
  let ⟨_, a, _, hz, ⟨H'⟩⟩ := hf
  (assoc (compStruct g a) H' H).isNull hz

/-- In a quasicategory, being null is invariant under left homotopy of edges. -/
lemma isNull_iff_of_homotopyL [X.Quasicategory] {f f' : Edge x y} (H : HomotopyL f f') :
    f.IsNull ↔ f'.IsNull :=
  ⟨H.isNull_of_isNull_left, (assoc H (.idCompId y) (.compId f)).isNull_of_isNull_left⟩

/-- **In a quasicategory, the identity of a vertex is null exactly when the vertex is a zero
vertex.** -/
@[simp]
theorem isNull_id_iff [X.Quasicategory] : (Edge.id x).IsNull ↔ X.IsZeroVertex x := by
  refine ⟨fun ⟨z, g, h, hz, ⟨H⟩⟩ ↦ ?_, fun hx ↦ isNull_of_isZeroVertex_src hx _⟩
  -- The composite `z ⟶ x ⟶ z` is homotopic to the identity, since `z` is terminal.
  obtain ⟨H'⟩ := hz.isTerminalVertex.nonempty_compStruct h g (.id z)
  exact (isZeroVertex_iff_of_isEquivalence g (InvStruct.isEquivalence ⟨h, H, H'⟩)).2 hz

end Edge

end SSet

namespace CategoryTheory.nerve

open SSet ZeroObject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In the nerve of a category with a zero object, the edge of a morphism is null exactly when the
morphism is zero. -/
@[simp]
theorem isNull_edgeMk_iff [HasZeroObject C] {x y : C} (f : x ⟶ y) :
    (edgeMk f).IsNull ↔ f = 0 := by
  refine ⟨fun ⟨z, g, h, hz, ⟨H⟩⟩ ↦ ?_, fun hf ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
    obtain ⟨g, rfl⟩ := edgeMk_surjective g
    obtain ⟨h, rfl⟩ := edgeMk_surjective h
    rw [← (nonempty_compStruct_iff g h f).1 ⟨H⟩, ((isZeroVertex_iff z).1 hz).eq_zero_of_tgt g,
      zero_comp]
  · obtain ⟨H⟩ := (nonempty_compStruct_iff (0 : x ⟶ 0) (0 : 0 ⟶ y) f).2 (by rw [hf, zero_comp])
    exact H.isNull ((isZeroVertex_iff _).2 (isZero_zero C))

end CategoryTheory.nerve
