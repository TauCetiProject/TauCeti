/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Basic
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.HomotopyPullback.Cartesian
import TauCeti.AlgebraicTopology.GraphOfSpaces.Segment.Cube
import TauCeti.Topology.Homotopy.Extension.Pushout
import TauCeti.Topology.Homotopy.HomotopyPullback.Pasting

/-!
# The cube theorem for pushouts of topological spaces

For a pushout square

```
C --i--> B
|        |
a        j
v        v
A --k--> P
```

of topological spaces, collapsing the cylinder defines a map from the double mapping cylinder of
`i` and `a` to `P` (`TauCeti.GraphOfSpaces.segmentCollapse`). It is defined for every commutative
square and natural in it (`TauCeti.GraphOfSpaces.comp_segmentCollapse`). For a pushout it is a
homotopy equivalence if `i` is an embedding whose image has the homotopy extension property
(`TauCeti.GraphOfSpaces.exists_homotopyEquiv_segmentCollapse`). Indeed, the double mapping cylinder
is obtained by attaching `B` along `i` to the mapping cylinder of `a`, and `P` by attaching `B`
along `i` to `A`, and such attachments preserve homotopy equivalences.

So the cube theorem for double mapping cylinders gives **Mather's second cube theorem** for such
pushouts: in a commutative cube whose bottom and top faces are pushouts of this kind and whose back
faces are homotopy-cartesian, the front faces are homotopy-cartesian
(`CategoryTheory.IsPushout.isHomotopyCartesian_left_of_isHomotopyCartesian`,
`CategoryTheory.IsPushout.isHomotopyCartesian_right_of_isHomotopyCartesian`). If the vertical maps
between the corners of the two spans are weak homotopy equivalences, all these faces are
homotopy-cartesian, and the map between the pushouts is a weak homotopy equivalence too. This is the
**gluing lemma** (`CategoryTheory.IsPushout.isWeakHomotopyEquivalence_of_commSq`).

## References

* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263, Theorem 25.
* R. Brown, *Topology and Groupoids*, 2006, Section 7.5, for the gluing theorem for homotopy
  equivalences.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology unitInterval

universe u

namespace TauCeti

namespace GraphOfSpaces

variable {C A B P : TopCat.{u}} {i : C ⟶ B} {a : C ⟶ A} {j : B ⟶ P} {k : A ⟶ P}

/-- For a commutative square `i ≫ j = a ≫ k`, the map from the double mapping cylinder of `i` and
`a` to the opposite corner which is given by `j` and `k` and collapses the cylinder. -/
def segmentCollapse (h : CommSq i a j k) : C((segment i.hom a.hom).TotalSpace, P) :=
  segmentLift i.hom a.hom j.hom k.hom ((i ≫ j).hom.comp .fst) (fun _ ↦ rfl)
    fun p ↦ ConcreteCategory.congr_hom h.w p

@[simp] theorem segmentCollapse_vertexIncl_false (h : CommSq i a j k) (x : B) :
    segmentCollapse h ((segment i.hom a.hom).vertexIncl false x) = j x :=
  segmentLift_vertex_false ..

@[simp] theorem segmentCollapse_vertexIncl_true (h : CommSq i a j k) (x : A) :
    segmentCollapse h ((segment i.hom a.hom).vertexIncl true x) = k x :=
  segmentLift_vertex_true ..

@[simp] theorem segmentCollapse_cylinder_false (h : CommSq i a j k) (x : C × I) :
    segmentCollapse h ((segment i.hom a.hom).cylinder false x) = j (i x.1) :=
  segmentLift_cylinder_false ..

/-- **The double mapping cylinder computes the pushout along a cofibration.** If `i` is an embedding
whose image has the homotopy extension property, then the map from the double mapping cylinder of
`i` and `a` to the pushout is a homotopy equivalence. -/
theorem exists_homotopyEquiv_segmentCollapse (h : IsPushout i a j k) (hi : IsEmbedding i)
    (hB : HasHomotopyExtensionProperty (Set.range i)) :
    ∃ e : ContinuousMap.HomotopyEquiv (segment i.hom a.hom).TotalSpace P,
      e.toFun = segmentCollapse h.toCommSq := by
  -- The universe lifts of `B` and `C` occur in the span of `segmentIsPushout`. By definition `up X`
  -- sends `x` to `ULift.up x`, and its inverse sends `x` to `x.down`. After evaluation at a point,
  -- the steps below which are closed by `exact` use this and the lemma named there.
  let up (X : TopCat.{u}) : X ≅ TopCat.of (ULift.{u} X) := TopCat.isoOfHomeo Homeomorph.ulift.symm
  have h' : IsPushout (segmentSpanLeft i.hom)
      (segmentSpanRight a.hom ≫ TopCat.ofHom (MappingCylinder.proj a.hom)) ((up B).inv ≫ j) k :=
    h.of_iso (up C) (up B) (.refl _) (.refl _)
      (by ext x; exact (congrArg ULift.down (segmentSpanLeft_apply i.hom x)).symm)
      (by
        ext x
        exact ((congrArg (MappingCylinder.proj a.hom) (segmentSpanRight_apply a.hom x)).trans
          (DFunLike.congr_fun MappingCylinder.proj_comp_incl x)).symm)
      (by simp) (by simp)
  have hi' : IsEmbedding (segmentSpanLeft i.hom) := by
    convert Homeomorph.ulift.symm.isEmbedding.comp (hi.comp Homeomorph.ulift.isEmbedding) using 1
    exact funext fun c ↦ segmentSpanLeft_apply i.hom c.down
  have hB' : HasHomotopyExtensionProperty (Set.range (segmentSpanLeft i.hom)) := by
    have hr : Set.range (segmentSpanLeft i.hom) = Homeomorph.ulift.symm '' Set.range i := by
      rw [← Set.range_comp, ← ULift.up_surjective.range_comp]
      exact congrArg Set.range (funext fun c ↦ segmentSpanLeft_apply i.hom c)
    exact hr ▸ hB.image _
  obtain ⟨G, -, h₁, h₂⟩ := (segmentIsPushout i.hom a.hom).exists_homotopic_id_of_homotopic_id h'
    hi' hB' (f := TopCat.ofHom (MappingCylinder.homotopyEquiv a.hom).toFun)
    (g := TopCat.ofHom (MappingCylinder.homotopyEquiv a.hom).invFun)
    (by rw [MappingCylinder.homotopyEquiv_toFun])
    (MappingCylinder.homotopyEquiv a.hom).left_inv (MappingCylinder.homotopyEquiv a.hom).right_inv
    (F := TopCat.ofHom (segmentCollapse h.toCommSq))
    (by ext x; exact segmentCollapse_vertexIncl_false h.toCommSq x.down)
    (by
      ext x
      rw [TopCat.comp_app, TopCat.comp_app]
      simp only [TopCat.hom_ofHom, MappingCylinder.homotopyEquiv_toFun]
      induction x using MappingCylinder.ind with
      | cyl x => simp [h.w_apply]
      | base x => simp)
  exact ⟨⟨segmentCollapse h.toCommSq, G.hom, h₁, h₂⟩, rfl⟩

/-- If `i` is an embedding whose image has the homotopy extension property, then the map from the
double mapping cylinder of `i` and `a` to the pushout is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_segmentCollapse (h : IsPushout i a j k) (hi : IsEmbedding i)
    (hB : HasHomotopyExtensionProperty (Set.range i)) :
    (segmentCollapse h.toCommSq).IsWeakHomotopyEquivalence := by
  obtain ⟨e, he⟩ := exists_homotopyEquiv_segmentCollapse h hi hB
  exact he ▸ e.isWeakHomotopyEquivalence

variable {C' A' B' P' : TopCat.{u}} {i' : C' ⟶ B'} {a' : C' ⟶ A'} {j' : B' ⟶ P'} {k' : A' ⟶ P'}
  {γ : C ⟶ C'} {α : A ⟶ A'} {β : B ⟶ B'} {π : P ⟶ P'}

/-- The maps from the double mapping cylinders to the opposite corners are natural in the
commutative square. -/
theorem comp_segmentCollapse (h : CommSq i a j k) (h' : CommSq i' a' j' k')
    (si : CommSq i γ β i') (sa : CommSq a γ α a') (sj : CommSq j β π j') (sk : CommSq k α π k') :
    π.hom.comp (segmentCollapse h) =
      (segmentCollapse h').comp (segmentHom si.hom_comp_eq sa.hom_comp_eq).totalMap := by
  refine ContinuousMap.ext fun x ↦ ?_
  induction x using segment_ind with
  | inl x => simpa using ConcreteCategory.congr_hom sj.w x
  | inr x => simpa using ConcreteCategory.congr_hom sk.w x
  | cylinder x =>
    have hx := ConcreteCategory.congr_hom sj.w (i x.1)
    have hx' := ConcreteCategory.congr_hom si.w x.1
    simp_all

end GraphOfSpaces

open GraphOfSpaces

section Cube

variable {C A B P C' A' B' P' : TopCat.{u}}
  {i : C ⟶ B} {a : C ⟶ A} {j : B ⟶ P} {k : A ⟶ P}
  {i' : C' ⟶ B'} {a' : C' ⟶ A'} {j' : B' ⟶ P'} {k' : A' ⟶ P'}
  {γ : C ⟶ C'} {α : A ⟶ A'} {β : B ⟶ B'} {π : P ⟶ P'}

/-- For pushouts along embeddings with the homotopy extension property, the naturality square of the
maps from the double mapping cylinders to the pushouts is homotopy-cartesian. -/
private theorem isHomotopyCartesian_comp_segmentCollapse
    (h : IsPushout i a j k) (h' : IsPushout i' a' j' k')
    (hi : IsEmbedding i) (hi' : IsEmbedding i') (hB : HasHomotopyExtensionProperty (Set.range i))
    (hB' : HasHomotopyExtensionProperty (Set.range i'))
    (si : CommSq i γ β i') (sa : CommSq a γ α a') (sj : CommSq j β π j') (sk : CommSq k α π k') :
    IsHomotopyCartesian (comp_segmentCollapse h.toCommSq h'.toCommSq si sa sj sk) :=
  (isHomotopyCartesian_iff_top_of_bot _ (isWeakHomotopyEquivalence_segmentCollapse h' hi' hB')).2
    (isWeakHomotopyEquivalence_segmentCollapse h hi hB)

/-- **Mather's second cube theorem for pushouts along cofibrations, first inclusion.** Consider a
commutative cube of topological spaces whose top face `h` and bottom face `h'` are pushout squares,
along embeddings `i` and `i'` whose images have the homotopy extension property. If the two vertical
faces over `i'` and `a'` are homotopy-cartesian, then so is the vertical face over the first
inclusion `j'` into the pushout. -/
theorem _root_.CategoryTheory.IsPushout.isHomotopyCartesian_left_of_isHomotopyCartesian
    (h : IsPushout i a j k) (h' : IsPushout i' a' j' k')
    (hi : IsEmbedding i) (hi' : IsEmbedding i') (hB : HasHomotopyExtensionProperty (Set.range i))
    (hB' : HasHomotopyExtensionProperty (Set.range i'))
    {si : CommSq i γ β i'} {sa : CommSq a γ α a'} (sj : CommSq j β π j') (sk : CommSq k α π k')
    (hsi : si.IsHomotopyCartesian) (hsa : sa.IsHomotopyCartesian) : sj.IsHomotopyCartesian := by
  rw [CommSq.isHomotopyCartesian_iff] at hsi hsa ⊢
  exact ((isHomotopyCartesian_totalMap_segmentHom_segmentInl hsi hsa).paste_horiz
    (isHomotopyCartesian_comp_segmentCollapse h h' hi hi' hB hB' si sa sj sk)).congr_horiz
      (by ext; simp) (by ext; simp) _

/-- **Mather's second cube theorem for pushouts along cofibrations, second inclusion.** Consider a
commutative cube of topological spaces whose top face `h` and bottom face `h'` are pushout squares,
along embeddings `i` and `i'` whose images have the homotopy extension property. If the two vertical
faces over `i'` and `a'` are homotopy-cartesian, then so is the vertical face over the second
inclusion `k'` into the pushout. -/
theorem _root_.CategoryTheory.IsPushout.isHomotopyCartesian_right_of_isHomotopyCartesian
    (h : IsPushout i a j k) (h' : IsPushout i' a' j' k')
    (hi : IsEmbedding i) (hi' : IsEmbedding i') (hB : HasHomotopyExtensionProperty (Set.range i))
    (hB' : HasHomotopyExtensionProperty (Set.range i'))
    {si : CommSq i γ β i'} {sa : CommSq a γ α a'} (sj : CommSq j β π j') (sk : CommSq k α π k')
    (hsi : si.IsHomotopyCartesian) (hsa : sa.IsHomotopyCartesian) : sk.IsHomotopyCartesian := by
  rw [CommSq.isHomotopyCartesian_iff] at hsi hsa ⊢
  exact ((isHomotopyCartesian_totalMap_segmentHom_segmentInr hsi hsa).paste_horiz
    (isHomotopyCartesian_comp_segmentCollapse h h' hi hi' hB hB' si sa sj sk)).congr_horiz
      (by ext; simp) (by ext; simp) _

/-- **The gluing lemma for weak homotopy equivalences.** Consider a commutative cube of topological
spaces whose top face `h` and bottom face `h'` are pushout squares, along embeddings `i` and `i'`
whose images have the homotopy extension property. If the vertical maps `γ`, `β` and `α` between
the corners of the two spans are weak homotopy equivalences, then so is the induced map `π` of the
pushouts. -/
theorem _root_.CategoryTheory.IsPushout.isWeakHomotopyEquivalence_of_commSq
    (h : IsPushout i a j k) (h' : IsPushout i' a' j' k')
    (hi : IsEmbedding i) (hi' : IsEmbedding i') (hB : HasHomotopyExtensionProperty (Set.range i))
    (hB' : HasHomotopyExtensionProperty (Set.range i'))
    (si : CommSq i γ β i') (sa : CommSq a γ α a') (sj : CommSq j β π j') (sk : CommSq k α π k')
    (hγ : γ.hom.IsWeakHomotopyEquivalence) (hβ : β.hom.IsWeakHomotopyEquivalence)
    (hα : α.hom.IsWeakHomotopyEquivalence) : π.hom.IsWeakHomotopyEquivalence := by
  -- A square whose vertical maps are weak homotopy equivalences is homotopy-cartesian.
  have vert {X X' Y Y' : TopCat.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'} {φ : X ⟶ X'} {ψ : Y ⟶ Y'}
      (s : CommSq f φ ψ f') (hφ : φ.hom.IsWeakHomotopyEquivalence)
      (hψ : ψ.hom.IsWeakHomotopyEquivalence) : s.IsHomotopyCartesian :=
    CommSq.IsHomotopyCartesian.flip <| (CommSq.isHomotopyCartesian_iff s.flip).2 <|
      (isHomotopyCartesian_iff_top_of_bot _ hψ).2 hφ
  have hsj := h.isHomotopyCartesian_left_of_isHomotopyCartesian h' hi hi' hB hB' sj sk
    (vert si hγ hβ) (vert sa hγ hα)
  have hsk := h.isHomotopyCartesian_right_of_isHomotopyCartesian h' hi hi' hB hB' sj sk
    (vert si hγ hβ) (vert sa hγ hα)
  -- The map `π` is a weak homotopy equivalence if the square from `π` to `𝟙 P'` is
  -- homotopy-cartesian, which may be checked over `B'` and `A'` since these cover `P'`.
  let R : CommSq π π (𝟙 P') (𝟙 P') := ⟨rfl⟩
  refine (isHomotopyCartesian_iff_top_of_bot R.hom_comp_eq .id).1 <|
    isHomotopyCartesian_of_forall_exists_paste_horiz _ fun y ↦ ?_
  have hy : y ∈ Set.range j' ∪ Set.range k' :=
    TauCeti.TopCat.range_union_range_of_isPushout h' ▸ Set.mem_univ y
  obtain ⟨b, rfl⟩ | ⟨b, rfl⟩ := hy
  · exact ⟨B, B', _, _, j.hom, β.hom, j'.hom, sj.hom_comp_eq,
      (CommSq.isHomotopyCartesian_iff _).1 hsj,
      (CommSq.isHomotopyCartesian_iff _).1 (vert (sj.horiz_comp R) hβ .id), b, .refl _⟩
  · exact ⟨A, A', _, _, k.hom, α.hom, k'.hom, sk.hom_comp_eq,
      (CommSq.isHomotopyCartesian_iff _).1 hsk,
      (CommSq.isHomotopyCartesian_iff _).1 (vert (sk.horiz_comp R) hα .id), b, .refl _⟩

end Cube

end TauCeti
