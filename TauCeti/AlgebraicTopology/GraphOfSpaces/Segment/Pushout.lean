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
import TauCeti.Topology.Homotopy.Extension.HomotopyEquivRel
import TauCeti.Topology.Homotopy.Extension.MappingCylinder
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
`a` and `i` to `P` (`TauCeti.GraphOfSpaces.segmentToPushout`). It is a weak homotopy equivalence if
`i` is an embedding whose image has the homotopy extension property
(`TauCeti.GraphOfSpaces.isWeakHomotopyEquivalence_segmentToPushout`). Indeed, by Dold's theorem the
projection of the mapping cylinder of `i` to `B` is then a homotopy equivalence relative to `C`, and
such equivalences can be glued to `A`.

So the cube theorem for double mapping cylinders gives **Mather's second cube theorem** for such
pushouts: in a commutative cube whose bottom and top faces are pushouts of this kind and whose back
faces are homotopy-cartesian, the front faces are homotopy-cartesian
(`TauCeti.isHomotopyCartesian_of_isPushout_of_isHomotopyCartesian_left`,
`TauCeti.isHomotopyCartesian_of_isPushout_of_isHomotopyCartesian_right`).

## References

* M. Mather, *Pull-backs in homotopy theory*, Canad. J. Math. **28** (1976), 225–263, Theorem 25.
* A. Dold, *Partitions of unity in the theory of fibrations*, Ann. of Math. **78** (1963), 223–255.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology unitInterval

universe u

namespace TauCeti

namespace GraphOfSpaces

variable {C A B P : TopCat.{u}} {i : C ⟶ B} {a : C ⟶ A} {j : B ⟶ P} {k : A ⟶ P}

/-- The map from the double mapping cylinder of a span to its pushout which collapses the
cylinder. -/
def segmentToPushout (h : IsPushout i a j k) : C((segment a.hom i.hom).TotalSpace, P) :=
  segmentLift a.hom i.hom k.hom j.hom ((a ≫ k).hom.comp .fst) (fun _ ↦ rfl)
    fun p ↦ (ConcreteCategory.congr_hom h.w p).symm

@[simp] theorem segmentToPushout_vertexIncl_false (h : IsPushout i a j k) (x : A) :
    segmentToPushout h ((segment a.hom i.hom).vertexIncl false x) = k x :=
  segmentLift_vertex_false ..

@[simp] theorem segmentToPushout_vertexIncl_true (h : IsPushout i a j k) (x : B) :
    segmentToPushout h ((segment a.hom i.hom).vertexIncl true x) = j x :=
  segmentLift_vertex_true ..

@[simp] theorem segmentToPushout_cylinder_false (h : IsPushout i a j k) (x : C × I) :
    segmentToPushout h ((segment a.hom i.hom).cylinder false x) = k (a x.1) :=
  segmentLift_cylinder_false ..

/-- The homotopy equivalence from the mapping cylinder of `i : C → B` to `B` has an inverse relative
to `C`, if `i` is an embedding whose image has the homotopy extension property. -/
private theorem exists_inverse_mappingCylinder_homotopyEquiv (hi : IsEmbedding i)
    (hB : HasHomotopyExtensionProperty (Set.range i)) :
    ∃ G : C(B, MappingCylinder i.hom), (∀ c, G (i c) = MappingCylinder.incl i.hom c) ∧
      (G.comp (MappingCylinder.homotopyEquiv i.hom).toFun).HomotopicRel (.id _)
        (Set.range (MappingCylinder.incl i.hom)) ∧
      ((MappingCylinder.homotopyEquiv i.hom).toFun.comp G).HomotopicRel (.id _) (Set.range i) := by
  let e : Set.range (MappingCylinder.incl i.hom) ≃ₜ Set.range i :=
    (MappingCylinder.inclHomeomorph i.hom).symm.trans hi.toHomeomorph
  obtain ⟨G, hG, hG₁, hG₂⟩ := (MappingCylinder.hasHomotopyExtensionProperty_range_incl
    (f := i.hom)).exists_inverse_homotopicRel hB (MappingCylinder.homotopyEquiv i.hom) e fun x ↦ by
      obtain ⟨c, rfl⟩ := (MappingCylinder.inclHomeomorph i.hom).surjective x
      simp [e]
  refine ⟨G, fun c ↦ ?_, hG₁, hG₂⟩
  have h' : hi.toHomeomorph c = ⟨i c, c, rfl⟩ := Subtype.ext (hi.toHomeomorph_apply_coe c)
  rw [hG ⟨i c, c, rfl⟩]
  simp [e, ← h']

/-- **The double mapping cylinder computes the pushout along a cofibration.** If `i` is an embedding
whose image has the homotopy extension property, then the map from the double mapping cylinder of
`a` and `i` to the pushout is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_segmentToPushout (h : IsPushout i a j k) (hi : IsEmbedding i)
    (hB : HasHomotopyExtensionProperty (Set.range i)) :
    (segmentToPushout h).IsWeakHomotopyEquivalence := by
  let m := segmentMappingCylinderMap a.hom i.hom
  -- By Dold's theorem the projection of the mapping cylinder has a homotopy inverse `G` under `C`.
  obtain ⟨G, hGi, hG₁, hG₂⟩ := exists_inverse_mappingCylinder_homotopyEquiv hi hB
  have hπm : (segmentToPushout h).comp m = j.hom.comp (MappingCylinder.proj i.hom) := by
    ext x <;> simp [m, h.w_apply]
  -- Glueing `G` to the identity of `A` gives the inverse `s`.
  let s : P ⟶ TopCat.of (segment a.hom i.hom).TotalSpace :=
    h.desc (TopCat.ofHom (m.comp G)) (TopCat.ofHom (segmentInl a.hom i.hom)) (by
      ext c
      exact (congrArg m (hGi c)).trans <|
        (segmentMappingCylinderMap_incl a.hom i.hom c).trans (segmentInl_apply ..).symm)
  have hjs (b : B) : s (j b) = m (G b) := ConcreteCategory.congr_hom (h.inl_desc _ _ _) b
  have hks (x : A) : s (k x) = (segment a.hom i.hom).vertexIncl false x :=
    (ConcreteCategory.congr_hom (h.inr_desc _ _ _) x).trans (segmentInl_apply ..)
  refine (ContinuousMap.HomotopyEquiv.mk (segmentToPushout h) s.hom ?_ ?_).isWeakHomotopyEquivalence
  · obtain ⟨H⟩ := (segmentIsPushout a.hom i.hom).flip.homotopicRel_of_homotopicRel_comp_inl
      (f := s.hom.comp (segmentToPushout h)) (g := .id _) (fun x ↦ by
        obtain ⟨x, rfl⟩ := ULift.up_surjective x
        exact (congrArg s (segmentToPushout_vertexIncl_false h x)).trans (hks x)) (by
        have hsm : (s.hom.comp (segmentToPushout h)).comp m =
            m.comp (G.comp (MappingCylinder.homotopyEquiv i.hom).toFun) := by
          rw [ContinuousMap.comp_assoc, hπm, MappingCylinder.homotopyEquiv_toFun]
          exact ContinuousMap.ext fun x ↦ hjs _
        have hrange : Set.range (segmentSpanRight i.hom) =
            Set.range (MappingCylinder.incl i.hom) := by
          rw [← ULift.up_surjective.range_comp]
          exact congrArg Set.range (funext fun c ↦ segmentSpanRight_apply i.hom c)
        have hm := hG₁.comp_continuousMap m
        rw [ContinuousMap.comp_id] at hm
        rw [hrange, TopCat.hom_ofHom, hsm, ContinuousMap.id_comp]
        exact hm)
    exact ⟨H.toHomotopy⟩
  · obtain ⟨H⟩ := h.homotopicRel_of_homotopicRel_comp_inl
      (f := (segmentToPushout h).comp s.hom) (g := .id _) (fun x ↦
        (congrArg (segmentToPushout h) (hks x)).trans (segmentToPushout_vertexIncl_false h x)) (by
        have hsj : ((segmentToPushout h).comp s.hom).comp j.hom =
            j.hom.comp ((MappingCylinder.homotopyEquiv i.hom).toFun.comp G) := by
          rw [MappingCylinder.homotopyEquiv_toFun]
          exact ContinuousMap.ext fun b ↦
            (congrArg (segmentToPushout h) (hjs b)).trans (DFunLike.congr_fun hπm (G b))
        have hj := hG₂.comp_continuousMap j.hom
        rw [ContinuousMap.comp_id] at hj
        rw [hsj, ContinuousMap.id_comp]
        exact hj)
    exact ⟨H.toHomotopy⟩

end GraphOfSpaces

open GraphOfSpaces

section Cube

variable {C A B P C' A' B' P' : TopCat.{u}}
  {i : C ⟶ B} {a : C ⟶ A} {j : B ⟶ P} {k : A ⟶ P}
  {i' : C' ⟶ B'} {a' : C' ⟶ A'} {j' : B' ⟶ P'} {k' : A' ⟶ P'}
  {γ : C ⟶ C'} {α : A ⟶ A'} {β : B ⟶ B'} {π : P ⟶ P'}

/-- The maps from the double mapping cylinders to the pushouts are natural in the span. -/
private theorem comp_segmentToPushout (h : IsPushout i a j k) (h' : IsPushout i' a' j' k')
    (si : CommSq i γ β i') (sa : CommSq a γ α a') (sj : CommSq j β π j') (sk : CommSq k α π k') :
    π.hom.comp (segmentToPushout h) =
      (segmentToPushout h').comp (segmentHom sa.hom_comp_eq si.hom_comp_eq).totalMap := by
  refine ContinuousMap.ext fun x ↦ ?_
  induction x using segment_ind with
  | inl x => simpa using ConcreteCategory.congr_hom sk.w x
  | inr x => simpa using ConcreteCategory.congr_hom sj.w x
  | cylinder x =>
    have hx := ConcreteCategory.congr_hom sk.w (a x.1)
    have hx' := ConcreteCategory.congr_hom sa.w x.1
    simp_all

/-- For pushouts along embeddings with the homotopy extension property, the naturality square of the
maps from the double mapping cylinders to the pushouts is homotopy-cartesian. -/
private theorem isHomotopyCartesian_comp_segmentToPushout
    (h : IsPushout i a j k) (h' : IsPushout i' a' j' k')
    (hi : IsEmbedding i) (hi' : IsEmbedding i') (hB : HasHomotopyExtensionProperty (Set.range i))
    (hB' : HasHomotopyExtensionProperty (Set.range i'))
    (si : CommSq i γ β i') (sa : CommSq a γ α a') (sj : CommSq j β π j') (sk : CommSq k α π k') :
    IsHomotopyCartesian (comp_segmentToPushout h h' si sa sj sk) :=
  (isHomotopyCartesian_iff_top_of_bot _ (isWeakHomotopyEquivalence_segmentToPushout h' hi' hB')).2
    (isWeakHomotopyEquivalence_segmentToPushout h hi hB)

/-- **Mather's second cube theorem for pushouts along cofibrations, first inclusion.** Consider a
commutative cube of topological spaces whose top face `h` and bottom face `h'` are pushout squares,
along embeddings `i` and `i'` whose images have the homotopy extension property. If the two vertical
faces over `i'` and `a'` are homotopy-cartesian, then so is the vertical face over the first
inclusion `j'` into the pushout. -/
theorem isHomotopyCartesian_of_isPushout_of_isHomotopyCartesian_left
    (h : IsPushout i a j k) (h' : IsPushout i' a' j' k')
    (hi : IsEmbedding i) (hi' : IsEmbedding i') (hB : HasHomotopyExtensionProperty (Set.range i))
    (hB' : HasHomotopyExtensionProperty (Set.range i'))
    {si : CommSq i γ β i'} {sa : CommSq a γ α a'} (sj : CommSq j β π j') (sk : CommSq k α π k')
    (hsi : si.IsHomotopyCartesian) (hsa : sa.IsHomotopyCartesian) : sj.IsHomotopyCartesian := by
  rw [CommSq.isHomotopyCartesian_iff] at hsi hsa ⊢
  exact ((isHomotopyCartesian_totalMap_segmentHom_segmentInr hsa hsi).paste_horiz
    (isHomotopyCartesian_comp_segmentToPushout h h' hi hi' hB hB' si sa sj sk)).congr_horiz
      (by ext; simp) (by ext; simp) _

/-- **Mather's second cube theorem for pushouts along cofibrations, second inclusion.** Consider a
commutative cube of topological spaces whose top face `h` and bottom face `h'` are pushout squares,
along embeddings `i` and `i'` whose images have the homotopy extension property. If the two vertical
faces over `i'` and `a'` are homotopy-cartesian, then so is the vertical face over the second
inclusion `k'` into the pushout. -/
theorem isHomotopyCartesian_of_isPushout_of_isHomotopyCartesian_right
    (h : IsPushout i a j k) (h' : IsPushout i' a' j' k')
    (hi : IsEmbedding i) (hi' : IsEmbedding i') (hB : HasHomotopyExtensionProperty (Set.range i))
    (hB' : HasHomotopyExtensionProperty (Set.range i'))
    {si : CommSq i γ β i'} {sa : CommSq a γ α a'} (sj : CommSq j β π j') (sk : CommSq k α π k')
    (hsi : si.IsHomotopyCartesian) (hsa : sa.IsHomotopyCartesian) : sk.IsHomotopyCartesian := by
  rw [CommSq.isHomotopyCartesian_iff] at hsi hsa ⊢
  exact ((isHomotopyCartesian_totalMap_segmentHom_segmentInl hsa hsi).paste_horiz
    (isHomotopyCartesian_comp_segmentToPushout h h' hi hi' hB hB' si sa sj sk)).congr_horiz
      (by ext; simp) (by ext; simp) _

end Cube

end TauCeti
