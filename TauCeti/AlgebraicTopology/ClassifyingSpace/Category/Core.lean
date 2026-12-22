/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.PiZero
public import TauCeti.CategoryTheory.Groupoid.ConnectedComponents
public import TauCeti.CategoryTheory.Monoidal.Core

/-!
# Path components of the classifying space of the core

The path components of the classifying space `B(Core C)` of the core of a category `C`, the
groupoid of objects of `C` and isomorphisms between them, are the isomorphism classes of objects
of `C` (`TauCeti.CategoryTheory.classifyingSpace.zerothHomotopyCoreEquiv`): the path component of
the vertex `[X]` corresponds to the class of `X`. The identification composes three others: path
components of a classifying space are connected components of the category
(`TauCeti.CategoryTheory.classifyingSpace.zerothHomotopyEquiv`), connected components of a
groupoid are its isomorphism classes (`CategoryTheory.connectedComponentsEquivSkeleton`), and
isomorphism classes of `Core C` are those of `C` (`CategoryTheory.Core.skeletonEquiv`).

The identification is natural in functors `F : C ⥤ D`, acting on `B(Core C)` through `B(F.core)`
and on isomorphism classes through `F.mapSkeleton`. For a monoidal category `C` it carries the
tensor product of vertices to the product in the monoid `Skeleton C` of isomorphism classes, and
the unit vertex to `1`; for a strong monoidal functor `F` the induced map on classes is the monoid
homomorphism `CategoryTheory.Skeleton.monoidHom F`. This is the identification of `π₀ B(Core S)`
with the monoid of isomorphism classes of a symmetric monoidal category `S` that underlies its
group completion.

Retaining the non-invertible arrows changes the answer: for a category with an initial object,
such as finite sets and all maps, the classifying space is contractible and so has a single
path component, while the core has one component per isomorphism class.

## References

* C. A. Weibel, *The K-book: An introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Chapter IV, Definition 4.1 and Examples 4.1.1.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti.CategoryTheory.classifyingSpace

variable (C : Type u) [Category.{v} C]

/-- The path components of the classifying space of the core of `C` are the isomorphism classes of
objects of `C`: the path component of the vertex `[X]` corresponds to the class of `X`. -/
noncomputable def zerothHomotopyCoreEquiv :
    ZerothHomotopy (classifyingSpace (Core C)) ≃ Skeleton C :=
  (zerothHomotopyEquiv (Core C)).trans
    ((connectedComponentsEquivSkeleton (Core C)).trans Core.skeletonEquiv)

variable {C}

/-- The path component of the vertex `[X]` corresponds to the isomorphism class of `X`. -/
@[simp]
lemma zerothHomotopyCoreEquiv_mk_vertex (X : Core C) :
    zerothHomotopyCoreEquiv C (.mk (vertex X)) = toSkeleton X.of := by
  simp [zerothHomotopyCoreEquiv]

/-- The isomorphism class of `X` corresponds to the path component of the vertex `[X]`. -/
@[simp]
lemma zerothHomotopyCoreEquiv_symm_toSkeleton (X : C) :
    (zerothHomotopyCoreEquiv C).symm (toSkeleton X) = .mk (vertex (⟨X⟩ : Core C)) :=
  (Equiv.symm_apply_eq _).2 (zerothHomotopyCoreEquiv_mk_vertex _).symm

/-- The vertices `[X]` and `[Y]` of the classifying space of the core are joined by a path exactly
when `X` and `Y` are isomorphic. -/
theorem joined_vertex_core_iff {X Y : Core C} :
    Joined (vertex X) (vertex Y) ↔ Nonempty (X.of ≅ Y.of) := by
  rw [← toSkeleton_eq_toSkeleton_iff, ← zerothHomotopyCoreEquiv_mk_vertex,
    ← zerothHomotopyCoreEquiv_mk_vertex, (zerothHomotopyCoreEquiv C).apply_eq_iff_eq]
  exact ⟨fun ⟨γ⟩ ↦ ZerothHomotopy.sound γ, Quotient.exact⟩

/-- The identification of path components with isomorphism classes is natural: the path component
of the image of a point under `B(F.core)` corresponds to the image under `F.mapSkeleton` of the
class of the point. -/
theorem zerothHomotopyCoreEquiv_mk_classifyingSpaceMap {D : Type u} [Category.{v} D] (F : C ⥤ D)
    (p : classifyingSpace (Core C)) :
    zerothHomotopyCoreEquiv D (.mk (F.core.classifyingSpaceMap p)) =
      F.mapSkeleton.obj (zerothHomotopyCoreEquiv C (.mk p)) := by
  obtain ⟨X, ⟨γ⟩⟩ := exists_joined_vertex p
  rw [← ZerothHomotopy.sound γ,
    ← ZerothHomotopy.sound (γ.map F.core.classifyingSpaceMap.hom.continuous),
    F.core.classifyingSpaceMap_vertex]
  simp [Functor.mapSkeleton_obj_toSkeleton]

section Monoidal

variable [MonoidalCategory C]

/-- The path component of the vertex `[X ⊗ Y]` corresponds to the product of the isomorphism
classes of `X` and `Y`. -/
lemma zerothHomotopyCoreEquiv_mk_vertex_tensorObj (X Y : Core C) :
    zerothHomotopyCoreEquiv C (.mk (vertex (X ⊗ Y))) =
      zerothHomotopyCoreEquiv C (.mk (vertex X)) * zerothHomotopyCoreEquiv C (.mk (vertex Y)) := by
  simp [Skeleton.toSkeleton_tensorObj]

/-- The path component of the unit vertex `[𝟙_ C]` corresponds to `1`. -/
lemma zerothHomotopyCoreEquiv_mk_vertex_tensorUnit :
    zerothHomotopyCoreEquiv C (.mk (vertex (𝟙_ (Core C)))) = 1 := by
  simp [Skeleton.one_eq]

/-- For a strong monoidal functor `F`, the identification of path components with isomorphism
classes carries `B(F.core)` to the monoid homomorphism `Skeleton.monoidHom F` of isomorphism
classes. -/
theorem zerothHomotopyCoreEquiv_mk_classifyingSpaceMap_eq_monoidHom {D : Type u}
    [Category.{v} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    (p : classifyingSpace (Core C)) :
    zerothHomotopyCoreEquiv D (.mk (F.core.classifyingSpaceMap p)) =
      Skeleton.monoidHom F (zerothHomotopyCoreEquiv C (.mk p)) := by
  rw [zerothHomotopyCoreEquiv_mk_classifyingSpaceMap,
    ← toSkeleton_fromSkeleton_obj (zerothHomotopyCoreEquiv C (.mk p)),
    Functor.mapSkeleton_obj_toSkeleton, Skeleton.monoidHom_toSkeleton]

end Monoidal

end TauCeti.CategoryTheory.classifyingSpace
