/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Category.Homotopy
public import TauCeti.Topology.Homotopy.HomotopyGroup.BasepointChange
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Homotopy groups of classifying spaces

The classifying space `BF` of a functor `F : C ⥤ D` sends the vertex of an object `c` to the vertex
of `F c`. A morphism `f : F c ⟶ d` then compares base points: the homomorphism
`F.classifyingSpaceHomotopyGroupHom f` from the homotopy groups of `BC` at the vertex of `c` to
those of `BD` at the vertex of `d` is the map induced by `BF`, followed by base-point change along
the edge of `f`.

These homomorphisms are functorial in the pair `(F, f)`. The identity functor with an identity
morphism induces the identity, and the pairs `(F, f)` and `(G, g)` compose to
`(F ⋙ G, G.map f ≫ g)`. A natural transformation `η : F ⟶ F'` identifies the pairs
`(F, η.app c ≫ f)` and `(F', f)`, because the homotopy from `BF` to `BF'` that `η` induces moves the
vertex of `c` along the edge of `η.app c`.

## Main definitions

* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom`: the homomorphism of homotopy groups
  of classifying spaces induced by a functor and a morphism out of the image of the base point.

## Main results

* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_id`: the identity functor with an
  identity morphism induces the identity.
* `CategoryTheory.Functor.classifyingSpaceHomotopyGroupHom_comp`: composite pairs induce composite
  homomorphisms.
* `CategoryTheory.NatTrans.classifyingSpaceHomotopyGroupHom_app_comp`: a natural transformation
  `η : F ⟶ F'` identifies the homomorphisms of `(F, η.app c ≫ f)` and `(F', f)`.
-/

public section

universe v u

namespace CategoryTheory.Functor

open TauCeti TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

/-- **The homomorphism of homotopy groups of a functor and a morphism.** For a functor
`F : C ⥤ D` and a morphism `f : F c ⟶ d`, the homomorphism from the homotopy groups of `BC` at the
vertex of `c` to those of `BD` at the vertex of `d`: the map induced by `BF`, which sends the vertex
of `c` to the vertex of `F c`, followed by base-point change along the edge of `f`. -/
noncomputable def classifyingSpaceHomotopyGroupHom (F : C ⥤ D) {c : C} {d : D} (f : F.obj c ⟶ d) :
    HomotopyGroup N (classifyingSpace C) (vertex c) →*
      HomotopyGroup N (classifyingSpace D) (vertex d) :=
  (homotopyGroupMulEquivOfPath (edge f)).toMonoidHom.comp
    (HomotopyGroup.mapHom F.classifyingSpaceMap.hom (F.classifyingSpaceMap_vertex c))

/-- `F.classifyingSpaceHomotopyGroupHom f` applies the map induced by `BF` and then transports
along the edge of `f`. -/
theorem classifyingSpaceHomotopyGroupHom_apply (F : C ⥤ D) {c : C} {d : D} (f : F.obj c ⟶ d)
    (a : HomotopyGroup N (classifyingSpace C) (vertex c)) :
    F.classifyingSpaceHomotopyGroupHom f a = homotopyGroupTransport (edge f)
      (HomotopyGroup.map F.classifyingSpaceMap.hom (F.classifyingSpaceMap_vertex c) a) := by
  rw [classifyingSpaceHomotopyGroupHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    homotopyGroupMulEquivOfPath_apply, HomotopyGroup.mapHom_apply]

/-- The identity functor with an identity morphism induces the identity. -/
@[simp]
theorem classifyingSpaceHomotopyGroupHom_id (c : C) :
    (𝟭 C).classifyingSpaceHomotopyGroupHom (N := N) (𝟙 c) = MonoidHom.id _ := by
  refine MonoidHom.ext fun a => ?_
  rw [classifyingSpaceHomotopyGroupHom_apply, MonoidHom.id_apply]
  dsimp only [Functor.id_obj]
  rw [edge_id, homotopyGroupTransport_refl, id_eq]
  exact (HomotopyGroup.map_congr (by rw [Functor.classifyingSpaceMap_id, TopCat.hom_id]) _ rfl
    a).trans (HomotopyGroup.map_id_apply a)

/-- **Composition.** The homomorphism of the composite pair `(F ⋙ G, G.map f ≫ g)` is the
composite of the homomorphisms of `(F, f)` and of `(G, g)`. -/
theorem classifyingSpaceHomotopyGroupHom_comp (F : C ⥤ D) (G : D ⥤ E) {c : C} {d : D}
    {e : E} (f : F.obj c ⟶ d) (g : G.obj d ⟶ e) :
    (F ⋙ G).classifyingSpaceHomotopyGroupHom (N := N) (G.map f ≫ g) =
      (G.classifyingSpaceHomotopyGroupHom g).comp (F.classifyingSpaceHomotopyGroupHom f) := by
  refine MonoidHom.ext fun a => ?_
  rw [MonoidHom.comp_apply, classifyingSpaceHomotopyGroupHom_apply,
    classifyingSpaceHomotopyGroupHom_apply, classifyingSpaceHomotopyGroupHom_apply,
    ← homotopyGroupTransport_congr (edge_trans_homotopic (G.map f) g),
    homotopyGroupTransport_trans, Function.comp_apply,
    -- `BG` carries the edge of `f` to the edge of `G.map f`, read from the image of `F c`.
    map_homotopyGroupTransport_of_homotopic G.classifyingSpaceMap.hom (edge f)
      (G.classifyingSpaceMap_vertex d)
      (P := (edge (G.map f)).cast (G.classifyingSpaceMap_vertex (F.obj c)) rfl)
      (by rw [map_edge]; exact .refl _), HomotopyGroup.map_comp_apply,
    homotopyGroupTransport_cast_map (f₁ := (F ⋙ G).classifyingSpaceMap.hom)
      (by rw [Functor.classifyingSpaceMap_comp, TopCat.hom_comp])
      ((F ⋙ G).classifyingSpaceMap_vertex c)]

end CategoryTheory.Functor

namespace CategoryTheory.NatTrans

open TauCeti TauCeti.CategoryTheory TauCeti.CategoryTheory.classifyingSpace

variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]

/-- **Naturality.** A natural transformation `η : F ⟶ F'` identifies the homomorphisms of the
pairs `(F, η.app c ≫ f)` and `(F', f)`: the homotopy from `BF` to `BF'` induced by `η` moves the
vertex of `c` along the edge of `η.app c`. -/
theorem classifyingSpaceHomotopyGroupHom_app_comp {F F' : C ⥤ D} (η : F ⟶ F') {c : C} {d : D}
    (f : F'.obj c ⟶ d) :
    F.classifyingSpaceHomotopyGroupHom (N := N) (η.app c ≫ f) =
      F'.classifyingSpaceHomotopyGroupHom f := by
  refine MonoidHom.ext fun a => ?_
  have hη : (η.classifyingSpaceHomotopy.evalAt (vertex c)).cast
      (F.classifyingSpaceMap_vertex c).symm (F'.classifyingSpaceMap_vertex c).symm =
        edge (η.app c) :=
    Path.ext <| funext fun t => η.classifyingSpaceHomotopy_apply_vertex t c
  rw [Functor.classifyingSpaceHomotopyGroupHom_apply,
    Functor.classifyingSpaceHomotopyGroupHom_apply,
    ← homotopyGroupTransport_map η.classifyingSpaceHomotopy (F.classifyingSpaceMap_vertex c)
      (F'.classifyingSpaceMap_vertex c) a, hη,
    ← homotopyGroupTransport_congr (edge_trans_homotopic (η.app c) f),
    homotopyGroupTransport_trans, Function.comp_apply]

end CategoryTheory.NatTrans
