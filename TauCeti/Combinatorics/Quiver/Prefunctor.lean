/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Data.List.Basic

/-!
# Prefunctors on paths, on vertices and on total arrows

When two prefunctors agree on vertices, the endpoints of their images of an arrow need only
be propositionally equal. `Prefunctor.hext` lets us compare those images by heterogeneous
equality without writing endpoint casts. Applied to a composite and the identity, it shows
that a prefunctor that undoes another on vertices and arrows also undoes it on paths.

We also describe how `Prefunctor.mapPath` acts on lengths and vertex lists, and define
`Prefunctor.mapTotal` on the total space of arrows `Quiver.Total` for use in stating continuity
of functors.

## Main results

* `Quiver.Path.vertices_cast`, `Quiver.Path.length_cast`: casting the endpoints of a path does not
  change its vertex list or its length.
* `Quiver.Hom.toPath_heq_iff`: singleton paths preserve and reflect heterogeneous equality of arrows
  with equal endpoints.
* `Prefunctor.hext`: two prefunctors agreeing on vertices and heterogeneously on arrows are
  equal.
* `Prefunctor.mapPath_heq_self`: a prefunctor fixing vertices and arrows fixes every path up to
  heterogeneous equality.
* `Prefunctor.length_mapPath`: pushing a path along a prefunctor preserves its length.
* `Prefunctor.vertices_mapPath`: the vertices of the pushed path are the images of the vertices of
  the original path.
* `Prefunctor.toList_mapPath`: the same for the list of vertices of `Quiver.Path.toList`.
* `Prefunctor.mapPath_injective`: a prefunctor injective on vertices, out of a quiver with at most
  one arrow between two vertices, is injective on paths.
* `Prefunctor.mem_vertices_mapPath_iff`: a prefunctor injective on vertices puts the image of a
  vertex on the pushed path exactly when the vertex lies on the original path.
* `Prefunctor.obj_bijective_of_comp_eq_id`: mutually inverse prefunctors are bijective on vertices.
* `Prefunctor.comp_comp_comp_eq_id`: composing two one-sided inverse pairs of prefunctors gives a
  one-sided inverse pair.
* `Prefunctor.cast_mapPath_eq_of_eq`: equal prefunctors have equal path maps after casting the
  endpoints.
* `Prefunctor.cast_mapPath_mapPath`: a prefunctor that undoes another on vertices and arrows
  undoes it on paths.
* `Prefunctor.map_congr_heq`: a prefunctor preserves heterogeneous equality of arrows with
  equal endpoints.
* `Prefunctor.mapTotal`: the map induced by a prefunctor on total spaces of arrows, with its
  identity and composition laws `Prefunctor.mapTotal_id` and `Prefunctor.mapTotal_comp`.

## References

`TauCeti.PathAlgebra.mapAlgEquiv` uses `Prefunctor.obj_bijective_of_comp_eq_id` to supply the
vertex bijections required by `TauCeti.PathAlgebra.mapAlgHom`. The composition law for
`TauCeti.PathAlgebra.mapAlgEquiv` uses
`Prefunctor.comp_comp_comp_eq_id`. Transport of zigzag relations in
`TauCeti/RepresentationTheory/Quiver/Zigzag/Isomorphism.lean` uses `Prefunctor.length_mapPath`.

`Prefunctor.cast_mapPath_mapPath` gives the inverse laws for path transport along isomorphisms of
bounded networks in `TauCeti/Combinatorics/Network/Isomorphism/Basic.lean`.
-/

public section

/-! ### Path casts and singleton paths -/

section QuiverPath

universe u v

variable {V : Type u} [Quiver.{v} V]

namespace Quiver.Path

/-- Casting the endpoints of a path does not change its vertex list. -/
@[simp]
theorem vertices_cast {s t s' t' : V} (hs : s = s') (ht : t = t')
    (p : Quiver.Path s t) : (p.cast hs ht).vertices = p.vertices := by
  subst hs ht
  rfl

/-- Casting the endpoints of a path does not change its length. -/
@[simp]
theorem length_cast {s t s' t' : V} (hs : s = s') (ht : t = t')
    (p : Quiver.Path s t) : (p.cast hs ht).length = p.length := by
  subst hs ht
  rfl

end Quiver.Path

/-- Singleton paths preserve and reflect heterogeneous equality of arrows with equal endpoints. -/
theorem Quiver.Hom.toPath_heq_iff {a b a' b' : V}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'} :
    f.toPath ≍ g.toPath ↔ f ≍ g := by
  subst ha hb
  simp [Quiver.Hom.toPath]

end QuiverPath

/-! ### Prefunctors on paths and vertices -/

namespace Prefunctor

universe u u' u'' v v' v''

variable {Q : Type u} {R : Type u'} {S : Type u''} [Quiver.{v} Q] [Quiver.{v'} R] [Quiver.{v''} S]

/-- Two prefunctors that agree on vertices and heterogeneously on arrows are equal. -/
theorem hext {φ ψ : Q ⥤q R} (hobj : ∀ a, φ.obj a = ψ.obj a)
    (hmap : ∀ {a b : Q} (f : a ⟶ b), φ.map f ≍ ψ.map f) : φ = ψ := by
  refine Prefunctor.ext hobj fun _ _ f ↦ ?_
  simpa only [← heq_iff_eq, heq_eqRec_iff] using hmap f

/-- A prefunctor fixing objects and arrows fixes every path up to heterogeneous equality. -/
theorem mapPath_heq_self (φ : Q ⥤q Q)
    (hobj : ∀ a, φ.obj a = a) (hmap : ∀ {a b : Q} (f : a ⟶ b), φ.map f ≍ f)
    {a b : Q} (p : Quiver.Path a b) : φ.mapPath p ≍ p := by
  obtain rfl : φ = 𝟭q Q := hext hobj hmap
  exact heq_of_eq (mapPath_id p)

/-- **Pushing a path along a prefunctor preserves its length**: the image path traverses the image
of each arrow of the original, in order. -/
@[simp]
theorem length_mapPath (φ : Q ⥤q R) {a b : Q} (p : Quiver.Path a b) :
    (φ.mapPath p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [ih]

/-- The vertices of a path pushed along a prefunctor are the images of its vertices, in order. -/
@[simp]
theorem vertices_mapPath (φ : Q ⥤q R) {a b : Q} (p : Quiver.Path a b) :
    (φ.mapPath p).vertices = p.vertices.map φ.obj := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [ih]

/-- `Quiver.Path.toList` of a path pushed along a prefunctor is the image of `Quiver.Path.toList`
of the original path. -/
@[simp]
theorem toList_mapPath (φ : Q ⥤q R) {a b : Q} (p : Quiver.Path a b) :
    (φ.mapPath p).toList = p.toList.map φ.obj := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [Quiver.Path.toList, ih]

/-- **A prefunctor injective on vertices is injective on paths** when its source has at most one
arrow between any two vertices: a path is then determined by its vertices. -/
theorem mapPath_injective [∀ a b : Q, Subsingleton (a ⟶ b)] (φ : Q ⥤q R)
    (hφ : Function.Injective φ.obj) {a b : Q} :
    Function.Injective (φ.mapPath : Quiver.Path a b → Quiver.Path (φ.obj a) (φ.obj b)) :=
  fun p q h ↦ Quiver.Path.toList_injective a b <|
    List.map_injective_iff.2 hφ <| by simpa using congrArg Quiver.Path.toList h

/-- For a prefunctor injective on vertices, the image of a vertex lies on the pushed path exactly
when the vertex lies on the original path. -/
theorem mem_vertices_mapPath_iff (φ : Q ⥤q R) (hφ : Function.Injective φ.obj) {a b : Q}
    (p : Quiver.Path a b) {z : Q} : φ.obj z ∈ (φ.mapPath p).vertices ↔ z ∈ p.vertices := by
  rw [vertices_mapPath, List.mem_map_of_injective hφ]

/-- **Mutually inverse prefunctors are bijective on vertices.** -/
theorem obj_bijective_of_comp_eq_id (φ : Q ⥤q R) (ψ : R ⥤q Q)
    (hφψ : φ.comp ψ = 𝟭q Q) (hψφ : ψ.comp φ = 𝟭q R) :
    Function.Bijective φ.obj :=
  Function.bijective_iff_has_inverse.mpr ⟨ψ.obj, congr_obj hφψ, congr_obj hψφ⟩

/-- If `φ` followed by `ψ` and `φ'` followed by `ψ'` are identities, then so is
`φ ⋙q φ'` followed by `ψ' ⋙q ψ`. -/
theorem comp_comp_comp_eq_id (φ : Q ⥤q R) (ψ : R ⥤q Q) (φ' : R ⥤q S)
    (ψ' : S ⥤q R) (hφψ : φ.comp ψ = 𝟭q Q) (hφψ' : φ'.comp ψ' = 𝟭q R) :
    (φ.comp φ').comp (ψ'.comp ψ) = 𝟭q Q := by
  rw [comp_assoc, ← comp_assoc φ' ψ' ψ, hφψ', id_comp, hφψ]

/-- Equal prefunctors map a path equally after casting along the induced endpoint equalities. -/
theorem cast_mapPath_eq_of_eq {φ ψ : Q ⥤q R} (h : φ = ψ)
    {a b : Q} (p : Quiver.Path a b) :
    (φ.mapPath p).cast (congr_obj h a) (congr_obj h b) = ψ.mapPath p := by
  subst ψ
  rfl

/-- **A prefunctor that undoes another on vertices and arrows undoes it on paths**: pushing a path
along `φ` and then `ψ` returns the original path once its endpoints are transported back. -/
theorem cast_mapPath_mapPath (φ : Q ⥤q R) (ψ : R ⥤q Q)
    (hobj : ∀ a, ψ.obj (φ.obj a) = a)
    (hmap : ∀ {a b} (e : a ⟶ b), (ψ.map (φ.map e)).cast (hobj a) (hobj b) = e)
    {a b : Q} (p : Quiver.Path a b) :
    (ψ.mapPath (φ.mapPath p)).cast (hobj a) (hobj b) = p := by
  rw [Quiver.Path.cast_eq_iff_heq, ← mapPath_comp_apply]
  exact (φ ⋙q ψ).mapPath_heq_self hobj
    (fun e ↦ (Quiver.Hom.cast_eq_iff_heq ..).mp (hmap e)) p

/-- A prefunctor maps heterogeneously equal arrows with equal endpoints to heterogeneously equal
arrows. -/
theorem map_congr_heq (φ : Q ⥤q R) {a b a' b' : Q} (ha : a = a') (hb : b = b') {f : a ⟶ b}
    {f' : a' ⟶ b'} (h : f ≍ f') : φ.map f ≍ φ.map f' := by
  subst ha hb
  rw [eq_of_heq h]

/-! ### Total spaces of arrows -/

/-- The map on total spaces of arrows induced by a prefunctor, sending `f : a ⟶ b` to
`φ.map f : φ.obj a ⟶ φ.obj b`. -/
@[expose] def mapTotal (φ : Q ⥤q R) (f : Quiver.Total Q) : Quiver.Total R :=
  ⟨φ.obj f.left, φ.obj f.right, φ.map f.hom⟩

/-- The image of a total arrow given by its components is given by their images. -/
@[simp]
theorem mapTotal_mk (φ : Q ⥤q R) {a b : Q} (f : a ⟶ b) :
    φ.mapTotal ⟨a, b, f⟩ = ⟨φ.obj a, φ.obj b, φ.map f⟩ := (rfl)

/-- The source of the image of a total arrow is the image of its source. -/
@[simp]
theorem mapTotal_left (φ : Q ⥤q R) (f : Quiver.Total Q) :
    (φ.mapTotal f).left = φ.obj f.left := (rfl)

/-- The target of the image of a total arrow is the image of its target. -/
@[simp]
theorem mapTotal_right (φ : Q ⥤q R) (f : Quiver.Total Q) :
    (φ.mapTotal f).right = φ.obj f.right := (rfl)

/-- The arrow underlying the image of a total arrow is the image of its arrow. -/
@[simp]
theorem mapTotal_hom (φ : Q ⥤q R) (f : Quiver.Total Q) :
    (φ.mapTotal f).hom = φ.map f.hom := (rfl)

/-- The identity prefunctor induces the identity on total arrows. -/
@[simp]
theorem mapTotal_id : (𝟭q Q).mapTotal = _root_.id := (rfl)

/-- A composite of prefunctors induces the composite of the maps on total arrows. -/
@[simp]
theorem mapTotal_comp (φ : Q ⥤q R) (ψ : R ⥤q S) :
    (φ ⋙q ψ).mapTotal = ψ.mapTotal ∘ φ.mapTotal := (rfl)

/-- A prefunctor carries a change of path endpoints to the induced change of endpoints. -/
@[simp]
theorem mapPath_cast (φ : Q ⥤q R) {a b a' b' : Q} (ha : a = a') (hb : b = b')
    (p : Quiver.Path a b) :
    φ.mapPath (p.cast ha hb) = (φ.mapPath p).cast (congrArg φ.obj ha) (congrArg φ.obj hb) := by
  subst a' b'
  rfl

end Prefunctor
