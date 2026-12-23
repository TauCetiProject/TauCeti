/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Limits.Cones
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Open

/-!
# Tilde-limits of adic spaces

Limits of adic spaces rarely exist, and Huber's relation `X ∼ lim Xᵢ` replaces them. For a cone
over a diagram of adic spaces it asks that the points of `X` are the compatible families of points
of the `Xᵢ`, as topological spaces, and that `X` has a cover by affinoid opens in whose rings the
functions coming from affinoid opens of the `Xᵢ` are dense.

## Main definitions

* `TauCeti.AdicSpace.pointMap`: the continuous map from the vertex of a cone to the space
  `TauCeti.AdicSpace.compatiblePoints` of compatible families of points.
* `TauCeti.AdicSpace.stageSections`: the elements of the ring of an affinoid open of the vertex
  that come from an affinoid open of some `Xᵢ`.
* `TauCeti.AdicSpace.IsTildeLimit`: the relation `X ∼ lim Xᵢ`.

## Main results

* `TauCeti.AdicSpace.IsTildeLimit.affinoid`: the criterion for an affinoid vertex.
* `TauCeti.AdicSpace.IsTildeLimit.of_iso`: invariance under isomorphisms of cones.
* `TauCeti.AdicSpace.isTildeLimit_of_isIso_π`: a cone over a connected diagram whose projections
  are isomorphisms is a tilde-limit; this contains the constant diagrams.
* `TauCeti.AdicSpace.IsTildeLimit.injective_π_base`: over a connected diagram with injective
  transition maps, the projections of a tilde-limit are injective.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Definition 2.4.2.
* P. Scholze, J. Weinstein, *Moduli of p-divisible groups*, Definition 2.4.1 and
  Proposition 2.4.2.
-/

public section

open CategoryTheory CategoryTheory.Limits Topology

namespace TauCeti.AdicSpace

open Huber PreAdicSpace

universe w' w u

variable {I : Type w} [Category.{w'} I] {F : I ⥤ AdicSpace.{u}}

/-- The compatible families of points of a diagram of adic spaces. With the subspace topology of
the product this is the limit of the underlying topological spaces. -/
def compatiblePoints (F : I ⥤ AdicSpace.{u}) : Set (∀ i, (F.obj i).obj) :=
  {v | ∀ ⦃i j : I⦄ (f : i ⟶ j), (F.map f).hom.base (v i) = v j}

@[simp]
theorem mem_compatiblePoints {v : ∀ i, (F.obj i).obj} :
    v ∈ compatiblePoints F ↔ ∀ ⦃i j : I⦄ (f : i ⟶ j), (F.map f).hom.base (v i) = v j :=
  Iff.rfl

-- Not `@[simp]`: `Functor.const_obj_obj` rewrites the types in the left-hand side.
/-- The projections of a cone are compatible with the transition maps on points. -/
theorem map_base_π_base (c : Cone F) {i j : I} (f : i ⟶ j) (x : c.pt.obj) :
    (F.map f).hom.base ((c.π.app i).hom.base x) = (c.π.app j).hom.base x := by
  rw [← comp_hom_base_apply, c.w]

/-- The continuous map from the points of the vertex of a cone to the compatible families of
points of the diagram. -/
def pointMap (c : Cone F) : C(c.pt.obj, compatiblePoints F) where
  toFun x := ⟨fun i ↦ (c.π.app i).hom.base x, fun _ _ f ↦ map_base_π_base c f x⟩
  continuous_toFun :=
    (continuous_pi fun i ↦ (c.π.app i).hom.base.hom.continuous).subtype_mk _

@[simp]
theorem coe_pointMap_apply (c : Cone F) (x : c.pt.obj) (i : I) :
    (pointMap c x : ∀ i, (F.obj i).obj) i = (c.π.app i).hom.base x :=
  (rfl)

/-- The elements of the ring of an affinoid open `d` of the vertex of a cone that are images of
elements of the ring of an affinoid open `e` of some `F.obj i` through which `d` factors. -/
def stageSections (c : Cone F) (d : CompleteAffinoidOpen c.pt.obj) : Set d.Ring :=
  {a | ∃ (i : I) (e : CompleteAffinoidOpen (F.obj i).obj) (φ : Pair.Hom e.pair d.pair),
    e.pairComap d φ ≫ e.hom = d.hom ≫ (c.π.app i).hom ∧ a ∈ Set.range φ.toRingHom}

theorem mem_stageSections {c : Cone F} {d : CompleteAffinoidOpen c.pt.obj} {a : d.Ring} :
    a ∈ stageSections c d ↔
      ∃ (i : I) (e : CompleteAffinoidOpen (F.obj i).obj) (φ : Pair.Hom e.pair d.pair),
        e.pairComap d φ ≫ e.hom = d.hom ≫ (c.π.app i).hom ∧ a ∈ Set.range φ.toRingHom :=
  Iff.rfl

/-- The image of the ring of an affinoid open of `F.obj i` through which `d` factors consists of
stage sections. -/
theorem range_subset_stageSections {c : Cone F} {d : CompleteAffinoidOpen c.pt.obj} {i : I}
    {e : CompleteAffinoidOpen (F.obj i).obj} {φ : Pair.Hom e.pair d.pair}
    (h : e.pairComap d φ ≫ e.hom = d.hom ≫ (c.π.app i).hom) :
    Set.range φ.toRingHom ⊆ stageSections c d :=
  fun _ ha ↦ ⟨i, e, φ, h, ha⟩

/-- Huber's relation `X ∼ lim Xᵢ` for a cone with vertex `X` over a diagram `F` of adic spaces: the
map from the points of `X` to the compatible families of points is a homeomorphism, and every point
of `X` lies in an affinoid open `Spa(A, A⁺)` in whose ring `A` the images of the rings of the
affinoid opens of the `Xᵢ` through which it factors are dense. Huber's standing assumptions, that
the spaces are quasi-compact and quasi-separated and the transition maps are adic, are not part of
the relation. -/
structure IsTildeLimit (c : Cone F) : Prop where
  /-- The points of the vertex are the compatible families of points of the diagram. -/
  isHomeomorph_pointMap : IsHomeomorph (pointMap c)
  /-- The vertex is covered by affinoid opens with a dense set of stage sections. -/
  exists_dense_stageSections (x : c.pt.obj) : ∃ d : CompleteAffinoidOpen c.pt.obj,
    x ∈ Set.range d.hom.base ∧ Dense (stageSections c d)

/-- **The affinoid criterion for tilde-limits.** Let `A` be an affinoid open of the vertex that
contains all points, and let `B i` be affinoid opens of the `F.obj i` through which `A` factors. If
the point map is a homeomorphism and the images of the rings of the `B i` have dense union in the
ring of `A`, then the cone is a tilde-limit. -/
theorem IsTildeLimit.affinoid {c : Cone F} (hc : IsHomeomorph (pointMap c))
    (A : CompleteAffinoidOpen c.pt.obj) (hA : Function.Surjective A.hom.base)
    (B : ∀ i, CompleteAffinoidOpen (F.obj i).obj) (φ : ∀ i, Pair.Hom (B i).pair A.pair)
    (hφ : ∀ i, (B i).pairComap A (φ i) ≫ (B i).hom = A.hom ≫ (c.π.app i).hom)
    (hd : Dense (⋃ i, Set.range (φ i).toRingHom)) : IsTildeLimit c where
  isHomeomorph_pointMap := hc
  exists_dense_stageSections x :=
    ⟨A, hA x, hd.mono (Set.iUnion_subset fun i ↦ range_subset_stageSections (hφ i))⟩

namespace IsTildeLimit

variable {c : Cone F}

/-- Two points of a tilde-limit with the same projections are equal. -/
theorem point_ext (hc : IsTildeLimit c) {x y : c.pt.obj}
    (h : ∀ i, (c.π.app i).hom.base x = (c.π.app i).hom.base y) : x = y :=
  hc.isHomeomorph_pointMap.injective (Subtype.ext (funext h))

/-- Every compatible family of points comes from exactly one point of a tilde-limit. -/
theorem existsUnique_point (hc : IsTildeLimit c) {v : ∀ i, (F.obj i).obj}
    (hv : v ∈ compatiblePoints F) : ∃! x : c.pt.obj, ∀ i, (c.π.app i).hom.base x = v i := by
  obtain ⟨x, hx⟩ := hc.isHomeomorph_pointMap.surjective ⟨v, hv⟩
  have hx' (i : I) : (c.π.app i).hom.base x = v i := by rw [← coe_pointMap_apply, hx]
  exact ⟨x, hx', fun y hy ↦ hc.point_ext fun i ↦ (hy i).trans (hx' i).symm⟩

/-- Over a connected diagram with injective transition maps, for example a constant one, the
projections of a tilde-limit are injective. -/
theorem injective_π_base [IsConnected I] (hc : IsTildeLimit c)
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Function.Injective (F.map f).hom.base) (i : I) :
    Function.Injective (c.π.app i).hom.base := fun x y hxy ↦
  hc.point_ext fun j ↦ induct_on_objects
    {j | (c.π.app j).hom.base x = (c.π.app j).hom.base y} hxy
    (fun {j k} f ↦ by
      simp only [Set.mem_ofPred_eq]
      rw [← map_base_π_base c f x, ← map_base_π_base c f y, (hF f).eq_iff]) j

/-- Tilde-limits are invariant under isomorphisms of cones. -/
theorem of_iso (hc : IsTildeLimit c) {c' : Cone F} (e : c ≅ c') : IsTildeLimit c' := by
  have hpt (f : c' ⟶ c) (x : c'.pt.obj) : pointMap c (f.hom.hom.base x) = pointMap c' x := by
    ext i
    rw [coe_pointMap_apply, coe_pointMap_apply, ← comp_hom_base_apply, f.w]
  have : IsIso e.hom.hom := (Cone.forget F).map_isIso e.hom
  have : IsIso e.inv.hom := (Cone.forget F).map_isIso e.inv
  have : IsIso e.hom.hom.hom := (ObjectProperty.ι PreAdicSpace.isAdic).map_isIso e.hom.hom
  refine ⟨?_, fun x ↦ ?_⟩
  · have h := hc.isHomeomorph_pointMap.comp (isHomeomorph_hom_base_of_isIso e.inv.hom)
    rwa [show pointMap c ∘ e.inv.hom.hom.base = pointMap c' from funext (hpt e.inv)] at h
  · obtain ⟨y, rfl⟩ := (isHomeomorph_hom_base_of_isIso e.hom.hom).surjective x
    obtain ⟨d, ⟨z, rfl⟩, hd⟩ := hc.exists_dense_stageSections y
    refine ⟨d.comp e.hom.hom.hom, ⟨z, PreAdicSpace.comp_base_apply _ _ z⟩, hd.mono ?_⟩
    rintro a ⟨i, b, φ, h, ha⟩
    refine ⟨i, b, φ, h.trans ?_, ha⟩
    rw [CompleteAffinoidOpen.comp_hom, Category.assoc,
      ← ObjectProperty.FullSubcategory.comp_hom, e.hom.w]

end IsTildeLimit

/-- Isomorphic cones are tilde-limits at the same time. -/
theorem isTildeLimit_congr {c c' : Cone F} (e : c ≅ c') : IsTildeLimit c ↔ IsTildeLimit c' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- A cone over a connected diagram whose projections are isomorphisms is a tilde-limit. -/
theorem isTildeLimit_of_isIso_π [IsConnected I] (c : Cone F) [∀ i, IsIso (c.π.app i)] :
    IsTildeLimit c := by
  have hπ (i : I) := isHomeomorph_hom_base_of_isIso (c.π.app i)
  let i₀ : I := Classical.arbitrary I
  refine ⟨isHomeomorph_iff_isEmbedding_surjective.mpr ⟨⟨?_, ?_⟩, ?_⟩, fun x ↦ ?_⟩
  · exact .of_comp (pointMap c).continuous
      ((continuous_apply i₀).comp continuous_subtypeVal) (hπ i₀).isInducing
  · exact fun x y h ↦ (hπ i₀).injective (congrFun (congrArg Subtype.val h) i₀)
  · rintro ⟨v, hv⟩
    obtain ⟨x, hx⟩ := (hπ i₀).surjective (v i₀)
    refine ⟨x, Subtype.ext (funext fun j ↦ ?_)⟩
    refine induct_on_objects {j | (c.π.app j).hom.base x = v j} hx (fun {j k} f ↦ ?_) j
    have hf : Function.Injective (F.map f).hom.base := by
      have : IsIso (F.map f) := IsIso.of_isIso_fac_left (c.w f)
      exact (isHomeomorph_hom_base_of_isIso (F.map f)).injective
    simp only [Set.mem_ofPred_eq]
    rw [← map_base_π_base c f x, ← hv f, hf.eq_iff]
  · obtain ⟨d, hd⟩ := CompleteAffinoidOpen.exists_mem_range_hom_base c.pt.property x
    have : IsIso (c.π.app i₀).hom :=
      (ObjectProperty.ι PreAdicSpace.isAdic).map_isIso (c.π.app i₀)
    refine ⟨d, hd, dense_univ.mono fun a _ ↦ ?_⟩
    refine range_subset_stageSections (i := i₀) (e := d.comp (c.π.app i₀).hom)
      (φ := Pair.Hom.id d.pair) ?_ ⟨a, by simp⟩
    rw [CompleteAffinoidOpen.comp_hom, CompleteAffinoidOpen.pairComap,
      ValuationSpectrum.presentationLimitPreAdicSpacePairComap_id, Category.id_comp]

/-- An adic space is the tilde-limit of the constant diagram on it. -/
example [IsConnected I] (X : AdicSpace.{u}) :
    IsTildeLimit (F := (Functor.const I).obj X) { pt := X, π := 𝟙 _ } :=
  let c : Cone ((Functor.const I).obj X) := { pt := X, π := 𝟙 _ }
  have (i : I) : IsIso (c.π.app i) := inferInstanceAs (IsIso (𝟙 X))
  isTildeLimit_of_isIso_π c

end TauCeti.AdicSpace
