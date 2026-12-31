/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Connected
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Affinoid.Complete.Open
public import TauCeti.CategoryTheory.Limits.Types.Sections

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
* `TauCeti.AdicSpace.IsTildeLimit.of_whisker`: a tilde-limit can be detected on a subsystem
  with a morphism to each index.
* `TauCeti.AdicSpace.IsTildeLimit.of_iso`: invariance under isomorphisms of cones.
* `TauCeti.AdicSpace.isTildeLimit_of_isIso_π`: a cone over a connected diagram whose projections
  are isomorphisms is a tilde-limit; this contains the constant diagrams.
* `TauCeti.AdicSpace.isHomeomorph_pointMap_of_subsingleton`: for a one-point vertex over a diagram
  of spaces with at most one point, such as adic spectra of fields, the point map is a
  homeomorphism.
* `TauCeti.AdicSpace.injective_eval_compatiblePoints`: over a preconnected diagram with injective
  transition maps, a compatible family is determined by its value at one index.
* `TauCeti.AdicSpace.IsTildeLimit.injective_π_base`: over a preconnected diagram with injective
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

/-- The compatible families of points of a diagram of adic spaces, that is the sections of the
diagram of underlying sets. With the subspace topology of the product this is the limit of the
underlying topological spaces. -/
abbrev compatiblePoints (F : I ⥤ AdicSpace.{u}) : Set (∀ i, (F.obj i).obj) :=
  (F ⋙ ObjectProperty.ι PreAdicSpace.isAdic ⋙ forgetToTop ⋙ forget TopCat).sections

/-- A family of points is compatible if and only if the transition maps of the diagram respect
it. -/
@[simp]
theorem mem_compatiblePoints {v : ∀ i, (F.obj i).obj} :
    v ∈ compatiblePoints F ↔ ∀ ⦃i j : I⦄ (f : i ⟶ j), (F.map f).hom.base (v i) = v j :=
  Iff.rfl

/-- The continuous map from the points of the vertex of a cone to the compatible families of
points of the diagram. -/
def pointMap (c : Cone F) : C(c.pt.obj, compatiblePoints F) where
  toFun := Types.sectionOfCone
    ((ObjectProperty.ι PreAdicSpace.isAdic ⋙ forgetToTop ⋙ forget TopCat).mapCone c)
  continuous_toFun :=
    continuous_induced_rng.2 (continuous_pi fun i ↦ (c.π.app i).hom.base.hom.continuous)

@[simp]
theorem coe_pointMap_apply (c : Cone F) (x : c.pt.obj) (i : I) :
    (pointMap c x : ∀ i, (F.obj i).obj) i = (c.π.app i).hom.base x :=
  (rfl)

/-- The point maps of two cones are compatible with each morphism of cones. -/
@[simp]
theorem pointMap_hom_base {c c' : Cone F} (f : c' ⟶ c) (x : c'.pt.obj) :
    pointMap c (f.hom.hom.base x) = pointMap c' x := by
  ext i
  rw [coe_pointMap_apply, coe_pointMap_apply, ← comp_hom_base_apply, f.w]

/-- Over a preconnected diagram with injective transition maps, a compatible family of points is
determined by its value at one index. -/
theorem injective_eval_compatiblePoints [IsPreconnected I]
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Function.Injective (F.map f).hom.base) (i : I) :
    Function.Injective fun v : compatiblePoints F ↦ v.val i :=
  -- The underlying-set functor sends `F.map f` to `(F.map f).hom.base` by definition.
  (F ⋙ ObjectProperty.ι PreAdicSpace.isAdic ⋙ forgetToTop ⋙
    forget TopCat).eval_section_injective_of_isPreconnected hF i

/-- If the vertex of a cone has exactly one point and every space of the diagram has at most one
point, as for adic spectra of complete fields of rank one, then the point map is a
homeomorphism. -/
theorem isHomeomorph_pointMap_of_subsingleton (c : Cone F) [Subsingleton c.pt.obj]
    [Nonempty c.pt.obj] (hF : ∀ i, Subsingleton (F.obj i).obj) : IsHomeomorph (pointMap c) := by
  have : Subsingleton (compatiblePoints F) :=
    ⟨fun v w ↦ Subtype.ext (funext fun i ↦ (hF i).elim _ _)⟩
  let x : c.pt.obj := Classical.arbitrary _
  have := uniqueOfSubsingleton x
  have := uniqueOfSubsingleton (pointMap c x)
  convert (Homeomorph.homeomorphOfUnique c.pt.obj (compatiblePoints F)).isHomeomorph

/-- The elements of the ring of an affinoid open `d` of the vertex of a cone that are images of
elements of the ring of an affinoid open `e` of some `F.obj i` through which `d` factors. -/
def stageSections (c : Cone F) (d : CompleteAffinoidOpen c.pt.obj) : Set d.Ring :=
  {a | ∃ (i : I) (e : CompleteAffinoidOpen (F.obj i).obj) (φ : Pair.Hom e.pair d.pair),
    e.pairComap d φ ≫ e.hom = d.hom ≫ (c.π.app i).hom ∧ a ∈ Set.range φ.toRingHom}

@[simp]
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

/-- The stage sections of an affinoid open do not change under a morphism of cones whose map on
vertices is an open immersion. -/
@[simp]
theorem stageSections_comp {c c' : Cone F} (f : c' ⟶ c) [IsOpenImmersion f.hom.hom]
    (d : CompleteAffinoidOpen c'.pt.obj) :
    stageSections c (d.comp f.hom.hom) = stageSections c' d := by
  ext a
  refine exists_congr fun i ↦ exists_congr fun e ↦ exists_congr fun φ ↦ and_congr_left fun _ ↦ ?_
  rw [CompleteAffinoidOpen.comp_hom, Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, f.w]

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

/-- Restricting the index category of a cone can only remove stage sections. -/
theorem _root_.CategoryTheory.Limits.Cone.stageSections_whisker_subset
    {J : Type*} [Category* J] (c : Cone F) (G : J ⥤ I)
    (d : CompleteAffinoidOpen c.pt.obj) : stageSections (c.whisker G) d ⊆ stageSections c d := by
  rintro a ⟨j, e, φ, h, ha⟩
  exact ⟨G.obj j, e, φ, h, ha⟩

/-- A cone is a tilde-limit if its restriction is one and each index receives a morphism
from an index in the subsystem. In particular this applies to any initial functor. -/
theorem IsTildeLimit.of_whisker {J : Type*} [Category* J] {c : Cone F} {G : J ⥤ I}
    (hc : IsTildeLimit (c.whisker G)) (hG : ∀ i, ∃ j, Nonempty (G.obj j ⟶ i)) :
    IsTildeLimit c where
  isHomeomorph_pointMap := by
    let P := F ⋙ ObjectProperty.ι PreAdicSpace.isAdic ⋙ forgetToTop ⋙ forget TopCat
    -- Functor composition is definitionally associative here. On the underlying families
    -- r is precomposition with G.obj, as used for continuity and pointwise evaluation.
    let r : compatiblePoints F → compatiblePoints (G ⋙ F) := G.sectionsPrecomp (P := P)
    have hr : Continuous r := continuous_induced_rng.2 <|
      (Pi.continuous_precomp' (A := fun i ↦ (F.obj i).obj) G.obj).comp continuous_subtypeVal
    have hinj : Function.Injective r := G.sectionsPrecomp_injective P hG
    have hf : ⇑(pointMap (c.whisker G)) = r ∘ pointMap c := by
      funext x
      apply Subtype.ext
      funext j
      exact (coe_pointMap_apply (c.whisker G) x j).trans <|
        (coe_pointMap_apply c x (G.obj j)).symm.trans <|
          (Functor.sectionsPrecomp_coe (P := P) G (pointMap c x) j).symm
    have h := hc.isHomeomorph_pointMap
    rw [hf] at h
    exact isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨.of_comp (pointMap c).continuous hr h.isEmbedding, h.surjective.of_comp_left hinj⟩
  exists_dense_stageSections x := by
    obtain ⟨d, hx, hd⟩ := hc.exists_dense_stageSections x
    exact ⟨d, hx, hd.mono (c.stageSections_whisker_subset G d)⟩

namespace IsTildeLimit

variable {c : Cone F}

/-- Two points of a tilde-limit with the same projections are equal. -/
theorem point_ext (hc : IsTildeLimit c) {x y : c.pt.obj}
    (h : ∀ i, (c.π.app i).hom.base x = (c.π.app i).hom.base y) : x = y :=
  hc.isHomeomorph_pointMap.injective (Subtype.ext (funext h))

/-- Every compatible family of points comes from exactly one point of a tilde-limit. -/
theorem existsUnique_point (hc : IsTildeLimit c) {v : ∀ i, (F.obj i).obj}
    (hv : v ∈ compatiblePoints F) : ∃! x : c.pt.obj, ∀ i, (c.π.app i).hom.base x = v i := by
  simpa only [Subtype.ext_iff, funext_iff, coe_pointMap_apply] using
    hc.isHomeomorph_pointMap.bijective.existsUnique ⟨v, hv⟩

/-- Over a preconnected diagram with injective transition maps, for example a constant one, the
projections of a tilde-limit are injective. -/
theorem injective_π_base [IsPreconnected I] (hc : IsTildeLimit c)
    (hF : ∀ ⦃i j : I⦄ (f : i ⟶ j), Function.Injective (F.map f).hom.base) (i : I) :
    Function.Injective (c.π.app i).hom.base := by
  simpa only [Function.comp_def, coe_pointMap_apply] using
    (injective_eval_compatiblePoints hF i).comp hc.isHomeomorph_pointMap.injective

/-- Tilde-limits are invariant under isomorphisms of cones. -/
theorem of_iso (hc : IsTildeLimit c) {c' : Cone F} (e : c ≅ c') : IsTildeLimit c' := by
  refine ⟨?_, fun x ↦ ?_⟩
  · simpa only [Function.comp_def, pointMap_hom_base] using
      hc.isHomeomorph_pointMap.comp (isHomeomorph_hom_base_of_isIso e.inv.hom)
  · obtain ⟨y, rfl⟩ := (isHomeomorph_hom_base_of_isIso e.hom.hom).surjective x
    obtain ⟨d, ⟨z, rfl⟩, hd⟩ := hc.exists_dense_stageSections y
    exact ⟨d.comp e.hom.hom.hom, ⟨z, PreAdicSpace.comp_base_apply _ _ z⟩,
      (stageSections_comp e.hom d).symm ▸ hd⟩

end IsTildeLimit

/-- Isomorphic cones are tilde-limits at the same time. -/
theorem isTildeLimit_congr {c c' : Cone F} (e : c ≅ c') : IsTildeLimit c ↔ IsTildeLimit c' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- A cone over a connected diagram whose projections are isomorphisms is a tilde-limit. -/
theorem isTildeLimit_of_isIso_π [IsConnected I] (c : Cone F) [∀ i, IsIso (c.π.app i)] :
    IsTildeLimit c := by
  have hπ (i : I) := isHomeomorph_hom_base_of_isIso (c.π.app i)
  let i₀ : I := Classical.arbitrary I
  have hF ⦃i j : I⦄ (f : i ⟶ j) : Function.Injective (F.map f).hom.base :=
    have : IsIso (F.map f) := IsIso.of_isIso_fac_left (c.w f)
    (isHomeomorph_hom_base_of_isIso (F.map f)).injective
  refine ⟨isHomeomorph_iff_isEmbedding_surjective.mpr ⟨?_, ?_⟩, fun x ↦ ?_⟩
  · refine .of_comp (pointMap c).continuous
      ((continuous_apply i₀).comp continuous_subtypeVal) ?_
    simpa only [Function.comp_def, coe_pointMap_apply] using (hπ i₀).isEmbedding
  · refine Function.Surjective.of_comp_left (g := pointMap c) ?_
      (injective_eval_compatiblePoints hF i₀)
    simpa only [Function.comp_def, coe_pointMap_apply] using (hπ i₀).surjective
  · obtain ⟨d, hd⟩ := CompleteAffinoidOpen.exists_mem_range_hom_base
      c.pt.property.isLocallyAffinoid c.pt.property.isSheafy x
    refine ⟨d, hd, dense_univ.mono fun a _ ↦ ?_⟩
    exact range_subset_stageSections (i := i₀) (e := d.comp (c.π.app i₀).hom)
      (φ := Pair.Hom.id d.pair) (by simp) ⟨a, by simp⟩

/-- An adic space is the tilde-limit of the constant diagram on it that is indexed by a connected
category. -/
example [IsConnected I] (X : AdicSpace.{u}) : IsTildeLimit (constCone I X) :=
  have (i : I) : IsIso ((constCone I X).π.app i) := inferInstanceAs (IsIso (𝟙 X))
  isTildeLimit_of_isIso_π _

end TauCeti.AdicSpace
