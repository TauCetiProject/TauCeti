/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Coordinates

/-!
# Infinitesimal points of a group scheme and their coordinates

Let `G` be a group scheme over `S`, `ψ : C ⟶ C'` a ring homomorphism and `t` a `C`-valued point of
`S`. A `C`-valued point of `G` over `t` is *infinitesimal for `ψ`* if its image in the group of
`C'`-valued points is the unit; these points form a subgroup. For regular functions `z i` on an
open `U` of `G`, the *coordinates relative to the unit* of a point `y` are the differences
`z i (y) - z i (1)` of the values of the `z i` at `y` and at the unit point.

When `ψ` is surjective with kernel of square zero, the `z i` are étale coordinates on `U` and the
unit point lies in `U`, the coordinates relative to the unit identify the infinitesimal points with
the vectors with entries in the kernel of `ψ`: this is the first step towards the Lie algebra of
`G` read on points with values in square-zero extensions.

## Main definitions

* `TauCeti.GroupScheme.infinitesimalPoints`: the subgroup of the `C`-valued points of `G` over `t`
  whose image under `ψ : C ⟶ C'` is the unit.
* `TauCeti.GroupScheme.unitCoordinates`: the coordinates `z i (y) - z i (1)` of a point `y`
  relative to the unit point.

## Main results

* `TauCeti.GroupScheme.comp_mem_infinitesimalPoints`,
  `TauCeti.GroupScheme.unitCoordinates_comp`: infinitesimal points and their coordinates
  relative to the unit are compatible with change of rings.
* `TauCeti.GroupScheme.infinitesimalPoints_le_comap`: a homomorphism of group schemes maps
  infinitesimal points to infinitesimal points.
* `TauCeti.GroupScheme.unitCoordinates_mem_ker`: the coordinates relative to the unit of an
  infinitesimal point lie in the kernel of `ψ`, when the point and the unit point lie in the domain
  of the functions.
* `TauCeti.GroupScheme.existsUnique_mem_infinitesimalPoints_unitCoordinates_eq`: for étale
  coordinates around the unit point and `ψ` surjective with kernel of square zero, every vector
  with entries in the kernel of `ψ` is the vector of coordinates relative to the unit of exactly
  one infinitesimal point.

## References

* Compare `New.IsInfinitesimal`, `New.tangentCoords` and
  `New.IsEtaleChart.existsUnique_tangentCoords_eq`
  (`Lib/Shimura/AbelianScheme/TangentCoordinates`, in the folder `grh` of
  https://github.com/lsernau/grh-lean, commit 72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0,
  Copyright 2026 Anthropic, PBC), cited for infinitesimal points of a group scheme and their
  coordinates.
-/

public section

open CategoryTheory AlgebraicGeometry MonObj

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}} (G : Over S) {C C' : CommRingCat.{u}}

section Group

variable [GrpObj G]

/-- The *infinitesimal points* of a group scheme `G` over `S` for a ring homomorphism
`ψ : C ⟶ C'`: the subgroup of the `C`-valued points of `G` over `t : Spec C ⟶ S` whose image in
the group of `C'`-valued points is the unit. -/
noncomputable def infinitesimalPoints (ψ : C ⟶ C') (t : Spec C ⟶ S) :
    Subgroup (Over.mk t ⟶ G) :=
  ((yonedaMonObj G).map
    (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t).op).hom.ker

variable {G} {ψ : C ⟶ C'} {t : Spec C ⟶ S}

/-- A point is infinitesimal for `ψ` exactly when its restriction along `Spec.map ψ`, as a point
over `Spec.map ψ ≫ t`, is the unit. -/
theorem mem_infinitesimalPoints_iff {y : Over.mk t ⟶ G} :
    y ∈ infinitesimalPoints G ψ t ↔
      (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t) ≫ y = 1 :=
  Iff.rfl

/-- A point is infinitesimal for `ψ` exactly when its restriction along `Spec.map ψ` is the
restriction of the unit point. -/
theorem mem_infinitesimalPoints_iff_left {y : Over.mk t ⟶ G} :
    y ∈ infinitesimalPoints G ψ t ↔
      Spec.map ψ ≫ y.left = Spec.map ψ ≫ (1 : Over.mk t ⟶ G).left := by
  rw [mem_infinitesimalPoints_iff, ← MonObj.comp_one
    (Over.homMk (Spec.map ψ) : Over.mk (Spec.map ψ ≫ t) ⟶ Over.mk t)]
  exact ⟨fun h ↦ congr(($h).left), fun h ↦ Over.OverMorphism.ext h⟩

end Group

variable {G} {ψ : C ⟶ C'} {t : Spec C ⟶ S}

section Change

variable [GrpObj G]

/-- **Change of rings for infinitesimal points.** Let `y` be infinitesimal for `ψ : C ⟶ C'` and
`q` a morphism over `S` induced by a ring homomorphism `χ : C ⟶ D`. If `ψ' : D ⟶ E` and
`κ : C' ⟶ E` satisfy `χ ≫ ψ' = ψ ≫ κ`, the restriction `q ≫ y` is infinitesimal for `ψ'`. -/
theorem comp_mem_infinitesimalPoints {y : Over.mk t ⟶ G} (hy : y ∈ infinitesimalPoints G ψ t)
    {D E : CommRingCat.{u}} {t' : Spec D ⟶ S} {χ : C ⟶ D} (q : Over.mk t' ⟶ Over.mk t)
    (hq : q.left = Spec.map χ) {ψ' : D ⟶ E} (κ : C' ⟶ E) (h : χ ≫ ψ' = ψ ≫ κ) :
    q ≫ y ∈ infinitesimalPoints G ψ' t' := by
  rw [mem_infinitesimalPoints_iff_left] at hy ⊢
  rw [← congr(($(MonObj.comp_one (M := G) q)).left), Over.comp_left, Over.comp_left, hq,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, h, Spec.map_comp_assoc, Spec.map_comp_assoc, hy]

/-- A homomorphism `f` of group schemes maps the points infinitesimal for `ψ` to points
infinitesimal for `ψ`. -/
theorem infinitesimalPoints_le_comap {H : Over S} [GrpObj H] (f : G ⟶ H) [IsMonHom f] :
    infinitesimalPoints G ψ t ≤ (infinitesimalPoints H ψ t).comap (IsMonHom.monoidHom f _) := by
  intro y hy
  rw [Subgroup.mem_comap, IsMonHom.monoidHom_apply, mem_infinitesimalPoints_iff]
  rw [mem_infinitesimalPoints_iff] at hy
  rw [← Category.assoc, hy, MonObj.one_comp]

end Change

section Coordinates

variable {n : Type*} {U : G.left.Opens}

section Monoid

variable [MonObj G]

/-- The *coordinates relative to the unit* of a ring-valued point `y` of a group scheme `G`, for
regular functions `z i` on an open `U` of `G`: the differences of the values of the `z i` at `y`
and at the unit point. -/
noncomputable def unitCoordinates (z : n → Γ(G.left, U)) (y : Over.mk t ⟶ G) : n → C :=
  fun i ↦ Scheme.Hom.sectionValue (R := C) y.left (z i) -
    Scheme.Hom.sectionValue (R := C) (1 : Over.mk t ⟶ G).left (z i)

/-- The `i`-th coordinate relative to the unit of a point `y` is the difference of the values of
`z i` at `y` and at the unit point. -/
theorem unitCoordinates_apply (z : n → Γ(G.left, U)) (y : Over.mk t ⟶ G) (i : n) :
    unitCoordinates z y i = Scheme.Hom.sectionValue (R := C) y.left (z i) -
      Scheme.Hom.sectionValue (R := C) (1 : Over.mk t ⟶ G).left (z i) :=
  (rfl)

/-- The coordinates relative to the unit of the unit point are `0`. -/
@[simp]
theorem unitCoordinates_one (z : n → Γ(G.left, U)) :
    unitCoordinates z (1 : Over.mk t ⟶ G) = 0 :=
  funext fun i ↦ by rw [unitCoordinates_apply, sub_self, Pi.zero_apply]

/-- The restriction of the unit point along a morphism `q : X ⟶ Y` over `S` is the unit point. -/
@[reassoc (attr := simp)]
theorem left_comp_one_left {X Y : Over S} (q : X ⟶ Y) :
    q.left ≫ (1 : Y ⟶ G).left = (1 : X ⟶ G).left :=
  congr(($(MonObj.comp_one q)).left)

/-- **Change of rings for coordinates relative to the unit.** For a morphism `q` over `S` induced
by a ring homomorphism `χ : C ⟶ D`, the coordinates relative to the unit of the restriction
`q ≫ y` are the images under `χ` of those of `y`, when `y` and the unit point factor through the
domain of the functions. -/
theorem unitCoordinates_comp (z : n → Γ(G.left, U)) {y : Over.mk t ⟶ G}
    (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) (hyU : y.left ⁻¹ᵁ U = ⊤)
    {D : CommRingCat.{u}} {t' : Spec D ⟶ S} {χ : C ⟶ D} (q : Over.mk t' ⟶ Over.mk t)
    (hq : q.left = Spec.map χ) :
    unitCoordinates z (q ≫ y) = χ ∘ unitCoordinates z y := by
  funext i
  simp only [unitCoordinates_apply, Function.comp_apply, map_sub, Over.comp_left,
    ← left_comp_one_left q, hq, Scheme.Hom.sectionValue_specMap_comp _ χ hU,
    Scheme.Hom.sectionValue_specMap_comp _ χ hyU]

end Monoid

variable [GrpObj G]

/-- If `Spec.map ψ` is surjective on points, for instance if `ψ` is surjective with nilpotent
kernel, and the unit point factors through an open `U`, then so does every point that is
infinitesimal for `ψ`. -/
theorem preimage_left_eq_top_of_mem_infinitesimalPoints [Surjective (Spec.map ψ)]
    (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) {y : Over.mk t ⟶ G}
    (hy : y ∈ infinitesimalPoints G ψ t) : y.left ⁻¹ᵁ U = ⊤ := by
  refine Scheme.Hom.preimage_eq_top_of_comp_of_surjective (Spec.map ψ) y.left ?_
  rw [mem_infinitesimalPoints_iff_left.1 hy, Scheme.Hom.comp_preimage, hU,
    Scheme.Hom.preimage_top]

/-- The coordinates relative to the unit of a point that is infinitesimal for `ψ` lie in the
kernel of `ψ`, when the point and the unit point factor through the domain of the functions. -/
theorem unitCoordinates_mem_ker (z : n → Γ(G.left, U))
    (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) {y : Over.mk t ⟶ G} (hyU : y.left ⁻¹ᵁ U = ⊤)
    (hy : y ∈ infinitesimalPoints G ψ t) (i : n) :
    unitCoordinates z y i ∈ RingHom.ker ψ.hom := by
  rw [RingHom.mem_ker, unitCoordinates_apply, map_sub, sub_eq_zero]
  rw [← Scheme.Hom.sectionValue_specMap_comp _ ψ hyU,
    ← Scheme.Hom.sectionValue_specMap_comp _ ψ hU, mem_infinitesimalPoints_iff_left.1 hy]

end Coordinates

/-- For étale coordinates `z` on an open `U` of a group scheme `G` through which the unit point
factors, and a surjective ring homomorphism `ψ : C ⟶ C'` whose kernel has square zero, every vector
with entries in the kernel of `ψ` is the vector of coordinates relative to the unit of exactly one
point that is infinitesimal for `ψ`. -/
theorem existsUnique_mem_infinitesimalPoints_unitCoordinates_eq [GrpObj G] {n : Type u}
    {U : G.left.Opens} {z : n → Γ(G.left, U)} (hz : G.hom.IsEtaleCoordinates U z)
    (hψ : Function.Surjective ψ) (hker : RingHom.ker ψ.hom ^ 2 = ⊥)
    (hU : (1 : Over.mk t ⟶ G).left ⁻¹ᵁ U = ⊤) (v : n → C)
    (hv : ∀ i, v i ∈ RingHom.ker ψ.hom) :
    ∃! y : Over.mk t ⟶ G, y ∈ infinitesimalPoints G ψ t ∧ unitCoordinates z y = v := by
  set e : Over.mk t ⟶ G := 1
  obtain ⟨y, ⟨h₁, h₂, h₃⟩, hu⟩ := hz.existsUnique_lift ψ hψ hker (Spec.map ψ ≫ e.left) t
    (by simp) (by rw [Scheme.Hom.comp_preimage, hU, Scheme.Hom.preimage_top])
    (fun i ↦ Scheme.Hom.sectionValue (R := C) e.left (z i) + v i) fun i ↦ by
      rw [Scheme.Hom.sectionValue_specMap_comp (x := e.left) ψ hU, map_add,
        RingHom.mem_ker.1 (hv i), add_zero]
  refine ⟨Over.homMk y h₂, ⟨mem_infinitesimalPoints_iff_left.2 h₁, funext fun i ↦ ?_⟩,
    fun y' ⟨hy', hv'⟩ ↦ Over.OverMorphism.ext (hu y'.left ⟨mem_infinitesimalPoints_iff_left.1 hy',
      Over.w y', fun i ↦ ?_⟩)⟩
  · simp [unitCoordinates_apply, h₃, e]
  · rw [← hv']
    simp [unitCoordinates_apply, e]

end TauCeti.GroupScheme
