/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Kernel
import TauCeti.Algebra.Group.Subgroup.Map

/-!
# Point kernels of isogenies

For an isogeny of elliptic curves over any field, translation by a rational point fixes
every pulled-back function exactly when the isogeny sends the point to zero
(`TauCeti.Isogeny.mem_ker_iff_pointMap_eq_zero`). Indeed, over the function field of the
source, the image of the translated generic point is the sum of the image of the generic
point and the image of the rational point
(`TauCeti.Isogeny.Hom.pointMap_map_algebraMap_translatedGenericPoint`). Equivalently,
translation by the rational point adds its base-changed image to the tautological point
(`TauCeti.Isogeny.Hom.map_translation_tautologicalPoint`).

The translation kernel is therefore the kernel on rational points transported to the
trivial base change (`TauCeti.Isogeny.ker_eq_map_ker_pointMapHom`). In particular one is cyclic
exactly when the other is (`TauCeti.Isogeny.isAddCyclic_ker_iff`), and they have the same number of
elements (`TauCeti.Isogeny.card_ker_eq_card_ker_pointMapHom`).

Base change along a field homomorphism `F →+* K` does not change which points over `F` lie in the
kernel (`TauCeti.Isogeny.Hom.comap_mapAlongHom_ker_pointMapHom_map`, and
`TauCeti.Isogeny.comap_mapAlongHom_ker_pointMapHom_ofIsogeny_map` for isogenies).

For a separable isogeny over a separably closed field, the action on rational points
agrees with the class-group map `Isogeny.toPointHom`. Under these hypotheses the two
kernel comparisons give `mem_ker_iff_toPointHom_eq_zero` and `ker_eq_map_ker_toPointHom`.
-/

public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F]
  {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]

/-- Over the source function field, a morphism sends the generic point translated by
`P` to its tautological point translated by the image of `P`. -/
theorem Hom.pointMap_map_algebraMap_translatedGenericPoint (f : Hom W₁ W₂) (P : W₁.Point) :
    (f.map (algebraMap F W₁.FunctionField)).pointMap
        (translatedGenericPoint W₁ (Point.equivBaseChangeSelf W₁ P)) =
      f.tautologicalPoint + Point.baseChange F W₁.FunctionField
        (Point.equivBaseChangeSelf W₂ (f.pointMap P)) := by
  rw [translatedGenericPoint_def, ← f.pointMap_map_algebraMap_genericPoint,
    ← f.pointMap_map_algebraMap_baseChange]
  -- The sum on the base change is the point sum on the curve mapped along the algebra map.
  exact (f.map (algebraMap F W₁.FunctionField)).pointMap_add _ _

/-- Translation by `P` adds the base change of `f(P)` to the tautological point of `f`. -/
theorem Hom.map_translation_tautologicalPoint (f : Hom W₁ W₂) (P : W₁.Point) :
    Point.map (translation W₁ (Point.equivBaseChangeSelf W₁ P)).toAlgHom f.tautologicalPoint =
      f.tautologicalPoint + Point.baseChange F W₁.FunctionField
        (Point.equivBaseChangeSelf W₂ (f.pointMap P)) := by
  rw [← f.pointMap_map_algebraMap_map_genericPoint, map_translation_genericPoint,
    f.pointMap_map_algebraMap_translatedGenericPoint]

/-- Translation by a rational point fixes the pulled-back function field exactly when the
isogeny sends the point to zero. -/
-- Use the point test before `mem_ker_iff` expands membership into translation invariance.
@[simp 1100]
theorem mem_ker_iff_pointMap_eq_zero (φ : Isogeny W₁ W₂) (P : W₁.Point) :
    Point.equivBaseChangeSelf W₁ P ∈ φ.ker ↔ (Hom.ofIsogeny φ).pointMap P = 0 := by
  rw [mem_ker_iff_map_tautologicalPoint_eq, ← Hom.tautologicalPoint_ofIsogeny,
    Hom.map_translation_tautologicalPoint]
  rw [add_eq_left,
    map_eq_zero_iff _ (Point.map_injective (W' := W₂) (Algebra.ofId F W₁.FunctionField)),
    map_eq_zero_iff _ (Point.equivBaseChangeSelf W₂).injective]

/-- The translation kernel of an isogeny is the kernel of its point map
transported to the trivial base change. -/
theorem ker_eq_map_ker_pointMapHom (φ : Isogeny W₁ W₂) :
    φ.ker = (Hom.ofIsogeny φ).pointMapHom.ker.map
      (Point.equivBaseChangeSelf W₁ : W₁.Point →+ _) := by
  refine (AddSubgroup.map_equiv_eq_of_forall_mem_iff _ fun P ↦ ?_).symm
  rw [mem_ker_iff_pointMap_eq_zero, Hom.mem_ker_pointMapHom_iff]

/-- The translation kernel of an isogeny has as many elements as the kernel of its point map. -/
theorem card_ker_eq_card_ker_pointMapHom (φ : Isogeny W₁ W₂) :
    Nat.card φ.ker = Nat.card (Hom.ofIsogeny φ).pointMapHom.ker := by
  rw [ker_eq_map_ker_pointMapHom]
  exact AddSubgroup.card_map_of_injective (Point.equivBaseChangeSelf W₁).injective

/-- The translation kernel of an isogeny is cyclic exactly when the kernel of its point map is. -/
theorem isAddCyclic_ker_iff (φ : Isogeny W₁ W₂) :
    IsAddCyclic φ.ker ↔ IsAddCyclic (Hom.ofIsogeny φ).pointMapHom.ker := by
  rw [ker_eq_map_ker_pointMapHom]
  exact ((Hom.ofIsogeny φ).pointMapHom.ker.equivMapOfInjective _
    (Point.equivBaseChangeSelf W₁).injective).isAddCyclic.symm

/-- A point over `F` is in the kernel of the base change of a morphism exactly when it is in the
kernel of the morphism. -/
-- Simplify before `Hom.ofIsogeny_map` rewrites the base change of an isogeny.
@[simp↓]
theorem Hom.comap_mapAlongHom_ker_pointMapHom_map {K : Type*} [Field K] [DecidableEq K]
    (h : Hom W₁ W₂) (f : F →+* K) :
    (h.map f).pointMapHom.ker.comap (Point.mapAlongHom f f.injective) = h.pointMapHom.ker := by
  ext P
  rw [AddSubgroup.mem_comap, Hom.mem_ker_pointMapHom_iff, Hom.mem_ker_pointMapHom_iff,
    Point.mapAlongHom_apply, Hom.pointMap_map, ← Point.mapAlong_zero f f.injective,
    (Point.mapAlong_injective f f.injective).eq_iff]

/-- A point over `F` is in the kernel on points of the base change of an isogeny exactly when it is
in the kernel on points of the isogeny. -/
@[simp]
theorem comap_mapAlongHom_ker_pointMapHom_ofIsogeny_map {K : Type*} [Field K] [DecidableEq K]
    (φ : Isogeny W₁ W₂) (f : F →+* K) :
    (Hom.ofIsogeny (φ.map f)).pointMapHom.ker.comap (Point.mapAlongHom f f.injective) =
      (Hom.ofIsogeny φ).pointMapHom.ker := by
  rw [← Hom.ofIsogeny_map, Hom.comap_mapAlongHom_ker_pointMapHom_map]

end TauCeti.Isogeny

end
