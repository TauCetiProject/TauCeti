/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Family
public import TauCeti.AlgebraicTopology.Quasicategory.Postcomposition
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.Cone
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.RightComparison
import TauCeti.AlgebraicTopology.SimplicialSet.PiZero
import TauCeti.AlgebraicTopology.SimplicialSet.Vertex

/-!
# Homotopy classes of maps to right mapping spaces

For vertices `x` and `y` of `X`, a map `K ⟶ Hom^R_X(x, y)` gives, through the comparison
`Hom^R_X(x, y) ⟶ Hom_X(x, y)`, an edge of `Fun(K, X)` from the constant functor at `x` to the
constant functor at `y`. When `X` is a quasicategory, this identifies the homotopy classes of maps
`K ⟶ Hom^R_X(x, y)` with the morphisms between the constant functors in the homotopy category of
`Fun(K, X)`, and postcomposition with an edge `g : y ⟶ z` with composition with the constant edge
at `g`.

Over a map `p : X ⟶ S`, the maps to the space `Hom^R_X(x, y)_e` of maps over an edge `e` correspond
to the edges of `Fun(K, X)` lying over the constant edge at `e`. For a strict Segal base `S`, their
homotopy classes may be computed in `Hom^R_X(x, y)`.

## Main definitions and results

* `SSet.rightMappingSpace.family a`: the edge of `Fun(K, X)` associated with
  `a : K ⟶ Hom^R_X(x, y)`.
* `SSet.rightMappingSpace.homMk_family_eq_iff`, `SSet.rightMappingSpace.exists_homMk_family_eq`:
  homotopy classes of maps `K ⟶ Hom^R_X(x, y)` are morphisms between constant functors.
* `SSet.rightMappingSpace.homMk_family_comp_postcomp`: postcomposition is composition.
* `SSet.rightMappingSpace.range_le_rightMappingSpaceOver_iff`: the maps to `Hom^R_X(x, y)_e`.
* `SSet.rightMappingSpaceOver.nonempty_homotopy_of_comp_ι`,
  `SSet.rightMappingSpaceOver.homMk_family_comp_ι_eq_iff`: their homotopy classes, over a strict
  Segal base.

## References

* J. Lurie, *Higher Topos Theory*, §1.2.2 and §4.2.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial

namespace SSet

variable {X S K : SSet.{u}} {x y z : X _⦋0⦌}

namespace rightMappingSpace

/-- The edge of `Fun(K, X)` from the constant functor at `x` to the constant functor at `y`
associated with a map `K ⟶ Hom^R_X(x, y)`. -/
noncomputable def family (a : K ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    Edge ((constMaps K X).app _ x) ((constMaps K X).app _ y) :=
  mappingSpace.familyEquiv K x y (a ≫ toMappingSpace x y)

/-- The edge associated with a map to `Hom^R_X(x, y)` is the one associated with its composite to
`Hom_X(x, y)`. -/
lemma family_eq (a : K ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    family a = mappingSpace.familyEquiv K x y (a ≫ toMappingSpace x y) :=
  (rfl)

/-- A map `K ⟶ Hom^R_X(x, y)` is determined by its edge of `Fun(K, X)`. -/
lemma family_injective :
    Function.Injective (family : (K ⟶ (X.rightMappingSpace x y : SSet.{u})) → _) :=
  fun _ _ h ↦ (cancel_mono _).1 ((mappingSpace.familyEquiv K x y).injective h)

/-- The edge associated with the constant map at an edge `e` is the constant edge at `e`. -/
lemma family_const_edge (e : Edge x y) :
    (family (const (obj₀Equiv.symm e) : K ⟶ _)).edge = (e.map (constMaps K X)).edge := by
  have h : (toMappingSpace x y).app _ (obj₀Equiv.symm e) = mappingSpace.obj₀Equiv.symm e := by
    rw [Equiv.eq_symm_apply, obj₀Equiv_toMappingSpace_app, Equiv.apply_symm_apply]
  rw [family, const_comp, h, mappingSpace.familyEquiv_const_edge]

/-- The edge associated with the image of a map `a` under `p : X ⟶ S` is the postcomposition of the
edge of `a` with `p`. -/
lemma family_comp_map_edge (p : X ⟶ S) (a : K ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    (family (a ≫ map x y p)).edge = ((family a).map ((ihom K).map p)).edge := by
  rw [family, family, ← mappingSpace.familyEquiv_comp_map_edge, Category.assoc, Category.assoc,
    toMappingSpace_comp_map]

/-- A map `a : K ⟶ Hom^R_X(x, y)` takes values in the space `Hom^R_X(x, y)_e` of maps over `e`
exactly when its edge of `Fun(K, X)` lies over the constant edge at `e`. -/
theorem range_le_rightMappingSpaceOver_iff (p : X ⟶ S) (e : Edge (p.app _ x) (p.app _ y))
    (a : K ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    Subcomplex.range a ≤ rightMappingSpaceOver p e ↔
      ((family a).map ((ihom K).map p)).edge = (e.map (constMaps K S)).edge := by
  rw [rightMappingSpaceOver_eq_fiber, range_le_fiber_iff, ← family_injective.eq_iff, Edge.ext_iff,
    family_comp_map_edge, family_const_edge]

section

open HomotopyCategory

variable [X.Quasicategory]

/-- For a quasicategory `X`, two maps `K ⟶ Hom^R_X(x, y)` are homotopic exactly when their edges of
`Fun(K, X)` have the same class in the homotopy category. -/
theorem homMk_family_eq_iff (a b : K ⟶ (X.rightMappingSpace x y : SSet.{u})) :
    homMk (family a) = homMk (family b) ↔ Nonempty (Homotopy a b) := by
  rw [family, family, mappingSpace.homMk_familyEquiv_eq_iff]
  refine ⟨fun ⟨H⟩ ↦ ?_, fun ⟨H⟩ ↦ ⟨H.postcomp _⟩⟩
  obtain ⟨r, ⟨I⟩, -⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse
    (toMappingSpace x y)).1 inferInstance
  have Ia := I.precomp a
  have Ib := I.precomp b
  have H' := H.postcomp r
  rw [Category.assoc, Category.assoc] at H'
  rw [Category.comp_id] at Ia Ib
  exact Ia.nonempty_symm.elim fun J ↦ (J.nonempty_trans H').elim fun J' ↦ J'.nonempty_trans Ib

/-- For a quasicategory `X`, every morphism between constant functors in the homotopy category of
`Fun(K, X)` comes from a map `K ⟶ Hom^R_X(x, y)`. -/
theorem exists_homMk_family_eq
    (φ : mk ((constMaps K X).app _ x) ⟶ mk ((constMaps K X).app _ y)) :
    ∃ a : K ⟶ (X.rightMappingSpace x y : SSet.{u}), homMk (family a) = φ := by
  obtain ⟨e, rfl⟩ := homMk_surjective φ
  obtain ⟨r, -, ⟨I⟩⟩ := (isWeakHomotopyEquivalence_iff_exists_homotopy_inverse
    (toMappingSpace x y)).1 inferInstance
  have J := I.precomp ((mappingSpace.familyEquiv K x y).symm e)
  refine ⟨(mappingSpace.familyEquiv K x y).symm e ≫ r, ?_⟩
  rw [Category.comp_id, ← Category.assoc] at J
  rw [family, (mappingSpace.homMk_familyEquiv_eq_iff _ _).2 ⟨J⟩, Equiv.apply_symm_apply]

/-- Postcomposition of a map `K ⟶ Hom^R_X(x, y)` with an edge `g : y ⟶ z` is composition with the
constant edge at `g` in the homotopy category of `Fun(K, X)`. -/
theorem homMk_family_comp_postcomp (a : K ⟶ (X.rightMappingSpace x y : SSet.{u})) (g : Edge y z) :
    homMk (family (a ≫ postcomp x g)) = homMk (family a) ≫ homMk (g.map (constMaps K X)) := by
  obtain ⟨s, hs, hs'⟩ := exists_section_postcomp (x := x) g
  have c := triangleSpace.familyCompStruct (a ≫ s ≫ postcompSpace.toTriangleSpace x g)
  have h : mappingSpace.familyEquiv K y z (const (mappingSpace.obj₀Equiv.symm g)) =
      g.map (constMaps K X) :=
    Edge.ext (mappingSpace.familyEquiv_const_edge g)
  simp only [Category.assoc, postcompSpace.toTriangleSpace_edge₀₁,
    postcompSpace.toTriangleSpace_edge₁₂, postcompSpace.toTriangleSpace_edge₀₂, reassoc_of% hs,
    reassoc_of% hs', comp_const, h] at c
  rw [family, family, Category.assoc]
  exact (homMk_comp_homMk c).symm

end

end rightMappingSpace

namespace rightMappingSpaceOver

variable {p : X ⟶ S} {e : Edge (p.app _ x) (p.app _ y)}

/-- Over a strict Segal base, maps to `Hom^R_X(x, y)_e` are homotopic as soon as they are homotopic
as maps to `Hom^R_X(x, y)`. -/
theorem nonempty_homotopy_of_comp_ι [S.IsStrictSegal]
    {a b : K ⟶ (rightMappingSpaceOver p e : SSet.{u})}
    (H : Homotopy (a ≫ (rightMappingSpaceOver p e).ι) (b ≫ (rightMappingSpaceOver p e).ι)) :
    Nonempty (Homotopy a b) := by
  have hι (c : K ⟶ (rightMappingSpaceOver p e : SSet.{u})) :
      (c ≫ (rightMappingSpaceOver p e).ι) ≫ rightMappingSpace.map x y p =
        const (rightMappingSpace.obj₀Equiv.symm e) := by
    rw [← range_le_fiber_iff, ← rightMappingSpaceOver_eq_fiber]
    exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
  -- Maps to a right mapping space of `S` are determined by their values at vertices, and every
  -- vertex of a cylinder lies in one of its ends.
  have hH : H.h ≫ rightMappingSpace.map x y p = const (rightMappingSpace.obj₀Equiv.symm e) := by
    refine rightMappingSpace.hom_ext_of_isStrictSegal fun ⟨k, i⟩ ↦ ?_
    have key (c : K ⟶ (rightMappingSpaceOver p e : SSet.{u})) (j : Fin 2)
        (hc : lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm j)) ≫ H.h =
          c ≫ (rightMappingSpaceOver p e).ι) :
        (H.h ≫ rightMappingSpace.map x y p).app _ (k, stdSimplex.obj₀Equiv.symm j) =
          (const (rightMappingSpace.obj₀Equiv.symm e)).app _ k := by
      rw [← hι c, ← hc, ← lift_id_const_app_zero]
      -- A composite acts on simplices as the composite of the actions, by definition.
      rfl
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases j
    · exact key a 0 H.h₀
    · exact key b 1 H.h₁
  rw [← range_le_fiber_iff] at hH
  replace hH := hH.trans (rightMappingSpaceOver_eq_fiber p e).ge
  refine ⟨.mk' (Subcomplex.lift H.h hH) ?_ ?_⟩
  · rw [← cancel_mono (rightMappingSpaceOver p e).ι, Category.assoc, Subcomplex.lift_ι, H.h₀]
  · rw [← cancel_mono (rightMappingSpaceOver p e).ι, Category.assoc, Subcomplex.lift_ι, H.h₁]

/-- Two maps `K ⟶ Hom^R_X(x, y)_e` are homotopic exactly when the corresponding morphisms from the
constant functor at `x` to the constant functor at `y` agree in the homotopy category of
`Fun(K, X)`. -/
theorem homMk_family_comp_ι_eq_iff [S.IsStrictSegal] [X.Quasicategory]
    (a b : K ⟶ (rightMappingSpaceOver p e : SSet.{u})) :
    HomotopyCategory.homMk (rightMappingSpace.family (a ≫ (rightMappingSpaceOver p e).ι)) =
        HomotopyCategory.homMk (rightMappingSpace.family (b ≫ (rightMappingSpaceOver p e).ι)) ↔
      Nonempty (Homotopy a b) :=
  (rightMappingSpace.homMk_family_eq_iff _ _).trans
    ⟨fun ⟨H⟩ ↦ nonempty_homotopy_of_comp_ι H, fun ⟨H⟩ ↦ ⟨H.postcomp _⟩⟩

end rightMappingSpaceOver

end SSet
