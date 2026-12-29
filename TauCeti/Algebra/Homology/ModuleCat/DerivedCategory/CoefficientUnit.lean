/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.LocalizingGenerator
import TauCeti.CategoryTheory.Triangulated.IsoLocus
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# A coefficient test for a natural transformation on a derived category

For the unit of an adjunction out of a derived category of modules, one can test
invertibility on the whole category using the cohomology of the image of the free module.

* `DerivedCategory.isIso_from_singleFunctor_obj_of_isZero_homology_of_map_one`: a map
  from the free module in degree zero is invertible when the target has cohomology only
  in degree zero and a degree-zero identification with the ring sends the image of one to one.

* `CategoryTheory.NatTrans.isIso_app_coconePt_shift_singleFunctor_of_isZero_homology_of_map_one`:
  for a shift-compatible
  transformation from the identity to a coproduct-preserving endofunctor, suppose the
  image of the free module in degree zero has no other cohomology and its degree-zero
  cohomology identifies with the ring so that the component sends one to one.
  Then the transformation is invertible on every such coproduct.

* `CategoryTheory.NatTrans.isIso_of_isZero_homology_of_map_one`: for a triangulated
  endofunctor preserving small coproducts, the same test gives invertibility everywhere.
  The free module in degree zero generates the derived category under triangles and
  small coproducts.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VII.6.4, for the application to discrete coefficients.
-/

public section

open CategoryTheory Limits DerivedCategory

universe u v w

namespace CategoryTheory.NatTrans

section

variable {R : Type u} [Ring R] [HasDerivedCategory.{v} (ModuleCat.{u} R)]
variable {G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)}

/-- A map from the ring in degree zero to `Y` is invertible if `Y` has no other cohomology
and an isomorphism `H⁰(Y) ≅ R` sends the image of one to one. -/
theorem _root_.DerivedCategory.isIso_from_singleFunctor_obj_of_isZero_homology_of_map_one
    {Y : DerivedCategory (ModuleCat.{u} R)}
    (f : (singleFunctor _ 0).obj (ModuleCat.of R R) ⟶ Y)
    (hzero : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj
      Y))
    (e : (homologyFunctor _ 0).obj Y ≅
      ModuleCat.of R R)
    (hone : e.hom ((homologyFunctor _ 0).map
      f
      (((singleFunctorCompHomologyFunctorIso _ 0).inv.app (ModuleCat.of R R)) (1 : R))) = (1 : R))
    : IsIso f := by
  let a := (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app (ModuleCat.of R R)
  let g := (homologyFunctor _ 0).map f
  have heq : a.inv ≫ g ≫ e.hom = 𝟙 _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
      ModuleCat.hom_id, LinearMap.id_apply]
    -- The inverse component of the single-functor isomorphism is the component of its inverse.
    exact hone
  have : IsIso (a.inv ≫ g ≫ e.hom) := by rw [heq]; infer_instance
  have : IsIso (g ≫ e.hom) := IsIso.of_isIso_comp_left a.inv (g ≫ e.hom)
  have : IsIso g := IsIso.of_isIso_comp_right g e.hom
  exact isIso_from_singleFunctor_obj_of_isZero_homology_of_isIso_homologyFunctor_map f hzero

/-- Let `τ : 𝟭 ⟶ G` commute with shifts and let `G` preserve the given coproduct of shifts of
`R`. If `G(R)` has no cohomology outside degree zero and an isomorphism `H⁰(G(R)) ≅ R` sends
the image of one under `τ` to one, then `τ` is invertible at the coproduct. -/
theorem isIso_app_coconePt_shift_singleFunctor_of_isZero_homology_of_map_one (τ : 𝟭 _ ⟶ G)
    [G.CommShift ℤ] [NatTrans.CommShift τ ℤ] {J : Type w}
    (n : J → ℤ)
    [PreservesColimit (Discrete.functor fun j ↦
      ((singleFunctor _ 0).obj (ModuleCat.of R R))⟦n j⟧) G]
    (hzero : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj
      (G.obj ((singleFunctor _ 0).obj (ModuleCat.of R R)))))
    (e : (homologyFunctor _ 0).obj (G.obj ((singleFunctor _ 0).obj (ModuleCat.of R R))) ≅
      ModuleCat.of R R)
    (hone : e.hom ((homologyFunctor _ 0).map
      (τ.app ((singleFunctor _ 0).obj (ModuleCat.of R R)))
      (((singleFunctorCompHomologyFunctorIso _ 0).inv.app (ModuleCat.of R R)) (1 : R))) = (1 : R))
    {c : Cocone (Discrete.functor fun j ↦
      ((singleFunctor _ 0).obj (ModuleCat.of R R))⟦n j⟧)} (hc : IsColimit c) :
    IsIso (τ.app c.pt) := by
  have hX := isIso_from_singleFunctor_obj_of_isZero_homology_of_map_one
    (τ.app ((singleFunctor _ 0).obj (ModuleCat.of R R))) hzero e hone
  apply TauCeti.isIso_app_coconePt_of_forall_isIso_app τ hc
  rintro ⟨j⟩
  exact (isoLocus_iff τ _).mp
    ((isoLocus τ).le_shift (n j) _ ((isoLocus_iff τ _).mpr hX))

end

variable {R : Type u} [Ring R] [HasDerivedCategory.{u} (ModuleCat.{u} R)]
variable {G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)}

/-- A shift-compatible transformation from the identity to a triangulated endofunctor
preserving small coproducts is invertible if the image of the free module has cohomology
only in degree zero and a degree-zero identification with the ring sends the image of
one to one. -/
theorem isIso_of_isZero_homology_of_map_one (τ : 𝟭 _ ⟶ G)
    [G.CommShift ℤ] [G.IsTriangulated] [NatTrans.CommShift τ ℤ]
    [∀ J : Type u, PreservesColimitsOfShape (Discrete J) G]
    (hzero : ∀ i : ℤ, i ≠ 0 → IsZero ((homologyFunctor _ i).obj
      (G.obj ((singleFunctor _ 0).obj (ModuleCat.of R R)))))
    (e : (homologyFunctor _ 0).obj (G.obj ((singleFunctor _ 0).obj (ModuleCat.of R R))) ≅
      ModuleCat.of R R)
    (hone : e.hom ((homologyFunctor _ 0).map
      (τ.app ((singleFunctor _ 0).obj (ModuleCat.of R R)))
      (((singleFunctorCompHomologyFunctorIso _ 0).inv.app (ModuleCat.of R R)) (1 : R))) = (1 : R))
    : IsIso τ := by
  rw [← isoLocus_eq_top_iff, ← top_le_iff, ← TauCeti.localizingClosure_singleton_ring_eq_top R]
  refine ObjectProperty.localizingClosure_le (Q := isoLocus τ) ?_
  rw [ObjectProperty.singleton_le_iff]
  exact (isoLocus_iff τ _).2 (isIso_from_singleFunctor_obj_of_isZero_homology_of_map_one
    (τ.app ((singleFunctor _ 0).obj (ModuleCat.of R R))) hzero e hone)

end CategoryTheory.NatTrans
