/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

import TauCeti.CategoryTheory.Limits.Preserves.NatTrans

/-!
# A coefficient test for a natural transformation on a derived category

For the unit of an adjunction out of a derived category of modules, one can test
invertibility on coproducts of shifts of the free module using its cohomology.

* `CategoryTheory.NatTrans.isIso_app_coproduct_of_homology`: for a shift-compatible
  transformation from the identity to a coproduct-preserving endofunctor, suppose the
  image of the free module in degree zero has no other cohomology and its degree-zero
  cohomology identifies with the ring so that the component sends one to one.
  Then the transformation is invertible on every such coproduct.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VII.6.4, for the application to discrete coefficients.
-/

public section

open CategoryTheory Limits DerivedCategory

universe u v w

namespace CategoryTheory.NatTrans

variable {R : Type u} [Ring R] [HasDerivedCategory.{v} (ModuleCat.{u} R)]
variable {G : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R)}

/-- Let `τ` commute with shifts and let `G` preserve coproducts indexed by `J`.
If `G` sends the free module in degree zero to an object with cohomology only in degree zero,
and an identification `e` of that cohomology with the ring takes the image of one under `τ`
to one, then `τ` is invertible on the coproduct of the shifts specified by `n`. -/
theorem isIso_app_coproduct_of_homology (τ : 𝟭 _ ⟶ G)
    [G.CommShift ℤ] [NatTrans.CommShift τ ℤ] {J : Type w}
    [PreservesColimitsOfShape (Discrete J) G] (n : J → ℤ)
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
  let X := (singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
  have hX : IsIso (τ.app X) := by
    apply (DerivedCategory.isIso_iff _ _).2
    intro i
    by_cases hi : i = 0
    · subst i
      let a : (homologyFunctor _ 0).obj X ≅ ModuleCat.of R R :=
        (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app (ModuleCat.of R R)
      let f := (homologyFunctor _ 0).map (τ.app X)
      have heq : a.inv ≫ f ≫ e.hom = 𝟙 _ := by
        apply ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        rw [ModuleCat.hom_id, LinearMap.id_apply]
        have h : (a.inv ≫ f ≫ e.hom).hom (1 : R) = (1 : R) := by
          rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
          exact hone
        simpa only [h, smul_eq_mul, mul_one] using map_smul (a.inv ≫ f ≫ e.hom).hom (x : R) 1
      have : IsIso (a.inv ≫ f ≫ e.hom) := by rw [heq]; infer_instance
      have : IsIso (f ≫ e.hom) := IsIso.of_isIso_comp_left a.inv (f ≫ e.hom)
      exact IsIso.of_isIso_comp_right f e.hom
    · exact (isZero_homologyFunctor_obj_singleFunctor_obj (ModuleCat.of R R) hi).isIso
        (hzero i hi) _
  apply TauCeti.isIso_app_coconePt_of_forall_isIso_app τ hc
  rintro ⟨j⟩
  rw [Discrete.functor_obj, NatTrans.app_shift]
  infer_instance

end CategoryTheory.NatTrans
