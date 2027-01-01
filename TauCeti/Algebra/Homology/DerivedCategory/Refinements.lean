/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.CategoryTheory.Abelian.Refinements
import TauCeti.Algebra.Homology.Single.Projective

/-!
# Morphisms from a single object and cohomology, up to refinements

Let `A` be an object of an abelian category `C` and `K` an object of `D(C)`. Morphisms `A ⟶ Hⁿ(K)`
lift to `D(C)`, and morphisms `A[-n] ⟶ K` that are zero on `Hⁿ` vanish, after an epimorphism
`B ⟶ A`: see `DerivedCategory.exists_epi_comp_eq_homologyFunctor_map` and
`DerivedCategory.exists_epi_singleFunctor_map_comp_eq_zero`.
-/

public section

open CategoryTheory HomologicalComplex

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Every morphism `A ⟶ Hⁿ(K)` is induced, after an epimorphism `B ⟶ A`, by a morphism from
`B` placed in degree `n` to `K`. -/
theorem exists_epi_comp_eq_homologyFunctor_map {A : C} {K : DerivedCategory C} {n : ℤ}
    (s : A ⟶ (homologyFunctor C n).obj K) :
    ∃ (B : C) (π : B ⟶ A) (_ : Epi π) (x : (singleFunctor C n).obj B ⟶ K),
      π ≫ s = (singleFunctorCompHomologyFunctorIso C n).inv.app B ≫
        (homologyFunctor C n).map x := by
  let e := Q.objObjPreimageIso K
  let η := homologyFunctorFactors C n
  -- Lift the class to a cocycle, which is a chain map from a single object.
  obtain ⟨B, π, hπ, z, hz⟩ := surjective_up_to_refinements_of_epi
    ((Q.objPreimage K).homologyπ n) (s ≫ (homologyFunctor C n).map e.inv ≫ η.hom.app _)
  obtain ⟨g, hg⟩ := CochainComplex.exists_homologyMap_eq_comp_homologyπ z
  refine ⟨B, π, hπ, Q.map g ≫ e.hom, ?_⟩
  have h := homologyFunctorFactors_hom_naturality g n
  rw [hg, ← hz] at h
  have h' : (singleFunctorCompHomologyFunctorIso C n).inv.app B ≫
      (homologyFunctor C n).map (Q.map g) ≫ η.hom.app _ =
        π ≫ s ≫ (homologyFunctor C n).map e.inv ≫ η.hom.app _ := by
    rw [← cancel_epi ((singleFunctorCompHomologyFunctorIso C n).hom.app B),
      Iso.hom_inv_id_app_assoc]
    refine h.trans ?_
    simp [singleFunctorCompHomologyFunctorIso, η]
  rw [← cancel_mono ((homologyFunctor C n).map e.inv), ← cancel_mono (η.hom.app _)]
  simpa [← Functor.map_comp_assoc, ← Functor.map_comp] using h'.symm

/-- A morphism to `K` from `A` placed in degree `n` which is zero on `Hⁿ` vanishes after an
epimorphism `B ⟶ A`. -/
theorem exists_epi_singleFunctor_map_comp_eq_zero {A : C} {K : DerivedCategory C} {n : ℤ}
    (x : (singleFunctor C n).obj A ⟶ K) (hx : (homologyFunctor C n).map x = 0) :
    ∃ (B : C) (π : B ⟶ A) (_ : Epi π), (singleFunctor C n).map π ≫ x = 0 := by
  let e := Q.objObjPreimageIso K
  obtain ⟨Y, g, t, ht, hg⟩ := left_fac (X := (single C (.up ℤ) n).obj A) (x ≫ e.inv)
  -- The chain map `g` is zero on `Hⁿ`, so it is null-homotopic after an epimorphism.
  have hQ : Q.map g = x ≫ e.inv ≫ Q.map t := by
    rw [← Category.assoc, hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hg0 : homologyMap g n = 0 := by
    have h := homologyFunctorFactors_hom_naturality g n
    rw [hQ, Functor.map_comp, hx, Limits.zero_comp, Limits.zero_comp] at h
    exact (cancel_epi ((homologyFunctorFactors C n).hom.app _)).1
      (h.symm.trans Limits.comp_zero.symm)
  obtain ⟨B, π, hπ, ⟨ho⟩⟩ :=
    CochainComplex.exists_epi_nonempty_homotopy_zero_of_homologyMap_eq_zero g hg0
  refine ⟨B, π, hπ, ?_⟩
  rw [← cancel_mono (e.inv ≫ Q.map t), Limits.zero_comp, Category.assoc, ← hQ]
  exact (Q.map_comp _ _).symm.trans ((Q_map_eq_of_homotopy C ho).trans (Q.map_zero _ _))

end DerivedCategory
