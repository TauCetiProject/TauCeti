/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Homology.Single.Projective

/-!
# Homology of morphisms into and out of objects placed in one degree

Let `C` be an abelian category, `K` a cochain complex in `C` and `f : K ⟶ M[-n]` a morphism of
complexes to an object `M` placed in degree `n`. The morphism `Hⁿ(K) ⟶ Hⁿ(M[-n]) ≅ M` which `f`
induces on homology in the derived category is computed on cycles by `f` itself
(`DerivedCategory.homologyπ_comp_homologyFunctor_map_single`). For instance, a morphism to a module
in degree zero induces on `H⁰` the map sending the class of a cocycle `z` to `f z`.

The identification of the cohomology of `M[-n]` in degree `n` with `M` used here,
`DerivedCategory.singleFunctorCompHomologyFunctorIso`, is that of the single complex under
`DerivedCategory.homologyFunctorFactors`
(`DerivedCategory.singleFunctorCompHomologyFunctorIso_hom_app`).

In the other direction, the morphism `M ≅ Hⁿ(M[-n]) ⟶ Hⁿ(K)` which a morphism of complexes
`g : M[-n] ⟶ K` induces in the derived category is the homology of `g`
(`DerivedCategory.singleFunctorCompHomologyFunctorIso_inv_app_comp_homologyFunctor_map`), and every
morphism of the derived category from an object placed in degree `n`
to a complex which vanishes in degrees `< n` is given by a chain map
(`DerivedCategory.exists_singleFunctorIsoCompQ_hom_app_comp_Q_map_eq`).
-/

public section

open CategoryTheory

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- Mathlib's identification of the cohomology in degree `n` of `M` placed in degree `n` in the
derived category with `M` is the identification `homologyFunctorFactors` of that cohomology with
the cohomology of the single complex, followed by the identification of the latter with `M`. -/
lemma singleFunctorCompHomologyFunctorIso_hom_app (n : ℤ) (M : C) :
    (singleFunctorCompHomologyFunctorIso C n).hom.app M =
      (homologyFunctorFactors C n).hom.app ((HomologicalComplex.single C (.up ℤ) n).obj M) ≫
        (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n M).hom := by
  simp [singleFunctorCompHomologyFunctorIso]

/-- The inverse of Mathlib's identification of the cohomology in degree `n` of `M` placed in degree
`n` in the derived category with `M`, in terms of the cohomology of the single complex. -/
lemma singleFunctorCompHomologyFunctorIso_inv_app (n : ℤ) (M : C) :
    (singleFunctorCompHomologyFunctorIso C n).inv.app M =
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n M).inv ≫
        (homologyFunctorFactors C n).inv.app ((HomologicalComplex.single C (.up ℤ) n).obj M) := by
  simp [singleFunctorCompHomologyFunctorIso]

/-- On cycles, the morphism on homology in degree `n` induced, in the derived category, by a
morphism of complexes `f : K ⟶ M[-n]` to an object `M` placed in degree `n` is `f` in degree `n`.
The homology of `K` is identified with that of its image in the derived category by
`homologyFunctorFactors`, and that of `M` placed in degree `n` with `M` by
`singleFunctorCompHomologyFunctorIso`. -/
lemma homologyπ_comp_homologyFunctor_map_single {K : CochainComplex C ℤ} {M : C} (n : ℤ)
    (f : K ⟶ (HomologicalComplex.single C (.up ℤ) n).obj M) :
    K.homologyπ n ≫ (homologyFunctorFactors C n).inv.app K ≫
      (homologyFunctor C n).map (Q.map f ≫ (singleFunctorIsoCompQ C n).inv.app M) ≫
      (singleFunctorCompHomologyFunctorIso C n).hom.app M =
      K.iCycles n ≫ f.f n ≫ (HomologicalComplex.singleObjXSelf (.up ℤ) n M).hom := by
  have h₂ : Q.map f ≫ (singleFunctorIsoCompQ C n).inv.app M = Q.map f := by
    rw [singleFunctorIsoCompQ_inv_app]
    exact Category.comp_id _
  have h₃ := (homologyFunctorFactors C n).inv.naturality f
  dsimp only [Functor.comp_obj, Functor.comp_map, HomologicalComplex.homologyFunctor_map,
    HomologicalComplex.homologyFunctor_obj] at h₃
  have h₄ := HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom (.up ℤ) n M
  rw [HomologicalComplex.singleObjCyclesSelfIso_hom] at h₄
  rw [singleFunctorCompHomologyFunctorIso_hom_app, h₂, ← reassoc_of% h₃,
    Iso.inv_hom_id_app_assoc, HomologicalComplex.homologyπ_naturality_assoc]
  exact (congrArg (HomologicalComplex.cyclesMap f n ≫ ·) h₄).trans
    (HomologicalComplex.cyclesMap_i_assoc ..)

/-- The morphism on homology in degree `n` induced, in the derived category, by a morphism of
complexes `g : A[-n] ⟶ K` from an object `A` placed in degree `n` is the homology of `g`. The
homology of `A` placed in degree `n` is identified with `A` by
`singleFunctorCompHomologyFunctorIso` and by `HomologicalComplex.singleObjHomologySelfIso`. -/
lemma singleFunctorCompHomologyFunctorIso_inv_app_comp_homologyFunctor_map
    {K : CochainComplex C ℤ} {A : C} (n : ℤ)
    (g : (HomologicalComplex.single C (.up ℤ) n).obj A ⟶ K) :
    (singleFunctorCompHomologyFunctorIso C n).inv.app A ≫
      (homologyFunctor C n).map ((singleFunctorIsoCompQ C n).hom.app A ≫ Q.map g) ≫
      (homologyFunctorFactors C n).hom.app K =
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n A).inv ≫
        HomologicalComplex.homologyMap g n := by
  have h : (singleFunctorCompHomologyFunctorIso C n).inv.app A ≫
      (homologyFunctor C n).map ((singleFunctorIsoCompQ C n).hom.app A) =
      (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) n A).inv ≫
        (homologyFunctorFactors C n).inv.app _ := by
    simp [singleFunctorCompHomologyFunctorIso_inv_app, singleFunctorIsoCompQ_hom_app]
  rw [Functor.map_comp, Category.assoc, reassoc_of% h, homologyFunctorFactors_hom_naturality,
    Iso.inv_hom_id_app_assoc]

/-- The morphism `B ≅ Hⁿ(B[-n]) ⟶ Hⁿ(K)` induced by a morphism `x : B[-n] ⟶ K` of the derived
category is compatible with precomposition by a morphism `g : A ⟶ B`. -/
lemma singleFunctorCompHomologyFunctorIso_inv_app_comp_map_singleFunctor_map_comp
    {K : DerivedCategory C} {A B : C} (n : ℤ) (g : A ⟶ B) (x : (singleFunctor C n).obj B ⟶ K) :
    (singleFunctorCompHomologyFunctorIso C n).inv.app A ≫
      (homologyFunctor C n).map ((singleFunctor C n).map g ≫ x) =
      g ≫ (singleFunctorCompHomologyFunctorIso C n).inv.app B ≫ (homologyFunctor C n).map x := by
  rw [Functor.map_comp]
  simpa using ((singleFunctorCompHomologyFunctorIso C n).inv.naturality_assoc g
    ((homologyFunctor C n).map x)).symm

/-- **Morphisms from an object placed in the lowest degree are chain maps.** If a cochain complex
`K` vanishes in degrees `< n`, every morphism of the derived category from an object `A` placed in
degree `n` to `K` is given by a chain map: it is determined by the morphism `A ⟶ Hⁿ(K)` it induces,
and `Hⁿ(K)` is the kernel of `Kⁿ ⟶ Kⁿ⁺¹`. -/
theorem exists_singleFunctorIsoCompQ_hom_app_comp_Q_map_eq (K : CochainComplex C ℤ) {n : ℤ}
    [K.IsStrictlyGE n] {A : C} (f : (singleFunctor C n).obj A ⟶ Q.obj K) :
    ∃ c : (HomologicalComplex.single C (.up ℤ) n).obj A ⟶ K,
      (singleFunctorIsoCompQ C n).hom.app A ≫ Q.map c = f := by
  have : IsIso (K.homologyπ n) := K.isIso_homologyπ (n - 1) n (by simp)
    ((K.isZero_of_isStrictlyGE n (n - 1)).eq_of_src _ _)
  let e := (singleFunctorIsoCompQ C n).hom.app A
  let η := homologyFunctorFactors C n
  obtain ⟨c, hc⟩ := CochainComplex.exists_homologyMap_eq_comp_homologyπ (L := K) (n := n)
    ((HomologicalComplex.singleObjHomologySelfIso _ n A).inv ≫ η.inv.app _ ≫
      (homologyFunctor C n).map (inv e ≫ f) ≫ η.hom.app K ≫ inv (K.homologyπ n))
  refine ⟨c, hom_ext_of_isLE_of_isGE (q := n) ?_⟩
  suffices (homologyFunctor C n).map (Q.map c) = (homologyFunctor C n).map (inv e ≫ f) by
    rw [Functor.map_comp, this, ← Functor.map_comp, IsIso.hom_inv_id_assoc]
  rw [← cancel_mono (η.hom.app K)]
  refine (homologyFunctorFactors_hom_naturality c n).trans ?_
  rw [hc]
  simp [η]

end DerivedCategory
