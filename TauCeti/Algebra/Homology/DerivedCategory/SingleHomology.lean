/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Homology of morphisms into objects placed in one degree

Let `C` be an abelian category, `K` a cochain complex in `C` and `f : K ⟶ M[-n]` a morphism of
complexes to an object `M` placed in degree `n`. The morphism `Hⁿ(K) ⟶ Hⁿ(M[-n]) ≅ M` which `f`
induces on homology in the derived category is computed on cycles by `f` itself
(`DerivedCategory.homologyπ_comp_homologyFunctor_map_single`). For instance, a morphism to a module
in degree zero induces on `H⁰` the map sending the class of a cocycle `z` to `f z`.

The identification of the cohomology of `M[-n]` in degree `n` with `M` used here,
`DerivedCategory.singleFunctorCompHomologyFunctorIso`, is that of the single complex under
`DerivedCategory.homologyFunctorFactors`
(`DerivedCategory.singleFunctorCompHomologyFunctorIso_hom_app`).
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

end DerivedCategory
