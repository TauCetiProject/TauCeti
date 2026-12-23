/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.DerivedCategory.Totalization
public import TauCeti.Algebra.Homology.MixedComplex.NegativeCyclic.HomologySequence
public import TauCeti.Algebra.Homology.MixedComplex.Periodic.Periodicity

/-!
# The SBI sequences on the derived category of mixed complexes

The maps of Connes' `SBI` sequence and of its analogue for negative cyclic homology are natural in
the mixed complex, so they are natural transformations between functors on the derived category of
mixed complexes (`TauCeti.MixedComplex.DerivedCategory`). Naturality holds for all morphisms of the
derived category, including those that do not come from a morphism of mixed complexes.

Let `C` be an abelian category with countable coproducts in which colimits indexed by `ℕ` are exact.
For every object `X` of the derived category of mixed complexes in `C`, the sequence

* `⋯ ⟶ HH_n X ⟶ HC_n X ⟶ HC_{n - 2} X ⟶ HH_{n - 1} X ⟶ ⋯`, with maps `I`, `S` and `B`,

is exact. As a consequence, an object with vanishing cyclic homology is zero.

For every object `X` of the derived category of mixed complexes of modules over a ring, the sequence

* `⋯ ⟶ HH_{n - 1} X ⟶ HC⁻_n X ⟶ HC⁻_{n - 2} X ⟶ HH_{n - 2} X ⟶ ⋯`, with maps `B`, `u` and `P`,

is exact, and `u : HP_n X ⟶ HP_{n - 2} X` is an isomorphism.

## Main definitions

* `TauCeti.MixedComplex.DerivedCategory.cyclicHomologyI`, `cyclicHomologyS`,
  `cyclicHomologyB`: the maps of the `SBI` sequence.
* `TauCeti.MixedComplex.DerivedCategory.negativeCyclicHomologyB`, `negativeCyclicHomologyU`,
  `negativeCyclicHomologyP`: the maps of the sequence for negative cyclic homology.
* `TauCeti.MixedComplex.DerivedCategory.periodicCyclicHomologyU`: the map
  `u : HP_n ⟶ HP_{n - 2}`, an isomorphism.

## Main results

* `TauCeti.MixedComplex.DerivedCategory.exact_cyclicHomologyI_cyclicHomologyS`,
  `exact_cyclicHomologyS_cyclicHomologyB`, `exact_cyclicHomologyB_cyclicHomologyI`: the exactness
  of the `SBI` sequence.
* `TauCeti.MixedComplex.DerivedCategory.exact_negativeCyclicHomologyB_negativeCyclicHomologyU`,
  `exact_negativeCyclicHomologyU_negativeCyclicHomologyP`,
  `exact_negativeCyclicHomologyP_negativeCyclicHomologyB`: the exactness of the sequence for
  negative cyclic homology.
* `TauCeti.MixedComplex.DerivedCategory.isZero_of_isZero_cyclicHomologyFunctor_obj`: an object with
  vanishing cyclic homology is zero.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984), Theorem 1.6, p. 570.
* M. Hoyois, *The homotopy fixed points of the circle action on Hochschild homology*,
  arXiv:1506.07123v2, §2.
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace MixedComplex

universe w v u

namespace DerivedCategory

section Cyclic

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproductsOfShape ℕ C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]
  [(quasiIso C).HasLocalization.{w}] (n : ℤ)

/-- The map `I : HH_n ⟶ HC_n` on the derived category of mixed complexes, induced by the inclusion
of the `u ^ 0`-column. -/
noncomputable def cyclicHomologyI : homologyFunctor C n ⟶ cyclicHomologyFunctor C n :=
  homologyFunctorOfMap (Functor.whiskerRight (toCyclicNatTrans C) _)

/-- The map `S : HC_n ⟶ HC_{n - 2}` on the derived category of mixed complexes, induced by
multiplication by `u`. -/
noncomputable def cyclicHomologyS :
    cyclicHomologyFunctor C n ⟶ cyclicHomologyFunctor C (n - 2) :=
  homologyFunctorOfMap
    { app M := M.cyclicHomologyS n
      naturality _ _ f := (cyclicHomologyS_naturality f n).symm }

/-- The map `B : HC_{n - 2} ⟶ HH_{n - 1}` on the derived category of mixed complexes, induced by
Connes' operator. -/
noncomputable def cyclicHomologyB :
    cyclicHomologyFunctor C (n - 2) ⟶ homologyFunctor C (n - 1) :=
  homologyFunctorOfMap
    { app M := M.cyclicHomologyB n
      naturality _ _ f := (cyclicHomologyB_naturality f n).symm }

variable {C}

/-- On mixed complexes, `I` is induced by the inclusion of the `u ^ 0`-column. -/
@[reassoc (attr := simp)]
lemma cyclicHomologyI_app_Q_obj (M : MixedComplex C) :
    (cyclicHomologyI C n).app ((Q C).obj M) =
      (homologyFunctorOfFactors (forgetLocalizerMorphism C) n).hom.app M ≫
        HomologicalComplex.homologyMap M.toCyclic n ≫
          (homologyFunctorOfFactors (cyclicLocalizerMorphism C) n).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `S` is the map `S` of Connes' `SBI` sequence. -/
@[reassoc (attr := simp)]
lemma cyclicHomologyS_app_Q_obj (M : MixedComplex C) :
    (cyclicHomologyS C n).app ((Q C).obj M) =
      (homologyFunctorOfFactors (cyclicLocalizerMorphism C) n).hom.app M ≫
        M.cyclicHomologyS n ≫
          (homologyFunctorOfFactors (cyclicLocalizerMorphism C) (n - 2)).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `B` is the map `B` of Connes' `SBI` sequence. -/
@[reassoc (attr := simp)]
lemma cyclicHomologyB_app_Q_obj (M : MixedComplex C) :
    (cyclicHomologyB C n).app ((Q C).obj M) =
      (homologyFunctorOfFactors (cyclicLocalizerMorphism C) (n - 2)).hom.app M ≫
        M.cyclicHomologyB n ≫
          (homologyFunctorOfFactors (forgetLocalizerMorphism C) (n - 1)).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

variable (X : DerivedCategory C)

@[reassoc (attr := simp)]
lemma cyclicHomologyI_app_cyclicHomologyS_app :
    (cyclicHomologyI C n).app X ≫ (cyclicHomologyS C n).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ M.homologyMap_toCyclic_cyclicHomologyS n) X

@[reassoc (attr := simp)]
lemma cyclicHomologyS_app_cyclicHomologyB_app :
    (cyclicHomologyS C n).app X ≫ (cyclicHomologyB C n).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ M.cyclicHomologyS_cyclicHomologyB n) X

@[reassoc (attr := simp)]
lemma cyclicHomologyB_app_cyclicHomologyI_app :
    (cyclicHomologyB C n).app X ≫ (cyclicHomologyI C (n - 1)).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ M.cyclicHomologyB_homologyMap_toCyclic n) X

/-- The `SBI` sequence of an object of the derived category is exact at `HC_n`. -/
lemma exact_cyclicHomologyI_cyclicHomologyS :
    (ShortComplex.mk _ _ (cyclicHomologyI_app_cyclicHomologyS_app n X)).Exact :=
  exact_homologyFunctorOfMap_app _ _ (fun M ↦ M.homologyMap_toCyclic_cyclicHomologyS n)
    (fun M ↦ M.exact_homologyMap_toCyclic_cyclicHomologyS n) X

/-- The `SBI` sequence of an object of the derived category is exact at `HC_{n - 2}`. -/
lemma exact_cyclicHomologyS_cyclicHomologyB :
    (ShortComplex.mk _ _ (cyclicHomologyS_app_cyclicHomologyB_app n X)).Exact :=
  exact_homologyFunctorOfMap_app _ _ (fun M ↦ M.cyclicHomologyS_cyclicHomologyB n)
    (fun M ↦ M.exact_cyclicHomologyS_cyclicHomologyB n) X

/-- The `SBI` sequence of an object of the derived category is exact at `HH_{n - 1}`. -/
lemma exact_cyclicHomologyB_cyclicHomologyI :
    (ShortComplex.mk _ _ (cyclicHomologyB_app_cyclicHomologyI_app n X)).Exact :=
  exact_homologyFunctorOfMap_app _ _ (fun M ↦ M.cyclicHomologyB_homologyMap_toCyclic n)
    (fun M ↦ M.exact_cyclicHomologyB_homologyMap_toCyclic n) X

variable {X} in
/-- An object of the derived category of mixed complexes with vanishing cyclic homology is zero:
by the `SBI` sequence, its `b`-homology vanishes. -/
theorem isZero_of_isZero_cyclicHomologyFunctor_obj
    (h : ∀ n, IsZero ((cyclicHomologyFunctor C n).obj X)) : IsZero X :=
  X.isZero_iff_isZero_homologyFunctor_obj.2 fun n ↦ by
    obtain ⟨m, rfl⟩ : ∃ m, n = m - 1 := ⟨n + 1, by omega⟩
    exact (exact_cyclicHomologyB_cyclicHomologyI m X).isZero_of_both_zeros
      ((h _).eq_of_src _ _) ((h _).eq_of_tgt _ _)

end Cyclic

section Module

variable (R : Type u) [Ring R] (n : ℤ)

/-- Multiplication by `u` on the periodic cyclic homology of mixed complexes, as a natural
transformation. -/
private noncomputable def periodicCyclicHomologyUNatTrans :
    (periodicCyclicLocalizerMorphism.{v} R).functor ⋙ HomologicalComplex.homologyFunctor _ _ n ⟶
      (periodicCyclicLocalizerMorphism R).functor ⋙
        HomologicalComplex.homologyFunctor _ _ (n - 2) where
  app M := M.periodicCyclicHomologyU n
  naturality _ _ f := (periodicCyclicHomologyU_naturality f n).symm

variable [(quasiIso (ModuleCat.{v} R)).HasLocalization.{w}]

/-- The map `B : HH_{n - 1} ⟶ HC⁻_n` on the derived category of mixed complexes of modules, induced
by Connes' operator. -/
noncomputable def negativeCyclicHomologyB :
    homologyFunctor (ModuleCat.{v} R) (n - 1) ⟶ negativeCyclicHomologyFunctor R n :=
  homologyFunctorOfMap
    { app M := M.negativeCyclicHomologyB n
      naturality _ _ f := (negativeCyclicHomologyB_naturality f n).symm }

/-- The map `u : HC⁻_n ⟶ HC⁻_{n - 2}` on the derived category of mixed complexes of modules. -/
noncomputable def negativeCyclicHomologyU :
    negativeCyclicHomologyFunctor.{w, v} R n ⟶ negativeCyclicHomologyFunctor R (n - 2) :=
  homologyFunctorOfMap
    { app M := M.negativeCyclicHomologyU n
      naturality _ _ f := (negativeCyclicHomologyU_naturality f n).symm }

/-- The map `P : HC⁻_n ⟶ HH_n` on the derived category of mixed complexes of modules, induced by the
projection onto the `u ^ 0`-coefficient. -/
noncomputable def negativeCyclicHomologyP :
    negativeCyclicHomologyFunctor.{w, v} R n ⟶ homologyFunctor (ModuleCat.{v} R) n :=
  homologyFunctorOfMap
    { app M := HomologicalComplex.homologyMap M.fromNegativeCyclic n
      naturality _ _ f := by
        simp only [← fromNegativeCyclicNatTrans_app]
        exact (Functor.whiskerRight (fromNegativeCyclicNatTrans _)
          (HomologicalComplex.homologyFunctor _ _ n)).naturality f }

/-- The map `u : HP_n ⟶ HP_{n - 2}` on the derived category of mixed complexes of modules. -/
noncomputable def periodicCyclicHomologyU :
    periodicCyclicHomologyFunctor.{w, v} R n ⟶ periodicCyclicHomologyFunctor R (n - 2) :=
  homologyFunctorOfMap (periodicCyclicHomologyUNatTrans R n)

variable {R}

/-- On mixed complexes, `B : HH_{n - 1} ⟶ HC⁻_n` is the connecting map of the sequence for negative
cyclic homology. -/
@[reassoc (attr := simp)]
lemma negativeCyclicHomologyB_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (negativeCyclicHomologyB R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (forgetLocalizerMorphism _) (n - 1)).hom.app M ≫
        M.negativeCyclicHomologyB n ≫
          (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) n).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `u : HC⁻_n ⟶ HC⁻_{n - 2}` is induced by multiplication by `u`. -/
@[reassoc (attr := simp)]
lemma negativeCyclicHomologyU_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (negativeCyclicHomologyU R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) n).hom.app M ≫
        M.negativeCyclicHomologyU n ≫
          (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) (n - 2)).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `P : HC⁻_n ⟶ HH_n` is induced by the projection onto the
`u ^ 0`-coefficient. -/
@[reassoc (attr := simp)]
lemma negativeCyclicHomologyP_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (negativeCyclicHomologyP R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) n).hom.app M ≫
        HomologicalComplex.homologyMap M.fromNegativeCyclic n ≫
          (homologyFunctorOfFactors (forgetLocalizerMorphism _) n).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `u : HP_n ⟶ HP_{n - 2}` is induced by multiplication by `u`. -/
@[reassoc (attr := simp)]
lemma periodicCyclicHomologyU_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (periodicCyclicHomologyU R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (periodicCyclicLocalizerMorphism R) n).hom.app M ≫
        M.periodicCyclicHomologyU n ≫
          (homologyFunctorOfFactors (periodicCyclicLocalizerMorphism R) (n - 2)).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- **Periodicity of periodic cyclic homology** on the derived category of mixed complexes of
modules: `u : HP_n ⟶ HP_{n - 2}` is an isomorphism. -/
instance : IsIso (periodicCyclicHomologyU.{w, v} R n) := by
  have (M : MixedComplex (ModuleCat.{v} R)) : IsIso ((periodicCyclicHomologyUNatTrans R n).app M) :=
    inferInstanceAs (IsIso (M.periodicCyclicHomologyU n))
  have := NatIso.isIso_of_isIso_app (periodicCyclicHomologyUNatTrans.{v} R n)
  exact inferInstanceAs (IsIso (homologyFunctorOfMap _))

variable (X : DerivedCategory (ModuleCat.{v} R))

@[reassoc (attr := simp)]
lemma negativeCyclicHomologyB_app_negativeCyclicHomologyU_app :
    (negativeCyclicHomologyB R n).app X ≫ (negativeCyclicHomologyU R n).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ M.negativeCyclicHomologyB_negativeCyclicHomologyU n) X

@[reassoc (attr := simp)]
lemma negativeCyclicHomologyU_app_negativeCyclicHomologyP_app :
    (negativeCyclicHomologyU R n).app X ≫ (negativeCyclicHomologyP R (n - 2)).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ M.negativeCyclicHomologyU_homologyMap_fromNegativeCyclic n) X

@[reassoc (attr := simp)]
lemma negativeCyclicHomologyP_app_negativeCyclicHomologyB_app :
    (negativeCyclicHomologyP R (n - 1)).app X ≫ (negativeCyclicHomologyB R n).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ M.homologyMap_fromNegativeCyclic_negativeCyclicHomologyB n) X

/-- The sequence for negative cyclic homology is exact at `HC⁻_n`. -/
lemma exact_negativeCyclicHomologyB_negativeCyclicHomologyU :
    (ShortComplex.mk _ _ (negativeCyclicHomologyB_app_negativeCyclicHomologyU_app n X)).Exact :=
  exact_homologyFunctorOfMap_app _ _
    (fun M ↦ M.negativeCyclicHomologyB_negativeCyclicHomologyU n)
    (fun M ↦ M.exact_negativeCyclicHomologyB_negativeCyclicHomologyU n) X

/-- The sequence for negative cyclic homology is exact at `HC⁻_{n - 2}`. -/
lemma exact_negativeCyclicHomologyU_negativeCyclicHomologyP :
    (ShortComplex.mk _ _ (negativeCyclicHomologyU_app_negativeCyclicHomologyP_app n X)).Exact :=
  exact_homologyFunctorOfMap_app _ _
    (fun M ↦ M.negativeCyclicHomologyU_homologyMap_fromNegativeCyclic n)
    (fun M ↦ M.exact_negativeCyclicHomologyU_homologyMap_fromNegativeCyclic n) X

/-- The sequence for negative cyclic homology is exact at `HH_{n - 1}`. -/
lemma exact_negativeCyclicHomologyP_negativeCyclicHomologyB :
    (ShortComplex.mk _ _ (negativeCyclicHomologyP_app_negativeCyclicHomologyB_app n X)).Exact :=
  exact_homologyFunctorOfMap_app _ _
    (fun M ↦ M.homologyMap_fromNegativeCyclic_negativeCyclicHomologyB n)
    (fun M ↦ M.exact_homologyMap_fromNegativeCyclic_negativeCyclicHomologyB n) X

end Module

end DerivedCategory

end MixedComplex

end TauCeti
