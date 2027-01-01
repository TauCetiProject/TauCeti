/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.DerivedCategory.Totalization
public import TauCeti.Algebra.Homology.MixedComplex.NormSequence

/-!
# The SBI and norm sequences on the derived category of mixed complexes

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

is exact, and `u : HP_n X ⟶ HP_{n - 2} X` is an isomorphism. The three theories are related by the
norm sequence

* `⋯ ⟶ HC_{n - 1} X ⟶ HC⁻_n X ⟶ HP_n X ⟶ HC_{n - 2} X ⟶ ⋯`,

which is exact as well.

## Main definitions

* `TauCeti.MixedComplex.DerivedCategory.cyclicHomologyI`, `cyclicHomologyS`,
  `cyclicHomologyB`: the maps of the `SBI` sequence.
* `TauCeti.MixedComplex.DerivedCategory.negativeCyclicHomologyB`, `negativeCyclicHomologyU`,
  `negativeCyclicHomologyP`: the maps of the sequence for negative cyclic homology.
* `TauCeti.MixedComplex.DerivedCategory.periodicCyclicHomologyU`: the map
  `u : HP_n ⟶ HP_{n - 2}`, an isomorphism.
* `TauCeti.MixedComplex.DerivedCategory.cyclicHomologyNorm`,
  `negativeCyclicToPeriodicCyclicHomology`, `periodicCyclicHomologyPrincipalPart`: the maps
  of the norm sequence.

## Main results

* `TauCeti.MixedComplex.DerivedCategory.exact_cyclicHomologyI_cyclicHomologyS`,
  `exact_cyclicHomologyS_cyclicHomologyB`, `exact_cyclicHomologyB_cyclicHomologyI`: the exactness
  of the `SBI` sequence.
* `TauCeti.MixedComplex.DerivedCategory.exact_negativeCyclicHomologyB_negativeCyclicHomologyU`,
  `exact_negativeCyclicHomologyU_negativeCyclicHomologyP`,
  `exact_negativeCyclicHomologyP_negativeCyclicHomologyB`: the exactness of the sequence for
  negative cyclic homology.
* `TauCeti.MixedComplex.DerivedCategory`:
  `exact_cyclicHomologyNorm_negativeCyclicToPeriodicCyclicHomology`,
  `exact_negativeCyclicToPeriodicCyclicHomology_periodicCyclicHomologyPrincipalPart`,
  `exact_periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm`: the exactness of the norm
  sequence.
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
@[simp, reassoc]
lemma cyclicHomologyI_app_Q_obj (M : MixedComplex C) :
    (cyclicHomologyI C n).app ((Q C).obj M) =
      (homologyFunctorOfFactors (forgetLocalizerMorphism C) n).hom.app M ≫
        HomologicalComplex.homologyMap M.toCyclic n ≫
          (homologyFunctorOfFactors (cyclicLocalizerMorphism C) n).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `S` is the map `S` of Connes' `SBI` sequence. -/
@[simp, reassoc]
lemma cyclicHomologyS_app_Q_obj (M : MixedComplex C) :
    (cyclicHomologyS C n).app ((Q C).obj M) =
      (homologyFunctorOfFactors (cyclicLocalizerMorphism C) n).hom.app M ≫
        M.cyclicHomologyS n ≫
          (homologyFunctorOfFactors (cyclicLocalizerMorphism C) (n - 2)).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `B` is the map `B` of Connes' `SBI` sequence. -/
@[simp, reassoc]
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

variable (R : Type u) [Ring R] [(quasiIso (ModuleCat.{v} R)).HasLocalization.{w}] (n : ℤ)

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
  homologyFunctorOfMap (Functor.whiskerRight (fromNegativeCyclicNatTrans _) _)

/-- The map `u : HP_n ⟶ HP_{n - 2}` on the derived category of mixed complexes of modules. -/
noncomputable def periodicCyclicHomologyU :
    periodicCyclicHomologyFunctor.{w, v} R n ⟶ periodicCyclicHomologyFunctor R (n - 2) :=
  homologyFunctorOfMap (periodicCyclicHomologyUNatTrans _ n)

variable {R}

/-- On mixed complexes, `B : HH_{n - 1} ⟶ HC⁻_n` is the connecting map of the sequence for negative
cyclic homology. -/
@[simp, reassoc]
lemma negativeCyclicHomologyB_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (negativeCyclicHomologyB R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (forgetLocalizerMorphism _) (n - 1)).hom.app M ≫
        M.negativeCyclicHomologyB n ≫
          (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) n).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `u : HC⁻_n ⟶ HC⁻_{n - 2}` is induced by multiplication by `u`. -/
@[simp, reassoc]
lemma negativeCyclicHomologyU_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (negativeCyclicHomologyU R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) n).hom.app M ≫
        M.negativeCyclicHomologyU n ≫
          (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) (n - 2)).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `P : HC⁻_n ⟶ HH_n` is induced by the projection onto the
`u ^ 0`-coefficient. -/
@[simp, reassoc]
lemma negativeCyclicHomologyP_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (negativeCyclicHomologyP R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) n).hom.app M ≫
        HomologicalComplex.homologyMap M.fromNegativeCyclic n ≫
          (homologyFunctorOfFactors (forgetLocalizerMorphism _) n).inv.app M :=
  (homologyFunctorOfMap_app_Q_obj _ M).trans (congrArg (fun f ↦ _ ≫ f ≫ _)
    (whiskerRight_fromNegativeCyclicNatTrans_homologyFunctor_app M n))

/-- On mixed complexes, `u : HP_n ⟶ HP_{n - 2}` is induced by multiplication by `u`. -/
@[simp, reassoc]
lemma periodicCyclicHomologyU_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (periodicCyclicHomologyU R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (periodicCyclicLocalizerMorphism R) n).hom.app M ≫
        M.periodicCyclicHomologyU n ≫
          (homologyFunctorOfFactors (periodicCyclicLocalizerMorphism R) (n - 2)).inv.app M :=
  (homologyFunctorOfMap_app_Q_obj _ M).trans
    (congrArg (fun f ↦ _ ≫ f ≫ _) (periodicCyclicHomologyUNatTrans_app M n))

/-- **Periodicity of periodic cyclic homology** on the derived category of mixed complexes of
modules: `u : HP_n ⟶ HP_{n - 2}` is an isomorphism. -/
instance : IsIso (periodicCyclicHomologyU.{w, v} R n) := by
  rw [periodicCyclicHomologyU]
  infer_instance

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
    (fun M ↦ by
      rw [whiskerRight_fromNegativeCyclicNatTrans_homologyFunctor_app]
      exact M.negativeCyclicHomologyU_homologyMap_fromNegativeCyclic n) X

@[reassoc (attr := simp)]
lemma negativeCyclicHomologyP_app_negativeCyclicHomologyB_app :
    (negativeCyclicHomologyP R (n - 1)).app X ≫ (negativeCyclicHomologyB R n).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ by
      rw [whiskerRight_fromNegativeCyclicNatTrans_homologyFunctor_app]
      exact M.homologyMap_fromNegativeCyclic_negativeCyclicHomologyB n) X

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
    (fun M ↦ by
      rw [whiskerRight_fromNegativeCyclicNatTrans_homologyFunctor_app]
      exact M.negativeCyclicHomologyU_homologyMap_fromNegativeCyclic n)
    (fun M ↦ by
      simp only [whiskerRight_fromNegativeCyclicNatTrans_homologyFunctor_app]
      exact M.exact_negativeCyclicHomologyU_homologyMap_fromNegativeCyclic n) X

/-- The sequence for negative cyclic homology is exact at `HH_{n - 1}`. -/
lemma exact_negativeCyclicHomologyP_negativeCyclicHomologyB :
    (ShortComplex.mk _ _ (negativeCyclicHomologyP_app_negativeCyclicHomologyB_app n X)).Exact :=
  exact_homologyFunctorOfMap_app _ _
    (fun M ↦ by
      rw [whiskerRight_fromNegativeCyclicNatTrans_homologyFunctor_app]
      exact M.homologyMap_fromNegativeCyclic_negativeCyclicHomologyB n)
    (fun M ↦ by
      simp only [whiskerRight_fromNegativeCyclicNatTrans_homologyFunctor_app]
      exact M.exact_homologyMap_fromNegativeCyclic_negativeCyclicHomologyB n) X

/-! ### The norm sequence -/

variable (R)

/-- The norm map `HC_m ⟶ HC⁻_n`, where `n = m + 1`, on the derived category of mixed complexes of
modules, induced by Connes' operator. -/
noncomputable def cyclicHomologyNorm (m n : ℤ) (h : m + 1 = n) :
    cyclicHomologyFunctor (ModuleCat.{v} R) m ⟶ negativeCyclicHomologyFunctor R n :=
  homologyFunctorOfMap
    { app M := M.cyclicHomologyNorm m n h
      naturality _ _ f := (cyclicHomologyNorm_naturality f _ _ _).symm }

/-- The canonical map `HC⁻_n ⟶ HP_n` on the derived category of mixed complexes of modules. -/
noncomputable def negativeCyclicToPeriodicCyclicHomology :
    negativeCyclicHomologyFunctor.{w, v} R n ⟶ periodicCyclicHomologyFunctor R n :=
  homologyFunctorOfMap
    { app M := HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic n
      naturality _ _ f := homologyMap_negativeCyclicToPeriodicCyclic_naturality f n }

/-- The map `HP_n ⟶ HC_{n - 2}` on the derived category of mixed complexes of modules, induced by
the principal part of Laurent series. -/
noncomputable def periodicCyclicHomologyPrincipalPart :
    periodicCyclicHomologyFunctor.{w, v} R n ⟶ cyclicHomologyFunctor (ModuleCat.{v} R) (n - 2) :=
  homologyFunctorOfMap
    { app M := M.periodicCyclicHomologyPrincipalPart n
      naturality _ _ f := (periodicCyclicHomologyPrincipalPart_naturality f n).symm }

variable {R}

/-- On mixed complexes, the norm map is the connecting map of the norm sequence. -/
@[simp, reassoc]
lemma cyclicHomologyNorm_app_Q_obj {m n : ℤ} (h : m + 1 = n) (M : MixedComplex (ModuleCat.{v} R)) :
    (cyclicHomologyNorm R m n h).app ((Q _).obj M) =
      (homologyFunctorOfFactors (cyclicLocalizerMorphism _) m).hom.app M ≫
        M.cyclicHomologyNorm m n h ≫
          (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) n).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `HC⁻_n ⟶ HP_n` is induced by the inclusion `CC⁻(M) ⟶ CP(M)`. -/
@[simp, reassoc]
lemma negativeCyclicToPeriodicCyclicHomology_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (negativeCyclicToPeriodicCyclicHomology R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (negativeCyclicLocalizerMorphism R) n).hom.app M ≫
        HomologicalComplex.homologyMap M.negativeCyclicToPeriodicCyclic n ≫
          (homologyFunctorOfFactors (periodicCyclicLocalizerMorphism R) n).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

/-- On mixed complexes, `HP_n ⟶ HC_{n - 2}` is induced by the principal part of Laurent series. -/
@[simp, reassoc]
lemma periodicCyclicHomologyPrincipalPart_app_Q_obj (M : MixedComplex (ModuleCat.{v} R)) :
    (periodicCyclicHomologyPrincipalPart R n).app ((Q _).obj M) =
      (homologyFunctorOfFactors (periodicCyclicLocalizerMorphism R) n).hom.app M ≫
        M.periodicCyclicHomologyPrincipalPart n ≫
          (homologyFunctorOfFactors (cyclicLocalizerMorphism _) (n - 2)).inv.app M :=
  homologyFunctorOfMap_app_Q_obj _ M

@[reassoc (attr := simp)]
lemma cyclicHomologyNorm_app_negativeCyclicToPeriodicCyclicHomology_app {m n : ℤ} (h : m + 1 = n) :
    (cyclicHomologyNorm R m n h).app X ≫
      (negativeCyclicToPeriodicCyclicHomology R n).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ M.cyclicHomologyNorm_homologyMap_negativeCyclicToPeriodicCyclic m n h) X

@[reassoc (attr := simp)]
lemma negativeCyclicToPeriodicCyclicHomology_app_periodicCyclicHomologyPrincipalPart_app :
    (negativeCyclicToPeriodicCyclicHomology R n).app X ≫
      (periodicCyclicHomologyPrincipalPart R n).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ M.homologyMap_negativeCyclicToPeriodicCyclic_principalPart n) X

@[reassoc (attr := simp)]
lemma periodicCyclicHomologyPrincipalPart_app_cyclicHomologyNorm_app :
    (periodicCyclicHomologyPrincipalPart R n).app X ≫
      (cyclicHomologyNorm R (n - 2) (n - 1) (by omega)).app X = 0 :=
  homologyFunctorOfMap_app_comp_homologyFunctorOfMap_app_eq_zero _ _
    (fun M ↦ M.periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm n) X

/-- The norm sequence of an object of the derived category is exact at `HC⁻_n`. -/
lemma exact_cyclicHomologyNorm_negativeCyclicToPeriodicCyclicHomology {m n : ℤ} (h : m + 1 = n) :
    (ShortComplex.mk _ _
      (cyclicHomologyNorm_app_negativeCyclicToPeriodicCyclicHomology_app X h)).Exact :=
  exact_homologyFunctorOfMap_app _ _
    (fun M ↦ M.cyclicHomologyNorm_homologyMap_negativeCyclicToPeriodicCyclic m n h)
    (fun M ↦ M.exact_cyclicHomologyNorm_homologyMap_negativeCyclicToPeriodicCyclic m n h) X

/-- The norm sequence of an object of the derived category is exact at `HP_n`. -/
lemma exact_negativeCyclicToPeriodicCyclicHomology_periodicCyclicHomologyPrincipalPart :
    (ShortComplex.mk _ _
      (negativeCyclicToPeriodicCyclicHomology_app_periodicCyclicHomologyPrincipalPart_app
        n X)).Exact :=
  exact_homologyFunctorOfMap_app _ _
    (fun M ↦ M.homologyMap_negativeCyclicToPeriodicCyclic_principalPart n)
    (fun M ↦ M.exact_homologyMap_negativeCyclicToPeriodicCyclic_principalPart n) X

/-- The norm sequence of an object of the derived category is exact at `HC_{n - 2}`. -/
lemma exact_periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm :
    (ShortComplex.mk _ _
      (periodicCyclicHomologyPrincipalPart_app_cyclicHomologyNorm_app n X)).Exact :=
  exact_homologyFunctorOfMap_app _ _
    (fun M ↦ M.periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm n)
    (fun M ↦ M.exact_periodicCyclicHomologyPrincipalPart_cyclicHomologyNorm n) X

end Module

end DerivedCategory

end MixedComplex

end TauCeti
