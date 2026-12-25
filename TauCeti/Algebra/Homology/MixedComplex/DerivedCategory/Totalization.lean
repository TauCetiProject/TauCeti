/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.MixedComplex.Cyclic.QuasiIso
public import TauCeti.Algebra.Homology.MixedComplex.DerivedCategory.Basic
public import TauCeti.Algebra.Homology.MixedComplex.Periodic.QuasiIso

/-!
# Totalizations on the derived category of mixed complexes

The cyclic complex `CC`, the negative cyclic complex `CC⁻` and the periodic cyclic complex `CP` of a
mixed complex are invariant under quasi-isomorphism. They therefore factor through the derived
category of mixed complexes (`TauCeti.MixedComplex.DerivedCategory`), with values in chain
complexes up to quasi-isomorphism, and cyclic homology `HC_n`, negative cyclic homology `HC⁻_n` and
periodic cyclic homology `HP_n` are functors on it. A morphism of the derived category, which need
not come from a morphism of mixed complexes, thus induces maps on all three theories.

For `CC` this holds in every abelian category with countable coproducts in which colimits indexed
by `ℕ` are exact, for `CC⁻` and `CP`, which involve infinite products, it is stated for modules
over a ring.

## Main definitions

* `TauCeti.MixedComplex.DerivedCategory.cyclicFunctor`, `negativeCyclicFunctor`,
  `periodicCyclicFunctor`: the three totalizations, as functors from the derived category of mixed
  complexes to chain complexes up to quasi-isomorphism.
* `TauCeti.MixedComplex.DerivedCategory.cyclicHomologyFunctor`, `negativeCyclicHomologyFunctor`,
  `periodicCyclicHomologyFunctor`: `HC_n`, `HC⁻_n` and `HP_n` on the derived category.

## References

* B. Keller, *Invariance and localization for cyclic homology of DG algebras*, J. Pure Appl.
  Algebra 123 (1998), §§2.2-2.4.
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

/-- The cyclic complex `CC` preserves quasi-isomorphisms. -/
noncomputable abbrev cyclicLocalizerMorphism :
    LocalizerMorphism (quasiIso C) (HomologicalComplex.quasiIso C (ComplexShape.down ℤ)) where
  functor := MixedComplex.cyclicFunctor C
  map _ _ _ hf := quasiIso_cyclicMap hf

variable [(quasiIso C).HasLocalization.{w}]

/-- Cyclic homology `HC_n` on the derived category of mixed complexes. -/
noncomputable abbrev cyclicHomologyFunctor (n : ℤ) : DerivedCategory C ⥤ C :=
  homologyFunctorOf (cyclicLocalizerMorphism C) n

variable [(HomologicalComplex.quasiIso C (ComplexShape.down ℤ)).HasLocalization]

/-- The cyclic complex `CC` on the derived category of mixed complexes, as a chain complex up to
quasi-isomorphism. -/
noncomputable abbrev cyclicFunctor :
    DerivedCategory C ⥤ HomologicalComplexUpToQuasiIso C (ComplexShape.down ℤ) :=
  (cyclicLocalizerMorphism C).localizedFunctor (Q C) HomologicalComplexUpToQuasiIso.Q

/-- On mixed complexes, the derived `cyclicFunctor` is the cyclic complex. -/
noncomputable abbrev cyclicFunctorFactors :
    Q C ⋙ cyclicFunctor C ≅ MixedComplex.cyclicFunctor C ⋙ HomologicalComplexUpToQuasiIso.Q :=
  localizedFunctorFactors (cyclicLocalizerMorphism C)

end Cyclic

section Module

variable (R : Type u) [Ring R]

/-- The negative cyclic complex `CC⁻` of mixed complexes of modules preserves
quasi-isomorphisms. -/
noncomputable abbrev negativeCyclicLocalizerMorphism :
    LocalizerMorphism (quasiIso (ModuleCat.{v} R))
      (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.down ℤ)) where
  functor := MixedComplex.negativeCyclicFunctor _
  map _ _ _ hf := quasiIso_negativeCyclicMap hf

/-- The periodic cyclic complex `CP` of mixed complexes of modules preserves
quasi-isomorphisms. -/
noncomputable abbrev periodicCyclicLocalizerMorphism :
    LocalizerMorphism (quasiIso (ModuleCat.{v} R))
      (HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.down ℤ)) where
  functor := MixedComplex.periodicCyclicFunctor _
  map _ _ _ hf := quasiIso_periodicCyclicMap hf

variable [(quasiIso (ModuleCat.{v} R)).HasLocalization.{w}]

/-- Negative cyclic homology `HC⁻_n` on the derived category of mixed complexes of modules. -/
noncomputable abbrev negativeCyclicHomologyFunctor (n : ℤ) :
    DerivedCategory (ModuleCat.{v} R) ⥤ ModuleCat.{v} R :=
  homologyFunctorOf (negativeCyclicLocalizerMorphism R) n

/-- Periodic cyclic homology `HP_n` on the derived category of mixed complexes of modules. -/
noncomputable abbrev periodicCyclicHomologyFunctor (n : ℤ) :
    DerivedCategory (ModuleCat.{v} R) ⥤ ModuleCat.{v} R :=
  homologyFunctorOf (periodicCyclicLocalizerMorphism R) n

variable [(HomologicalComplex.quasiIso (ModuleCat.{v} R) (ComplexShape.down ℤ)).HasLocalization]

/-- The negative cyclic complex `CC⁻` on the derived category of mixed complexes of modules, as a
chain complex up to quasi-isomorphism. -/
noncomputable abbrev negativeCyclicFunctor : DerivedCategory (ModuleCat.{v} R) ⥤
    HomologicalComplexUpToQuasiIso (ModuleCat.{v} R) (ComplexShape.down ℤ) :=
  (negativeCyclicLocalizerMorphism R).localizedFunctor (Q _) HomologicalComplexUpToQuasiIso.Q

/-- On mixed complexes, the derived `negativeCyclicFunctor` is the negative cyclic complex. -/
noncomputable abbrev negativeCyclicFunctorFactors :
    Q _ ⋙ negativeCyclicFunctor.{w, v} R ≅
      MixedComplex.negativeCyclicFunctor _ ⋙ HomologicalComplexUpToQuasiIso.Q :=
  localizedFunctorFactors (negativeCyclicLocalizerMorphism R)

/-- The periodic cyclic complex `CP` on the derived category of mixed complexes of modules, as a
chain complex up to quasi-isomorphism. -/
noncomputable abbrev periodicCyclicFunctor : DerivedCategory (ModuleCat.{v} R) ⥤
    HomologicalComplexUpToQuasiIso (ModuleCat.{v} R) (ComplexShape.down ℤ) :=
  (periodicCyclicLocalizerMorphism R).localizedFunctor (Q _) HomologicalComplexUpToQuasiIso.Q

/-- On mixed complexes, the derived `periodicCyclicFunctor` is the periodic cyclic complex. -/
noncomputable abbrev periodicCyclicFunctorFactors :
    Q _ ⋙ periodicCyclicFunctor.{w, v} R ≅
      MixedComplex.periodicCyclicFunctor _ ⋙ HomologicalComplexUpToQuasiIso.Q :=
  localizedFunctorFactors (periodicCyclicLocalizerMorphism R)

end Module

end DerivedCategory

end MixedComplex

end TauCeti
