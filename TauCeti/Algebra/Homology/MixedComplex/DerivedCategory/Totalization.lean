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

In the other direction, a chain complex is a mixed complex with `B = 0`. This also preserves
quasi-isomorphisms and defines the trivial mixed complexes in the derived category. For modules
over a commutative ring `k`, this is restriction of scalars along the augmentation `k[ε]/ε² → k`.

## Main definitions

* `TauCeti.MixedComplex.DerivedCategory.forgetFunctor`, `cyclicFunctor`, `negativeCyclicFunctor`,
  `periodicCyclicFunctor`: the underlying `b`-complex and the three totalizations, as functors from
  the derived category of mixed complexes to chain complexes up to quasi-isomorphism.
* `TauCeti.MixedComplex.DerivedCategory.cyclicHomologyFunctor`, `negativeCyclicHomologyFunctor`,
  `periodicCyclicHomologyFunctor`: `HC_n`, `HC⁻_n` and `HP_n` on the derived category.
* `TauCeti.MixedComplex.DerivedCategory.trivialFunctor`: a chain complex as a mixed complex with
  `B = 0`, up to quasi-isomorphism.
* `TauCeti.MixedComplex.DerivedCategory.trivialFunctorCompForgetFunctorIso`: the underlying
  `b`-complex of a trivial mixed complex is the given complex.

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

universe v u

namespace DerivedCategory

section Trivial

variable (C : Type u) [Category.{v} C] [Preadditive C] [CategoryWithHomology C]

/-- Regarding chain complexes as mixed complexes with `B = 0` preserves quasi-isomorphisms. -/
abbrev ofComplexLocalizerMorphism :
    LocalizerMorphism (HomologicalComplex.quasiIso C (ComplexShape.down ℤ)) (quasiIso C) :=
  .ofEq (F := ofComplex C) rfl

variable [(HomologicalComplex.quasiIso C (ComplexShape.down ℤ)).HasLocalization]

/-- The underlying `b`-complex of an object of the derived category of mixed complexes, as a chain
complex up to quasi-isomorphism. -/
noncomputable abbrev forgetFunctor :
    DerivedCategory C ⥤ HomologicalComplexUpToQuasiIso C (ComplexShape.down ℤ) :=
  (forgetLocalizerMorphism C).localizedFunctor (Q C) HomologicalComplexUpToQuasiIso.Q

/-- On mixed complexes, `forgetFunctor` is the underlying `b`-complex. -/
noncomputable def forgetFunctorFactors :
    Q C ⋙ forgetFunctor C ≅ forget C ⋙ HomologicalComplexUpToQuasiIso.Q :=
  localizedFunctorFactors (forgetLocalizerMorphism C)

/-- A chain complex up to quasi-isomorphism, as an object with `B = 0` of the derived category of
mixed complexes. -/
noncomputable abbrev trivialFunctor :
    HomologicalComplexUpToQuasiIso C (ComplexShape.down ℤ) ⥤ DerivedCategory C :=
  (ofComplexLocalizerMorphism C).localizedFunctor HomologicalComplexUpToQuasiIso.Q (Q C)

/-- On chain complexes, `trivialFunctor` is given by the mixed complexes with `B = 0`. -/
noncomputable def trivialFunctorFactors :
    HomologicalComplexUpToQuasiIso.Q ⋙ trivialFunctor C ≅ ofComplex C ⋙ Q C :=
  Localization.Lifting.iso HomologicalComplexUpToQuasiIso.Q
    (HomologicalComplex.quasiIso C (ComplexShape.down ℤ))
    ((ofComplexLocalizerMorphism C).functor ⋙ Q C) (trivialFunctor C)

/-- The underlying `b`-complex of a trivial mixed complex is the given chain complex. -/
noncomputable def trivialFunctorCompForgetFunctorIso :
    trivialFunctor C ⋙ forgetFunctor C ≅ 𝟭 _ :=
  Localization.liftNatIso HomologicalComplexUpToQuasiIso.Q
    (HomologicalComplex.quasiIso C (ComplexShape.down ℤ))
    (((ofComplexLocalizerMorphism C).functor ⋙ Q C) ⋙ forgetFunctor C)
    HomologicalComplexUpToQuasiIso.Q _ _
    (Functor.isoWhiskerLeft (ofComplex C) (forgetFunctorFactors C))

end Trivial

section Cyclic

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCoproductsOfShape ℕ C]
  [HasColimitsOfShape ℕ C] [HasExactColimitsOfShape ℕ C]

/-- The cyclic complex `CC` preserves quasi-isomorphisms. -/
noncomputable abbrev cyclicLocalizerMorphism :
    LocalizerMorphism (quasiIso C) (HomologicalComplex.quasiIso C (ComplexShape.down ℤ)) where
  functor := MixedComplex.cyclicFunctor C
  map _ _ _ hf := quasiIso_cyclicMap hf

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
noncomputable def cyclicFunctorFactors :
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
noncomputable def negativeCyclicFunctorFactors :
    Q _ ⋙ negativeCyclicFunctor.{v} R ≅
      MixedComplex.negativeCyclicFunctor _ ⋙ HomologicalComplexUpToQuasiIso.Q :=
  localizedFunctorFactors (negativeCyclicLocalizerMorphism R)

/-- The periodic cyclic complex `CP` on the derived category of mixed complexes of modules, as a
chain complex up to quasi-isomorphism. -/
noncomputable abbrev periodicCyclicFunctor : DerivedCategory (ModuleCat.{v} R) ⥤
    HomologicalComplexUpToQuasiIso (ModuleCat.{v} R) (ComplexShape.down ℤ) :=
  (periodicCyclicLocalizerMorphism R).localizedFunctor (Q _) HomologicalComplexUpToQuasiIso.Q

/-- On mixed complexes, the derived `periodicCyclicFunctor` is the periodic cyclic complex. -/
noncomputable def periodicCyclicFunctorFactors :
    Q _ ⋙ periodicCyclicFunctor.{v} R ≅
      MixedComplex.periodicCyclicFunctor _ ⋙ HomologicalComplexUpToQuasiIso.Q :=
  localizedFunctorFactors (periodicCyclicLocalizerMorphism R)

end Module

end DerivedCategory

end MixedComplex

end TauCeti
