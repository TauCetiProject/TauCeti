/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import TauCeti.Algebra.Homology.DerivedCategory.Linear
public import TauCeti.Algebra.Homology.HomotopyCategory.Plus.Linear

/-!
# Linearity on bounded below derived categories

The bounded below localization functors, the single-complex functors and the homology functors
are linear for linear abelian categories. The bounded below right derived functor of an additive
linear functor is also linear. In particular, for a linear global sections functor, multiplication
by a coefficient scalar on hypercohomology is the map induced by the scalar endomorphism of the
original complex.

## Reference

Adapted from PR 184 of HodgeConjecture, at
<https://github.com/Paul-Lez/HodgeConjecture/blob/8e2c6e031559b77a70734c30de60f6df95fc7eba/HodgeConjecture/Lemmas/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlus.lean>.
-/

public section

open CategoryTheory

namespace DerivedCategory.Plus

variable (R : Type*) [Ring R] (C : Type*) [Category* C] [Abelian C] [Linear R C]
  [HasDerivedCategory C]

/-- The bounded below localization functor from the homotopy category is linear. -/
instance Qh_linear : (Qh (C := C)).Linear R := by
  have : (Qh (C := C) ⋙ ι).Linear R :=
    Functor.linear_of_iso R (QhCompιIsoιCompQh C).symm
  exact Functor.linear_of_comp_faithful R _ ι

/-- The bounded below localization functor from cochain complexes is linear. -/
instance Q_linear : (Q (C := C)).Linear R := by
  have : (Q (C := C) ⋙ ι).Linear R :=
    Functor.linear_of_iso R (QCompιIso C).symm
  exact Functor.linear_of_comp_faithful R _ ι

/-- The bounded below derived category single-complex functor is linear. -/
instance singleFunctor_linear (n : ℤ) : (singleFunctor C n).Linear R := by
  have : (singleFunctor C n ⋙ ι).Linear R :=
    Functor.linear_of_iso R (singleFunctorιIso C n).symm
  exact Functor.linear_of_comp_faithful R _ ι

/-- Taking homology in a fixed degree on the bounded below derived category is linear. -/
instance homologyFunctor_linear (n : ℤ) : (homologyFunctor C n).Linear R := by
  unfold homologyFunctor
  infer_instance

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable (R : Type*) [Ring R]
  {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [CategoryTheory.Linear R C] [CategoryTheory.Linear R D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive] [F.Linear R]

/-- The bounded below right derived functor of an additive linear functor is linear. -/
instance rightDerivedFunctorPlus_linear : F.rightDerivedFunctorPlus.Linear R := by
  let J := (InjectiveObject.ι C).mapHomotopyCategoryPlus
  have : J.Linear R := inferInstanceAs ((InjectiveObject.ι C).mapHomotopyCategoryPlus.Linear R)
  have : (J ⋙ DerivedCategory.Plus.Qh).EssSurj := inferInstanceAs
    (((InjectiveObject.ι C).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).EssSurj)
  let τ := whiskerLeft J F.rightDerivedFunctorPlusUnith
  have (K : HomotopyCategory.Plus (InjectiveObject C)) : IsIso (τ.app K) := by
    change IsIso
      (F.rightDerivedFunctorPlusUnith.app ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K))
    infer_instance
  have : IsIso τ := NatIso.isIso_of_isIso_app τ
  let e : J ⋙ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      (J ⋙ DerivedCategory.Plus.Qh) ⋙ F.rightDerivedFunctorPlus :=
    asIso τ ≪≫ (associator _ _ _).symm
  have : ((J ⋙ DerivedCategory.Plus.Qh) ⋙ F.rightDerivedFunctorPlus).Linear R :=
    Functor.linear_of_iso R e
  exact linear_of_essSurj_comp R (J ⋙ DerivedCategory.Plus.Qh) F.rightDerivedFunctorPlus

end CategoryTheory.Functor
