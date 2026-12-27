/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.CupProduct
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Monoidal
public import TauCeti.AlgebraicGeometry.Sites.Etale.Derived.Tensor

/-!
# The symmetric monoidal derived category of étale sheaves

The general construction of the symmetric monoidal structure on a derived category applies to the
unbounded derived category `D(X, Λ)` of étale sheaves of `Λ`-modules, for every scheme `X` and
commutative ring `Λ`. As a check of the Koszul sign, cup products of étale hypercohomology classes
of degree one anticommute.
-/

public section

noncomputable section

universe w u

open CategoryTheory DerivedCategory AlgebraicGeometry AlgebraicGeometry.Scheme

namespace TauCeti.AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (Λ : Type u) [CommRing Λ]
  [HasDerivedCategory.{w} (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))]

/-- The derived category of étale sheaves of `Λ`-modules is symmetric monoidal. -/
example : SymmetricCategory (DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :=
  inferInstance

/-- The derived tensor product of étale sheaves of `Λ`-modules is `Λ`-bilinear on morphisms. -/
example : MonoidalLinear Λ
    (DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ))) :=
  inferInstance

/-- Two hypercohomology classes of degree one anticommute. -/
example (M N : DerivedCategory (Sheaf (smallEtaleTopology X) (ModuleCat.{u} Λ)))
    (x : ShiftedHom ((singleFunctor _ 0).obj (MonoidalCategoryStruct.tensorUnit _)) M (1 : ℤ))
    (y : ShiftedHom ((singleFunctor _ 0).obj (MonoidalCategoryStruct.tensorUnit _)) N (1 : ℤ)) :
    x.derivedCup y (one_add_one_eq_two (R := ℤ)) ≫
        (((derivedTensorBraiding _).hom.app M).app N)⟦(2 : ℤ)⟧' =
      -y.derivedCup x (one_add_one_eq_two (R := ℤ)) := by
  simpa using x.derivedCup_comm y (one_add_one_eq_two (R := ℤ))

end TauCeti.AlgebraicGeometry.Scheme
