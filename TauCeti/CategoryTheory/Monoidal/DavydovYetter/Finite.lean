/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.DavydovYetter.Basic
public import TauCeti.CategoryTheory.Pi.NatTransSplitSimple

/-!
# Finiteness of Davydov–Yetter cochains

Let `F : C ⥤ D` be an additive `R`-linear monoidal functor, where `C` has a finite split simple
family (`TauCeti.IsSplitSimpleFamily`), for instance the simple objects of a fusion category over
an algebraically closed field, and the morphism modules of `D` are finite. Then every module of
Davydov–Yetter cochains of `F` is finite
(`CategoryTheory.Functor.finite_davydovYetterCochain`).

The cochains are natural transformations `X ⊗ Tₙ(F)(-) ⟶ Tₙ(F)(-) ⊗ Y` between functors
`(Fin n → C) ⥤ D`, both of which are `R`-multilinear because the tensor power `Tₙ(F)` is. By
`TauCeti.IsSplitSimpleFamily.natTransEquiv`, such a natural transformation is the same as a family
of morphisms at the finitely many tuples of members of the family.

## References

* A. M. Gainutdinov, J. Haferkamp, C. Schweigert, *Davydov–Yetter cohomology, comonads and
  Ocneanu rigidity*, Adv. Math. 414 (2023), arXiv:1910.06094, §3.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {R : Type*} [CommSemiring R]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C]
  [CategoryTheory.Linear R C] [Limits.HasFiniteBiproducts C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]
  [CategoryTheory.Linear R D] [MonoidalPreadditive D] [MonoidalLinear R D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear R]

/-- If `C` has a finite split simple family and the morphism modules of `D` are finite, then the
Davydov–Yetter cochains of an additive `R`-linear monoidal functor `F : C ⥤ D` form a finite
`R`-module in every degree and for all coefficients. -/
theorem finite_davydovYetterCochain {ι : Type*} [Finite ι] {S : ι → C}
    (hS : IsSplitSimpleFamily R S) [∀ X Y : D, Module.Finite R (X ⟶ Y)]
    (X Y : F.RelativeCenter) (n : ℕ) : Module.Finite R (F.DavydovYetterCochain X Y n) :=
  IsSplitSimpleFamily.finite_natTrans (C := fun _ : Fin n ↦ C) _ _ fun _ ↦ hS

end CategoryTheory.Functor
