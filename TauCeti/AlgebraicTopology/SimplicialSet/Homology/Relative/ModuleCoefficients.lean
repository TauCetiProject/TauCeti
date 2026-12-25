/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.MapCoefficients
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Restriction of scalars for relative simplicial homology
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace SSetPair

variable {R : Type u} [Ring R]

/-- An isomorphism of coefficients induces an isomorphism of relative homology functors. -/
def homologyFunctorCoefficientIso {k : Type u} [Ring k] {M N : ModuleCat.{u} k}
    (e : M ≅ N) (n : ℕ) :
    SSetPair.homologyFunctor.{u} M n ≅ SSetPair.homologyFunctor.{u} N n :=
  -- `homologyFunctor` is by definition relative chains followed by homology.
  Functor.isoWhiskerRight ((SSetPair.chainComplexFunctor (ModuleCat.{u} k)).mapIso e)
    (HomologicalComplex.homologyFunctor _ (.down ℕ) n)

/-- For a ring homomorphism `f : k →+* R` and an `R`-module `M`, relative homology with
coefficients in the `k`-module `k ⊗ M` is relative homology with coefficients in `M`, regarded as a
`k`-module. -/
def homologyFunctorRestrictScalarsIso {k : Type u} [CommRing k] (f : k →+* R)
    (M : ModuleCat.{u} R) (n : ℕ) :
    SSetPair.homologyFunctor.{u}
        (ModuleCat.of k k ⊗ (ModuleCat.restrictScalars.{u} f).obj M) n ≅
      SSetPair.homologyFunctor.{u} M n ⋙ ModuleCat.restrictScalars.{u} f :=
  homologyFunctorCoefficientIso (λ_ ((ModuleCat.restrictScalars.{u} f).obj M)) n ≪≫
    (SSetPair.homologyFunctorObjCompIso (ModuleCat.restrictScalars.{u} f) M n).symm

/-- For morphisms of pairs `α : P ⟶ Q` and `β : P' ⟶ Q` and a ring homomorphism `f : k →+* R`, if
the image of `α` on relative homology is contained in that of `β` with coefficients in the
`k`-module `k ⊗ M`, then so it is with coefficients in the `R`-module `M`. -/
lemma range_homologyMap_le_of_restrictScalars {k : Type u} [CommRing k] (f : k →+* R)
    (M : ModuleCat.{u} R) (n : ℕ) {P P' Q : SSetPair.{u}} (α : P ⟶ Q) (β : P' ⟶ Q)
    (h : LinearMap.range (SSetPair.homologyMap α (ModuleCat.of k k ⊗
        (ModuleCat.restrictScalars.{u} f).obj M) n).hom ≤
      LinearMap.range (SSetPair.homologyMap β (ModuleCat.of k k ⊗
        (ModuleCat.restrictScalars.{u} f).obj M) n).hom) :
    LinearMap.range (SSetPair.homologyMap α M n).hom ≤
      LinearMap.range (SSetPair.homologyMap β M n).hom := by
  let e := homologyFunctorRestrictScalarsIso f M n
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := h ⟨(e.inv.app P).hom x, rfl⟩
  refine ⟨(e.hom.app P').hom z, ?_⟩
  refine (ConcreteCategory.congr_hom (e.hom.naturality β) z).symm.trans ?_
  refine (congrArg (e.hom.app Q).hom hz).trans ?_
  refine (ConcreteCategory.congr_hom (e.hom.naturality α) ((e.inv.app P).hom x)).trans ?_
  exact congrArg (SSetPair.homologyMap α M n)
    (ConcreteCategory.congr_hom (e.inv_hom_id_app P) x)

end SSetPair
