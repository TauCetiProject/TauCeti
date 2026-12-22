/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.ContractedSum
public import TauCeti.CategoryTheory.Sites.Descent.ChangeBand.Inverse

/-!
# Checks for the contracted sum and the inverse of banded gerbes

These checks use the site and fibre universes of a big site of schemes, with objects in
`Type (u + 1)`, arrows in `Type u` and fibres in `Cat.{u, u + 1}`. They specialise the contracted
sum of a finite family of gerbes to two gerbes: morphisms out of it are the morphisms out of the
product that send a pair of band automorphisms of `a` and `a'` to the band automorphism of
`a + a'`, and it commutes with restriction to a slice in each of its two arguments. The contracted
sum of the empty family is an `A`-banded gerbe with a morphism from the terminal gerbe, hence with a
global object.
-/

public section

noncomputable section

universe u

open CategoryTheory Opposite Bicategory Limits Pseudofunctor AbelianBanding
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.Examples.ContractedSum

variable {C : Type (u + 1)} [Category.{u} C] [HasPullbacks C] {J : GrothendieckTopology C}
  {A : Sheaf J AddCommGrpCat.{u}} {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  [F.IsGerbe J] [G.IsGerbe J] [H.IsGerbe J] (bF : F.AbelianBanding J A) (bG : G.AbelianBanding J A)
  (bH : H.AbelianBanding J A) [∀ U : C, HasWeakSheafify (J.over U) (Type u)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type u)]

example : (contractedSum (pair bF bG)).AbelianBanding J A := contractedSumBanding (pair bF bG)

example (hJ : ∀ ⦃U : C⦄, ∀ R ∈ J U, ∃ (ι : Type u) (X : ι → C) (f : ∀ i, X i ⟶ U),
      Sieve.ofArrows X f ∈ J U ∧ Sieve.ofArrows X f ≤ R) :
    (contractedSum (pair bF bG)).IsGerbe J :=
  isGerbe_changeBand _ _ hJ

/-- Morphisms from the product of two gerbes compatible with the addition send the pair of the band
automorphisms of `a` and `a'` to the band automorphism of `a + a'`. -/
example (η : Stack.pi (pairFunction F G) ⟶ H)
    [BandCompatible (additionHom WalkingPair A) (powerBanding (pair bF bG)) bH η] (U : C)
    (x : (Stack.pi (pairFunction F G)).obj (.mk (op U))) (a a' : A.obj.obj (op U)) :
    (η.app (.mk (op U))).toFunctor.map (X := x) (Y := x) (fun
        | .left => (bF.mulEquiv U (x .left) (.ofAdd a)).asIso.hom
        | .right => (bG.mulEquiv U (x .right) (.ofAdd a')).asIso.hom) =
      (bH.mulEquiv U ((η.app (.mk (op U))).toFunctor.obj x) (.ofAdd (a + a'))).asIso.hom := by
  have h := (Stack.pi.bandCompatible_sum_iff (pair bF bG) (productIsProduct _) bH η).1
    inferInstance U x fun j ↦ WalkingPair.casesOn j a a'
  have hsum : ∑ j : WalkingPair, (WalkingPair.casesOn j a a' : A.obj.obj (op U)) = a + a' := by
    rw [Fintype.sum_eq_add .left .right (by simp) (by rintro (_ | _) <;> simp)]
  rw [hsum] at h
  refine Eq.trans (congrArg _ (funext ?_)) h
  rintro (_ | _) <;> rfl

/-- The product of two banded gerbes commutes with restriction to a slice. -/
example (U : C) :
    BandPreserving ((powerBanding (pair bF bG)).over U)
      (AbelianBanding.pi (fun j ↦ (pair bF bG j).over U)
        (isLimitFanMkObjOfIsLimit (J.overPullback AddCommGrpCat U) _ _ (productIsProduct _)))
      (Stack.pi.overEquivalence (pairFunction F G) U).hom :=
  Stack.pi.bandPreserving_overEquivalence_hom _ _ _

/-- The contracted sum of two gerbes commutes with restriction to a slice. -/
example (U : C) [((contractedSum (pair bF bG)).over U).IsStack (J.over U)] :
    Bicategory.Equivalence (contractedSum fun j ↦ (pair bF bG j).over U)
      ((contractedSum (pair bF bG)).over U) :=
  contractedSumOverEquivalence (pair bF bG) U

/-- The empty contracted sum receives a morphism from the terminal gerbe. -/
example (F : Empty → LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}) [∀ i, (F i).IsGerbe J]
    (b : ∀ i, (F i).AbelianBanding J A) (U : C) :
    Nonempty ((contractedSum b).obj (.mk (op U))) :=
  ⟨((toContractedSum b).app (.mk (op U))).toFunctor.obj fun i ↦ i.elim⟩

/-- The inverse of a banded gerbe is a gerbe for every topology. -/
example : bF.inverse.IsGerbe J := inferInstance

example : BandCompatible (-𝟙 A) bF bF.inverseBanding bF.toInverse := inferInstance

example (U : C) : Bicategory.Equivalence (bF.over U).inverse (bF.inverse.over U) :=
  bF.inverseOverEquivalence U

end TauCeti.Examples.ContractedSum
