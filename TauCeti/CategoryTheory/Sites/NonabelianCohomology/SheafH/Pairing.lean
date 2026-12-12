/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct

/-!
# Equivariant pairings of torsors

An equivariant pairing induces a map from the contracted product of the two torsors.
Its target represents the sum of their classes in first cohomology.
-/

public noncomputable section

open CategoryTheory Opposite

universe u v w

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

variable {F : Sheaf J AddCommGrpCat.{w}}

universe w'

/-- A pairing of torsors equivariant for multiplication of their acting group elements
represents the sum of their classes in first cohomology. -/
theorem NonabelianH1.equivSheafH_mk_add_of_pairing
    [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{w})]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{w})]
    (P Q R : Torsor ((abelianSheafToGrpSheaf J).obj F))
    (τ : FunctorToTypes.prod P.sheaf.obj Q.sheaf.obj ⟶ R.sheaf.obj)
    (hτ : ∀ (U : Cᵒᵖ) (a b : ((abelianSheafToGrpSheaf J).obj F).obj.obj U)
      (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U),
        τ.app U (a • p, b • q) = (a * b) • τ.app U (p, q)) :
    equivSheafH F (mk R) = equivSheafH F (mk P) + equivSheafH F (mk Q) := by
  let f : P.mul Q ⟶ R := Torsor.mulLift (ObjectProperty.homMk τ)
    (fun U a p q ↦ by simpa only [one_smul, mul_one] using! hτ U a 1 p q)
    (fun U a p q ↦ by simpa only [one_smul, one_mul] using! hτ U 1 a p q)
  rw [← equivSheafH_mul, mk_mul_mk, mk_eq_mk_of_hom f]

end CategoryTheory.Sheaf
