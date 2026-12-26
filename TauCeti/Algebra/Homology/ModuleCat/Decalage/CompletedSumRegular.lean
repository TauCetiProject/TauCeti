/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.CompletedSum
public import TauCeti.RingTheory.AdicCompletion.Regular.Basic
import Mathlib.Algebra.Category.ModuleCat.Products

/-!
# Regularity and décalage of principal-adically completed sums

When the completion parameter is the common scalar, regularity on each term
of each summand suffices. In particular no regularity after completion has to be
assumed to discard the corresponding summands under décalage.
-/

public section

open CategoryTheory Limits HomologicalComplex

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] {J : Type v} {C : J → CochainComplex (ModuleCat.{v} R) ℤ}
  {a : J → R} {f : R} (hC : ∀ j n, IsSMulRegular ((C j).X n) f)

include hC in
lemma isSMulRegular_coproduct_X (n : ℤ) : IsSMulRegular ((∐ C).X n) f := by
  classical
  let e := PreservesCoproduct.iso (HomologicalComplex.eval (ModuleCat.{v} R)
    (ComplexShape.up ℤ) n) C ≪≫ ModuleCat.coprodIsoDirectSum (fun j ↦ (C j).X n)
  refine IsSMulRegular.of_injective e.toLinearEquiv.toLinearMap e.toLinearEquiv.injective ?_
  intro x y h
  ext j
  exact hC j n (congrArg (fun z ↦ z j) h)

include hC in
lemma isSMulRegular_completedCoproduct_X (n : ℤ) :
    IsSMulRegular ((completedCoproduct (Ideal.span {f}) C).X n) f :=
  (isSMulRegular_coproduct_X hC n).adicCompletion

/-- Uniform scalar null-homotopies annihilate the principal décalage of the completed
sum, assuming only termwise regularity on the original family. -/
lemma exactAt_principalDecalage_completedCoproduct_span
    (s : ∀ j, Homotopy (a j • 𝟙 (C j)) 0) (ha : ∀ j, a j ∣ f) (n : ℤ) :
    ((completedCoproduct (Ideal.span {f}) C).principalDecalage f
      (isSMulRegular_completedCoproduct_X hC)).ExactAt n :=
  exactAt_principalDecalage_completedCoproduct _ s ha _ n

end CochainComplex
