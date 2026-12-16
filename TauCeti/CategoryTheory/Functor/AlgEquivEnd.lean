/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.CategoryTheory.Equivalence
public import TauCeti.CategoryTheory.Functor.RingEquivEnd
public import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# Endomorphism algebras under fully faithful linear functors

A fully faithful additive linear functor identifies the endomorphism algebra of an
object with that of its image. The forward map applies the functor to the underlying
morphism.

## Main results

* `CategoryTheory.Functor.FullyFaithful.algEquivEnd`: The induced algebra equivalence.
* `CategoryTheory.Functor.FullyFaithful.algEquivEnd_apply_asHom`: The formula for the forward map.
* `CategoryTheory.Equivalence.algEquivEnd`: The induced algebra equivalence for a category
  equivalence whose forward functor is additive and linear.

## References

* `Mathlib.CategoryTheory.Endomorphism` supplies the underlying multiplicative equivalence.
-/

public section

namespace CategoryTheory

universe w v v' u u'

variable (k : Type w) [CommSemiring k] {C : Type u} [Category.{v} C] {D : Type u'}
  [Category.{v'} D] [Preadditive C] [Preadditive D] [CategoryTheory.Linear k C]
  [CategoryTheory.Linear k D]

namespace Functor.FullyFaithful

variable {k} {F : C ⥤ D} [F.Additive] [F.Linear k] (hF : F.FullyFaithful)

variable (k) in
/-- A fully faithful additive `k`-linear functor induces an equivalence of endomorphism algebras,
the `k`-linear version of `CategoryTheory.Functor.FullyFaithful.ringEquivEnd`. -/
noncomputable def algEquivEnd (X : C) : End X ≃ₐ[k] End (F.obj X) :=
  AlgEquiv.ofCommutes (hF.ringEquivEnd X) fun r ↦ End.ext (by
    simp only [ringEquivEnd_apply_asHom, End.algebraMap_asHom, F.map_smul, F.map_id])

/-- The induced algebra equivalence applies the functor to the underlying morphism. -/
@[simp]
theorem algEquivEnd_apply_asHom (X : C) (f : End X) :
    (hF.algEquivEnd k X f).asHom = F.map f.asHom := by
  simp [algEquivEnd]

end Functor.FullyFaithful

/-- An equivalence with an additive `k`-linear forward functor identifies endomorphism algebras. -/
noncomputable def Equivalence.algEquivEnd (e : C ≌ D) [e.functor.Additive] [e.functor.Linear k]
    (X : C) : End X ≃ₐ[k] End (e.functor.obj X) :=
  e.fullyFaithfulFunctor.algEquivEnd k X

end CategoryTheory
