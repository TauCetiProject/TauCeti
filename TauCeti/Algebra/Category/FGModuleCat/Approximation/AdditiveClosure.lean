/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Approximation
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Approximation
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Functorial finiteness of additive closures of finite modules

For a finite algebra over a commutative Noetherian ring, `add M` is functorially finite in
the category of finitely generated modules. Finite generators of the Hom modules supply the
approximations, so the coefficient ring need not be a field and the Hom modules need not be free.

If the algebra is left Artinian, in particular for an Artin algebra, these approximations admit
minimal reductions on direct summands. Thus every finitely generated module has minimal right
and left `add M`-approximations.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Section 1.
-/

public section

namespace FGModuleCat

open CategoryTheory TauCeti
open scoped ModuleCat.Algebra

universe u v w

variable (R : Type u) [CommRing R] [IsNoetherianRing R]
  {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A]

include R

/-- Over a finite algebra with commutative Noetherian base, every finite additive closure
is functorially finite in the category of finitely generated modules. -/
theorem isFunctoriallyFinite_additiveClosure (M : FGModuleCat.{w} A) :
    (additiveClosure M).IsFunctoriallyFinite :=
  ObjectProperty.isFunctoriallyFinite_iff.mpr ⟨TauCeti.isContravariantlyFinite_additiveClosure R M,
    TauCeti.isCovariantlyFinite_additiveClosure R M⟩

variable [IsArtinianRing A]

/-- Over a left Artinian finite algebra, every finite module has a minimal right
approximation by `add M`. -/
theorem exists_isRightApproximation_isRightMinimal_additiveClosure (M N : FGModuleCat.{w} A) :
    ∃ (X : FGModuleCat.{w} A) (f : X ⟶ N),
      (additiveClosure M).IsRightApproximation f ∧ IsRightMinimal f := by
  obtain ⟨X, f, hf⟩ := ObjectProperty.isContravariantlyFinite_iff.mp
    (ObjectProperty.isFunctoriallyFinite_iff.mp (isFunctoriallyFinite_additiveClosure R M)).1 N
  obtain ⟨Y, r, _, ha, hm⟩ :=
    exists_isRightApproximation_isRightMinimal hf (isFiniteLength_of_finite A X.obj)
  exact ⟨Y, r.i ≫ f, ha, hm⟩

/-- Over a left Artinian finite algebra, every finite module has a minimal left
approximation by `add M`. -/
theorem exists_isLeftApproximation_isLeftMinimal_additiveClosure (M N : FGModuleCat.{w} A) :
    ∃ (X : FGModuleCat.{w} A) (f : N ⟶ X),
      (additiveClosure M).IsLeftApproximation f ∧ IsLeftMinimal f := by
  obtain ⟨X, f, hf⟩ := ObjectProperty.isCovariantlyFinite_iff.mp
    (ObjectProperty.isFunctoriallyFinite_iff.mp (isFunctoriallyFinite_additiveClosure R M)).2 N
  obtain ⟨Y, r, _, ha, hm⟩ :=
    exists_isLeftApproximation_isLeftMinimal hf (isFiniteLength_of_finite A X.obj)
  exact ⟨Y, f ≫ r.r, ha, hm⟩

end FGModuleCat
