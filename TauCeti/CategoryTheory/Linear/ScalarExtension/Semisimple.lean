/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Biproducts
public import Mathlib.FieldTheory.Perfect
public import TauCeti.CategoryTheory.Linear.Karoubi
public import TauCeti.CategoryTheory.Linear.ScalarExtension
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Semisimple
public import TauCeti.CategoryTheory.Semisimple.EndRing
import TauCeti.RingTheory.Semisimple.BaseChange

/-!
# Extension of scalars of a semisimple linear category

Let `C` be a `k`-linear category over a perfect field `k` whose endomorphism rings are semisimple
and whose morphism spaces are finite-dimensional, and let `φ : k →+* K` be a field extension.
This file shows that the endomorphism rings of `TauCeti.LinearScalarExtension φ C` are semisimple.
So, when `C` has finite biproducts, the idempotent completion of the extension of scalars is a
finite semisimple abelian `K`-linear category. Its morphism spaces are finite-dimensional.

The extension of scalars itself need not be abelian: an endomorphism algebra `K ⊗[k] End X` can
have idempotents which do not split before the idempotent completion.

## Main declarations

* `TauCeti.LinearScalarExtension.isSemisimpleRing_end`: semisimplicity of the endomorphism rings;
* the instances `Abelian` and `TauCeti.IsFiniteSemisimpleCategory` on
  `Karoubi (LinearScalarExtension φ C)`.

## References

* Y. André, B. Kahn, *Nilpotence, radicaux et structures monoïdales*, Rend. Sem. Mat. Univ.
  Padova **108** (2002), 107–291, on the extension of scalars of semisimple categories.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents TensorProduct

universe w w' v₁ u₁

namespace TauCeti.LinearScalarExtension

variable {k : Type w} [Field k] [PerfectField k] {K : Type w'} [Field K] {φ : k →+* K}
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]

/-- Over a perfect field, extension of scalars along a field extension keeps the semisimplicity of
a finite-dimensional endomorphism algebra. -/
instance isSemisimpleRing_end (X : LinearScalarExtension φ C) [Module.Finite k (X.obj ⟶ X.obj)]
    [IsSemisimpleRing (End X.obj)] : IsSemisimpleRing (End X) := by
  let := φ.toAlgebra
  have : Module.Finite k (End X.obj) := Module.Finite.equiv (End.linearEquiv (R := k)).symm
  -- the object `X` is `mk X.obj` by definition, see `mk_obj`
  exact (endAlgEquiv (φ := φ) X.obj).symm.toRingEquiv.isSemisimpleRing

variable [∀ X : C, Module.Finite k (X ⟶ X)] [∀ X : C, IsSemisimpleRing (End X)]
  [HasFiniteBiproducts C]

/-- The idempotent completion of the extension of scalars is abelian, with the given addition of
morphisms. -/
instance : Abelian (Karoubi (LinearScalarExtension φ C)) :=
  abelianOfIsSemisimpleRingEnd _

/-- The idempotent completion of the extension of scalars is finite semisimple. -/
instance : IsFiniteSemisimpleCategory (Karoubi (LinearScalarExtension φ C)) :=
  IsFiniteSemisimpleCategory.of_isSemisimpleRing_end

end TauCeti.LinearScalarExtension
