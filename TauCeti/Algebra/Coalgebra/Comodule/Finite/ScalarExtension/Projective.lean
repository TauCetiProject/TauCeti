/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange

/-!
# Scalar extension of finite projective comodules

Let `C` be a coalgebra over a commutative semiring `R`, and let `A` be a commutative `R`-algebra.
Scalar extension of finite comodules sends a comodule `M` over `C` to the comodule `A ⊗[R] M` over
`A ⊗[R] C`. If the underlying module of `M` is projective over `R`, then that of `A ⊗[R] M` is
projective over `A`. No flatness of `A` is needed.

## Main results

* `TauCeti.FGComoduleCat.isProjective_baseChange_obj`: scalar extension sends finite projective
  comodules to finite projective comodules.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w x

namespace TauCeti.FGComoduleCat

variable {R : Type u} [CommSemiring R] {C : Type v} [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- Scalar extension sends finite projective comodules to finite projective comodules. -/
theorem isProjective_baseChange_obj (A : Type x) [CommSemiring A] [Algebra R A]
    {M : FGComoduleCat.{u, v, w} R C} (hM : isProjective R C M) :
    isProjective A (A ⊗[R] C) ((baseChange R C A).obj M) :=
  have : Module.Projective R M := (isProjective_iff M).mp hM
  -- The module of `(baseChange R C A).obj M` is `A ⊗[R] M` by definition.
  (isProjective_iff _).mpr (inferInstanceAs (Module.Projective A (A ⊗[R] M)))

end TauCeti.FGComoduleCat
