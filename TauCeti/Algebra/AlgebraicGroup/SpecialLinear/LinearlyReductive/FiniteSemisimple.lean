/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.LinearlyReductive.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Abelian
public import TauCeti.CategoryTheory.Semisimple.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiniteSemisimple

/-!
# The representations of `SLₙ` in characteristic zero are semisimple

Over a field `k` of characteristic zero, not necessarily algebraically closed, the group `SLₙ` is
linearly reductive. So the category of its finite-dimensional representations, that is, of the
finite-dimensional comodules over its coordinate Hopf algebra, is finite semisimple.

## Main results

* `TauCeti.SpecialLinear.isFiniteSemisimpleCategory`: the representations of `SLₙ` are finite
  semisimple.
-/

public section

open CategoryTheory

namespace TauCeti.SpecialLinear

universe u

/-- **The finite-dimensional representations of `SLₙ` over a field of characteristic zero form a
finite semisimple category.** -/
instance isFiniteSemisimpleCategory (k : Type u) [Field k] [CharZero k] (n : ℕ) :
    IsFiniteSemisimpleCategory (FGComoduleCat.{u, u, u} k (coordinateHopfAlgebra k n)) :=
  ((linearlyReductiveCommHopfAlgProperty_iff k _).mp
    (linearlyReductiveCommHopfAlgProperty_coordinateHopfAlgebra k n)).isFiniteSemisimpleCategory

end TauCeti.SpecialLinear
