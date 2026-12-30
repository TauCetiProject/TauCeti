/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Filtration
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.Adjunction

/-!
# Good filtrations by induced comodules

Let `f` be a coalgebra map with flat source over a commutative ring, and let `V` be a
family of comodules over its target. For a lower Borel restriction, the induced comodules
of dominant characters give the family for a good filtration.

* `CoalgHom.IsDirectSumOfInduced` specifies direct sums of members of the induced family.
* `CoalgHom.GoodFiltration` specializes `ComoduleCat.FiltrationBy` to this family.
* `CoalgHom.HasOneStepGoodFiltration` asks for such a filtration covering the comodule
  at stage one.

## References

* Fargues and Scholze, *Geometrization of the local Langlands correspondence*, §VIII.5.1, p. 294.
-/

public section

open TauCeti TauCeti.ComoduleCat

namespace CoalgHom

universe u v w x y

variable {k : Type u} {C : Type v} {D : Type w} [CommRing k]
  [AddCommMonoid C] [Module k C] [Coalgebra k C] [Module.Flat k C]
  [AddCommMonoid D] [Module k D] [Coalgebra k D]
  {Λ : Type y} (f : C →ₗc[k] D) (V : Λ → ComoduleCat.{u, w, x} k D)
  (M : ComoduleCat.{u, v, max v x} k C)

-- The abbreviation lets the general sum lemmas apply to induced comodules.
/-- `M` is isomorphic to a direct sum of comodules induced along `f` from members of `V`. -/
abbrev IsDirectSumOfInduced : Prop :=
  IsDirectSumOf M ((inducedFunctor f).obj ∘ V)

-- The abbreviation retains the stage projections of the general filtration.
/-- A filtration whose successive quotients are direct sums induced from `V` along `f`. -/
abbrev GoodFiltration :=
  FiltrationBy M ((inducedFunctor f).obj ∘ V)

-- The abbreviation lets the general one-step criterion apply directly.
/-- `M` has a good filtration relative to `f` and `V` whose first stage is all of `M`. -/
abbrev HasOneStepGoodFiltration : Prop :=
  HasOneStepFiltrationBy M ((inducedFunctor f).obj ∘ V)

end CoalgHom
