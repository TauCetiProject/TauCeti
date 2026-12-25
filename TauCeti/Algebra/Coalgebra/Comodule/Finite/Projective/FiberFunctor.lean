/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.FiberFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Projective.Basic

/-!
# The fibre functor on finite projective comodules

Let `C` be a coalgebra over a commutative ring `R`. This file restricts the fibre functor of the
finitely generated `C`-comodules to the comodules whose underlying module is projective. When `C` is
the coordinate ring of an affine group `G` over `R`, it sends a representation of `G` on a finite
projective module to this module.

## Main definitions

* `TauCeti.FGComoduleCat.projectiveFiberFunctor`: the fibre functor of finite projective comodules.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5 and §2.2.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti.FGComoduleCat

/-- The fibre functor of the finitely generated comodules whose underlying modules are projective,
with values in `ModuleCat R`. Over a bialgebra it is monoidal, as a composite of monoidal
functors. -/
-- Reducible, as `moduleFiberFunctor` is, so that instance search finds the monoidal structure of
-- the composite.
noncomputable abbrev projectiveFiberFunctor (R : Type u) [CommRing R] (C : Type v)
    [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    (isProjective.{u, v, w} R C).FullSubcategory ⥤ ModuleCat.{w} R :=
  (isProjective R C).ι ⋙ moduleFiberFunctor R C

end TauCeti.FGComoduleCat
