/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Over
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.HasRootDatum
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RootGroups
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.HasRootDatum

/-!
# The root datum of the diagonal torus of `GL_n`

Over every commutative ring the diagonal torus of `GL_n` has the root datum
`TauCeti.GeneralLinear.diagonalRootDatum`: the roots are the characters `e_i - e_j` for `i ≠ j`, and
the coroots are the corresponding cocharacters.

## Main results

* `TauCeti.GeneralLinear.hasRootDatum_splitMaximalTorus`: the diagonal torus has this root datum.

## References

For the conditions on roots, coroots and root spaces of a split reductive group, see

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), LNM 153, Springer, 1970,
  Exposé XXII, Definition 1.13.
* B. Conrad, *Reductive group schemes*, Panoramas et Synthèses 42–43, SMF, 2014, Definition 5.1.1.
-/

public section

universe u

namespace TauCeti.GeneralLinear

/-- **The diagonal torus of `GL_n` has the diagonal root datum**, over every commutative ring. -/
theorem hasRootDatum_splitMaximalTorus (R : Type u) [CommRing R] (n : ℕ) :
    (splitMaximalTorus R n).HasRootDatum (diagonalRootDatum.{u} n) :=
  (rootGroups R n).hasRootDatum

end TauCeti.GeneralLinear
