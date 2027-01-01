/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal.Torus
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic

/-!
# The root groups of a split torus

The split torus `𝔾ₘⁿ` over a commutative ring is a split maximal torus of itself
(`TauCeti.SplitTorus.splitMaximalTorus`). Its Lie algebra is all of that of the group, so for a root
datum without roots the empty family is a system of root groups. This is the case of a split
reductive group without roots.

## Main definitions

* `TauCeti.SplitTorus.rootGroups`: the empty system of root groups of a split torus.

## References

* M. Demazure, A. Grothendieck, *Schémas en groupes* (SGA 3), Exposé XXII, Définition 1.13.
-/

public section

open CategoryTheory

namespace TauCeti.SplitTorus

universe u v w

variable (R : Type u) [CommRing R] (n : ℕ)

variable {ι : Type v} [IsEmpty ι] {Y : Type w} [AddCommGroup Y]

/-- **The system of root groups of a split torus**, for a root datum without roots. -/
noncomputable def rootGroups (P : RootDatum ι (ULift.{u} (Fin n) →₀ ℤ) Y) :
    (splitMaximalTorus R n).RootGroups P where
  rootHom := isEmptyElim
  rootHom_surjective := isEmptyElim
  hasConjugationWeight := isEmptyElim
  range_sup_iSup_range_eq_top := by
    rw [iSup_of_empty, sup_bot_eq, splitMaximalTorus_coordinateMap,
      CommHopfAlgCat.hom_id_eq_bialgHom_id, Derivation.dualCotangentMap_id, LinearMap.range_id]
  mapDomain_mul_opposite := isEmptyElim

end TauCeti.SplitTorus
