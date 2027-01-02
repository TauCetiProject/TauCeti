/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.HasRootDatum
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.WeightSpace
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Weyl.Basic

/-!
# The root datum of a system of root groups

For a split maximal torus in an affine group of finite type with projective cotangent space at
the identity, `TauCeti.SplitMaximalTorus.RootGroups.hasRootDatum` gives the four conditions for
a root datum from a system of root groups over any commutative ring.
-/

public section

universe u

namespace TauCeti.SplitMaximalTorus.RootGroups

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H]
  [Module.Projective R (Bialgebra.CotangentSpace R H)] {r : ℕ} {T : SplitMaximalTorus R H r}
  {ι Y : Type*} [AddCommGroup Y] {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y}

/-- A system of root groups for a split maximal torus gives it the corresponding root datum. -/
theorem hasRootDatum (D : T.RootGroups P) : T.HasRootDatum P :=
  ⟨D.adjointWeightSpace_one.le, D.nontrivialAdjointWeights_subset_range_root,
    fun i ↦ ⟨D.rootSpaceEquiv i⟩, fun _ _ _ _ i ↦ ⟨_, D.conjugatesBy_weylElement i 1⟩⟩

end TauCeti.SplitMaximalTorus.RootGroups
