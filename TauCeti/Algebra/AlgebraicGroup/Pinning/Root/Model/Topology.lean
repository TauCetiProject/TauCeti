/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.Dynamic

/-!
# The point topology and the cocharacters of a pinned torus

Let `A` be a commutative topological `k`-algebra. A cocharacter `y` of the maximal torus of a pinned
group `G` over `k` gives a homomorphism `Aˣ → G(A)`. This file shows that it is continuous for the
units topology on `Aˣ` and the point topology on `G(A)`.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.continuous_cocharacterPoints`: a cocharacter is continuous on
  points.
-/

public section

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Module.Projective k (Bialgebra.CotangentSpace k H)] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}
  (M : T.RootModel B b)
  {A : Type*} [CommRing A] [Algebra k A] [TopologicalSpace A] [IsTopologicalSemiring A]

/-- A cocharacter is continuous on points, for the topology of `A` and the units topology. -/
@[fun_prop]
theorem continuous_cocharacterPoints (y : Y) : Continuous (M.cocharacterPoints (R := A) y) :=
  (M.cocharacter y).continuous_pointsHom.congr fun u ↦ M.pointsHom_cocharacter y u

end TauCeti.SplitMaximalTorus.RootModel
