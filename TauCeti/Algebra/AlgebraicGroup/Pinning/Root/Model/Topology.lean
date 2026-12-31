/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.CocharacterTwist
public import TauCeti.Topology.Algebra.PointTopology.Group
import TauCeti.Topology.Algebra.PointTopology.Dynamic

/-!
# The point topology and the cocharacters of a pinned torus

Let `A` be a commutative topological `k`-algebra. A cocharacter `y` of the maximal torus of a pinned
group `G` over `k` gives a homomorphism `Aˣ → G(A)`. This file shows that it is continuous for the
units topology on `Aˣ` and the point topology on `G(A)`. So the crossed cocycle by which a
cocharacter twists a pinned action is continuous for a continuous character.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.continuous_cocharacterPoints`: a cocharacter is continuous on
  points.
* `TauCeti.SplitMaximalTorus.RootModel.PinnedAction.continuous_cocharacterCocycle`: the crossed
  cocycle `q ↦ y(κ q)` with values in `G(A)` is continuous if `κ` is, as a character with values in
  `Aˣ`.
-/

public section

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section RootModel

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

end RootModel

section PinnedAction

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} {M : p.torus.RootModel p.borel b}
  {Q : Type*} [Monoid Q] {a : Q →* b.basedAut} (L : M.PinnedAction a)
  [TopologicalSpace Q]
  {A : Type*} [CommRing A] [Algebra k A] [TopologicalSpace A] [IsTopologicalSemiring A]

/-- The cocycle `q ↦ y(κ q)` with values in `G(A)` is continuous if `κ`, as a character with values
in `Aˣ`, is. -/
@[fun_prop]
theorem PinnedAction.continuous_cocharacterCocycle {y : Y}
    (hy : ∀ q x, P.toLinearMap ((a q : P.Aut) • x) y = P.toLinearMap x y) {κ : Q →* kˣ}
    (hκ : Continuous fun q ↦ Units.map (algebraMap k A).toMonoidHom (κ q)) :
    Continuous (CommHopfAlgCat.mapCocycle (L.cocharacterCocycle hy κ) A) :=
  ((M.continuous_cocharacterPoints y).comp hκ).congr fun q ↦
    (L.mapCocycle_cocharacterCocycle_apply hy κ A q).symm

end PinnedAction

end TauCeti.SplitMaximalTorus.RootModel
