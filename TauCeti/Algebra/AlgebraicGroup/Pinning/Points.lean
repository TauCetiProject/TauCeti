/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.TorusEmbedding

/-!
# Points of the Borel of a pinning

The pinned torus lands in the Borel over every coefficient algebra, since
each function vanishing on the Borel restricts to zero on the torus.
-/

public section

noncomputable section

namespace TauCeti.Pinning

universe u

variable {R : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.Smooth R H] {r : ℕ} (p : Pinning R H r)
  {S : Type*} [CommRing S] [Algebra R S]

/-- The subgroup of points of the Borel selected by the pinning. -/
abbrev borelPoints : Subgroup (WithConv (H →ₐ[R] S)) :=
  CommHopfAlgCat.quotientPointsSubgroup H p.borel (CommAlgCat.of R S)

/-- A point lies in the pinned Borel precisely when it vanishes on its defining ideal. -/
theorem mem_borelPoints_iff (g : WithConv (H →ₐ[R] S)) :
    g ∈ p.borelPoints ↔ ∀ f : H, f ∈ p.borel → g.ofConv f = 0 :=
  CommHopfAlgCat.mem_quotientPointsSubgroup_iff H p.borel (CommAlgCat.of R S) g

/-- Every point given by the model of the pinned torus lies in the pinned Borel. -/
theorem torusPoints_mem_borelPoints {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} {b : P.Base} (M : p.torus.RootModel p.borel b)
    (t : Multiplicative X →* Sˣ) : M.torusPoints t ∈ p.borelPoints := by
  rw [mem_borelPoints_iff]
  intro f hf
  rw [SplitMaximalTorus.RootModel.torusPoints_apply,
    (p.torus.mem_definingIdeal f).mp (p.borel_le_torus hf), map_zero]

end TauCeti.Pinning
