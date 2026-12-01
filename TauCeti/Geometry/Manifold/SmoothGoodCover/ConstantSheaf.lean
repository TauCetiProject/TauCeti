/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SmoothGoodCover.Basic
public import TauCeti.Topology.Sheaves.Cech.ConstantSection
import TauCeti.CategoryTheory.Limits.Lattice

/-!
# Constant sheaves on the tuple intersections of a smooth good cover

Let `C` be a smooth good cover of a manifold `M` (`TauCeti.SmoothGoodCover`). Every nonempty finite
intersection of its members is smoothly contractible, hence connected. The intersection
`C.openSet (i 0) × ⋯ × C.openSet (i n)` of an ordered tuple `i` of indices, the open indexing a
factor of the Čech complex of `C`, is such a finite intersection, possibly with repeated indices.
So every tuple intersection is preconnected: connected when nonempty, and empty otherwise
(`TauCeti.SmoothGoodCover.isPreconnected_pi_openSet`).

Consequently, for the constant sheaf `A_M` with value `A`, the constant section map
`A ⟶ A_M(C.openSet (i 0) × ⋯ × C.openSet (i n))` (`TauCeti.Topology.cechTupleConstantSection`)
is bijective exactly when the tuple intersection is nonempty, for `A` with two distinct elements,
such as `ℤ` or `ℝ` (`TauCeti.SmoothGoodCover.cechTupleConstantSection_bijective_iff`). Over an
empty tuple intersection the sections form a single point, and the map is not injective. Every
section of the constant sheaf over a nonempty tuple intersection is thus a constant function. Factor
by factor, this compares the Čech cochains of `A_M` for `C` with the `A`-valued functions on
ordered tuples vanishing on the tuples with empty intersection. For a module `A` the comparison is
the linear equivalence `TauCeti.Topology.cechConstantCochainEquiv C.openSet A
C.isPreconnected_pi_openSet`, under which the Čech differential is the alternating sum over the
faces of a tuple (`TauCeti.Topology.cechConstantCochainEquiv_symm_d_apply`).

On a disconnected open set the sections of `A_M` are locally constant but not constant functions,
so connectedness of the intersections of a good cover is what makes the constant section map
surjective.

## Main results

* `TauCeti.SmoothGoodCover.isPreconnected_pi_openSet`: every finite product of members of a smooth
  good cover is preconnected.
* `TauCeti.SmoothGoodCover.cechTupleConstantSection_bijective_iff`: over a tuple intersection of a
  smooth good cover, the constant section map of a constant sheaf is bijective exactly when the
  intersection is nonempty.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Springer GTM 82 (1982), §8 and
  §10 (the Čech complex of a good cover with constant coefficients).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace

namespace TauCeti

namespace SmoothGoodCover

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] (C : SmoothGoodCover I (M := M))

/-- Every finite product `C.openSet (i j₁) × ⋯ × C.openSet (i jₖ)` of members of a smooth good
cover, repetitions allowed, is preconnected: it is a finite intersection of members, which is
connected when nonempty. -/
theorem isPreconnected_pi_openSet {J : Type*} [Finite J] [Nonempty J] (i : J → C.Index) :
    IsPreconnected ((∏ᶜ fun j ↦ C.openSet (i j) : Opens (TopCat.of M)) : Set (TopCat.of M)) := by
  refine CompleteLattice.finite_product_of_forall_finset_inf
    (p := fun W : Opens (TopCat.of M) ↦ IsPreconnected (W : Set (TopCat.of M))) C.openSet
    (fun s hs ↦ ?_) i
  rcases ((s.inf C.openSet : Opens M) : Set M).eq_empty_or_nonempty with hW | hW
  · exact hW ▸ isPreconnected_empty
  · exact (C.isConnected_inf s hs hW).isPreconnected

variable {D : Type*} [Category* D] {FD : D → D → Type*} {CD : D → Type*}
  [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory D FD]
  [HasWeakSheafify (Opens.grothendieckTopology (TopCat.of M)) D]
  [(Opens.grothendieckTopology (TopCat.of M)).WEqualsLocallyBijective D]
  [(Opens.grothendieckTopology (TopCat.of M)).HasSheafCompose (forget D)]

/-- Over the intersection of a tuple `i` of members of a smooth good cover, for `A` with two
distinct elements, the constant section map `A ⟶ A_M(C.openSet (i 0) × ⋯ × C.openSet (i n))` of
the constant sheaf is bijective exactly when the intersection is nonempty. -/
theorem cechTupleConstantSection_bijective_iff (A : D) [Nontrivial (ToType A)] {n : ℕ}
    (i : Fin (n + 1) → C.Index) :
    Function.Bijective (Topology.cechTupleConstantSection (X := TopCat.of M) C.openSet A i) ↔
      ((∏ᶜ fun j ↦ C.openSet (i j) : Opens (TopCat.of M)) : Set (TopCat.of M)).Nonempty :=
  Topology.cechTupleConstantSection_bijective_iff (X := TopCat.of M) C.openSet A i
    (C.isPreconnected_pi_openSet i)

end SmoothGoodCover

end TauCeti
