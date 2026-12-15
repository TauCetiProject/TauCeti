/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.TotallyDisconnected
public import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Relative.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Cubical

/-!
# Representing chains of fundamental classes of degree zero

Let `X` be a totally disconnected space and `B ⊆ X`. This file reads the facts of
`TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Relative.TotallyDisconnected` for elements
of the algebra of normalized cubical chains representing a fundamental class of `H₀(X, B)`
relative to `B` (`TauCeti.IsFundamentalClassRel`), the form in which they are applied to the
finite discrete spaces of rigid Morse trajectories and to the one-point spaces met at the critical
points of index `0`.

## Main results

* `TauCeti.IsRepresentingChain.isUnit_zeroEquiv_apply_of_isFundamentalClassRel`: a chain
  representing a fundamental class of `H₀(X, B)` gives every point outside `B` a unit coefficient.
* `TauCeti.IsRepresentingChain.isUnit_augment_of_isFundamentalClassRel`: on a space with at most
  one point, such a chain has unit augmentation as soon as some point lies outside `B`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Section 5.2.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

open NormalizedCubicalChain

namespace IsRepresentingChain

variable {k : Type u} [CommRing k] {X : TopCat.{u}} {B : Set X}
  {μ : ((TopPair.ofSubset B).cubicalChainComplex k).homology 0}
  {a : normalizedCubicalChainAlgebra X k}

/-- **A fundamental chain of degree `0` gives every point outside the boundary a unit
coefficient.** Let `X` be a totally disconnected space and `B ⊆ X`. If `a` represents a
fundamental class of `H₀(X, B; k)` relative to `B`, then its `0`-dimensional part gives every point
`r ∉ B` a unit coefficient. -/
theorem isUnit_zeroEquiv_apply_of_isFundamentalClassRel [TotallyDisconnectedSpace X]
    (ha : IsRepresentingChain a μ) (hμ : IsFundamentalClassRel μ) {r : X} (hr : r ∉ B) :
    IsUnit (zeroEquiv X k (a 0) r) := by
  obtain ⟨c, rfl, hc⟩ := (isRepresentingChain_iff _ μ).1 ha
  rw [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact TopPair.isUnit_zeroEquiv_apply_of_span_singularHomologyMap_eq_top hr hc
    ((isFundamentalClassRel_iff μ).1 hμ r hr)

/-- **A fundamental chain of a point has unit augmentation.** Let `X` be a space with at most one
point and `B ⊆ X` a subset missing some point `r`, so that `B` is empty and `X = {r}`. If `a`
represents a fundamental class of `H₀(X, B; k)` relative to `B`, then its `0`-dimensional part has
unit augmentation. -/
theorem isUnit_augment_of_isFundamentalClassRel [Subsingleton X]
    (ha : IsRepresentingChain a μ) (hμ : IsFundamentalClassRel μ) {r : X} (hr : r ∉ B) :
    IsUnit (augment X k (a 0)) := by
  obtain ⟨c, rfl, hc⟩ := (isRepresentingChain_iff _ μ).1 ha
  rw [cubicalChainLof, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  exact TopPair.isUnit_augment_of_span_singularHomologyMap_eq_top hr hc
    ((isFundamentalClassRel_iff μ).1 hμ r hr)

end IsRepresentingChain

end TauCeti
