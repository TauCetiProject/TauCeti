/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Zero
public import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression

/-!
# Degree-zero cohomology of a CW complex with values in a local system

A class of `H⁰(X; L)`, for a local coefficient system `L` on a space `X`, is a flat section of `L`:
a family of values, one in each fibre, which transport along paths carries to one another. When `X`
is a relative CW complex, every point is joined by a path to a point of the `0`-skeleton, so the
class is determined by its values there
(`TauCeti.LocalCoefficientSystem.cohomology₀_hom_ext_of_mem_skeletonLT`).

## Main results

* `TauCeti.LocalCoefficientSystem.cohomology₀_hom_ext_of_mem_skeletonLT`: morphisms into
  `H⁰(X; L)` which agree after evaluation at the points of the `0`-skeleton are equal.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.H (cohomology with local coefficients).
-/

public section

open CategoryTheory Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

namespace LocalCoefficientSystem

/-- **A class of `H⁰(X; L)` on a relative CW complex is determined by its values at the points of
the `0`-skeleton**, which contains the base: every point is joined by a path to a point of the
`0`-skeleton, and the values of a class are carried to one another by transport. -/
lemma cohomology₀_hom_ext_of_mem_skeletonLT {X : _root_.TopCat.{u}} [T2Space X]
    {D : Set X} [RelCWComplex (univ : Set X) D] {R : Type*} [Ring R]
    {L : LocalCoefficientSystem R X} {N : ModuleCat R} {φ ψ : N ⟶ L.cohomology 0}
    (h : ∀ x ∈ (skeletonLT (univ : Set X) ((0 + 1 : ℕ) : ℕ∞) : Set X),
      φ ≫ L.cohomology₀Eval x = ψ ≫ L.cohomology₀Eval x) : φ = ψ := by
  refine cohomology₀_hom_ext L fun x ↦ ?_
  obtain ⟨a, ⟨γ⟩⟩ := exists_joined_skeletonLT (C := (univ : Set X)) (n := 0) rfl
    (skeletonLT (univ : Set X) _).subset_complex ⟨x, mem_univ x⟩
  let e : FundamentalGroupoid.mk a.val ⟶ FundamentalGroupoid.mk x :=
    Path.Homotopic.Quotient.mk (γ.map continuous_subtypeVal)
  rw [← map_cohomology₀Eval L e, reassoc_of% (h a.val a.property)]

end LocalCoefficientSystem

end TauCeti
