/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.DenseAffineCover
import TauCeti.Topology.KrullDimension.Irreducible
import TauCeti.Topology.NoetherianSpace.ClosedPoints
import TauCeti.RingTheory.KrullDimension.ZeroLocus

/-!
# An affine open with finite complement on a scheme of dimension at most one

A scheme with finitely many irreducible components has an affine open subset containing the
generic point of every irreducible component
(`AlgebraicGeometry.Scheme.exists_isAffineOpen_mem_and_genericPoints_subset`). On a scheme whose
underlying space is Noetherian of dimension at most one, every point outside such an open is
closed, as it is not the generic point of an irreducible component, and so the complement is a
closed set of closed points, which is finite. This is the starting point for computing the
cohomology of a quasi-coherent sheaf on such a scheme from an affine open with finite complement.

On a Noetherian scheme of dimension at most one, shrinking such an affine open `U` to the basic
open of a non-zero-divisor `a` of `Γ(X, U)` removes only finitely many points: they correspond to
the primes of the Noetherian ring `Γ(X, U)` of dimension at most one containing `a`
(`TauCeti.finite_zeroLocus_singleton_of_forall_notMem_minimalPrimes`).

## Main declarations

* `AlgebraicGeometry.Scheme.exists_isAffineOpen_finite_compl_subset_closedPoints`: a scheme whose
  underlying space is Noetherian of dimension at most one has an affine open containing every
  generic point whose complement is a finite set of closed points.
* `AlgebraicGeometry.IsAffineOpen.finite_compl_basicOpen`: on a Noetherian scheme of dimension at
  most one, the basic open of a non-zero-divisor of an affine open with finite complement has
  finite complement.
-/

public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- **An affine open with finite complement.** A scheme whose underlying space is Noetherian of
dimension at most one has an affine open subset containing the generic point of every irreducible
component, whose complement is a finite set of closed points. -/
theorem exists_isAffineOpen_finite_compl_subset_closedPoints [NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1) :
    ∃ U : X.Opens, IsAffineOpen U ∧ genericPoints X ⊆ U ∧ (U : Set X)ᶜ.Finite ∧
      (U : Set X)ᶜ ⊆ closedPoints X := by
  rcases isEmpty_or_nonempty X with hE | ⟨⟨x⟩⟩
  · exact ⟨⊥, isAffineOpen_bot X, fun y ↦ (IsEmpty.false y).elim, Set.toFinite _,
      fun y ↦ (IsEmpty.false y).elim⟩
  obtain ⟨U, hU, -, hgen⟩ := X.exists_isAffineOpen_mem_and_genericPoints_subset
    NoetherianSpace.finite_irreducibleComponents x
  have hcl : (U : Set X)ᶜ ⊆ closedPoints X := fun x hx ↦
    TauCeti.isClosed_singleton_of_topologicalKrullDim_le_one_of_notMem_genericPoints hX
      fun hgx ↦ hx (hgen hgx)
  exact ⟨U, hU, hgen, U.isOpen.isClosed_compl.finite_of_subset_closedPoints hcl, hcl⟩

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- **Inverting a non-zero-divisor removes finitely many points.** On a Noetherian scheme of
dimension at most one, let `U` be an affine open with finite complement and `a` a non-zero-divisor
of `Γ(X, U)`. Then the basic open `X.basicOpen a` also has finite complement: it misses only the
points outside `U` and the finitely many primes of `Γ(X, U)` containing `a`. -/
theorem IsAffineOpen.finite_compl_basicOpen [IsNoetherian X] {U : X.Opens}
    (hU : IsAffineOpen U) (hX : topologicalKrullDim X ≤ 1) (hfin : (U : Set X)ᶜ.Finite)
    {a : Γ(X, U)} (ha : a ∈ nonZeroDivisors Γ(X, U)) :
    ((X.basicOpen a : X.Opens) : Set X)ᶜ.Finite := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hdim : ringKrullDim Γ(X, U) ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
    exact hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hX
  -- A point outside `X.basicOpen a` lies outside `U` or is the image of a prime containing `a`.
  have hZ := (TauCeti.finite_zeroLocus_singleton_of_forall_notMem_minimalPrimes hdim fun p hp hap ↦
    Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp) hap ha).image
    hU.fromSpec
  rw [hU.fromSpec_image_zeroLocus, X.zeroLocus_singleton] at hZ
  exact (hfin.union hZ).subset fun x hx ↦ (em (x ∈ U)).symm.imp id fun hxU ↦ ⟨hx, hxU⟩

end AlgebraicGeometry
