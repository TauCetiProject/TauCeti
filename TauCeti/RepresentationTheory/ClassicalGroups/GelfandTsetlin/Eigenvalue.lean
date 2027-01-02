/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.CapelliInvariant.HighestWeight
public import TauCeti.Algebra.Lie.GeneralLinear.GelfandInvariant.HighestWeight
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basic
import TauCeti.Algebra.Lie.GeneralLinear.GelfandInvariant.Separation

/-!
# Gelfand-Tsetlin patterns are separated by their Gelfand- and Capelli-invariant eigenvalues

Along the chain of upper-left corners `gl 1 ⊆ gl 2 ⊆ ⋯ ⊆ gl n`, the Gelfand-Tsetlin vector of a
pattern `P` lies, for each `j ≤ n`, in an irreducible `gl j`-submodule whose highest weight is the
row `(P 0 j, …, P (j - 1) j)` of `P`. The Gelfand invariants of `gl j` are central in `U(gl j)`, so
they act on that vector by their highest-weight eigenvalues `TauCeti.gelfandEigenvalue` at this row.
This file proves that the resulting family of scalars determines the pattern: two patterns whose
rows have the same Gelfand-invariant eigenvalues in degrees `1, …, j` at every level `j` are equal.
This is the combinatorial content of the statement that the joint eigencharacter of the
Gelfand-Tsetlin generators separates the Gelfand-Tsetlin basis. Each row is a weakly decreasing
integer sequence, so the statement follows from the separation of dominant weights
`TauCeti.eq_of_forall_gelfandEigenvalue_eq`, applied level by level.

The Capelli invariants of `gl j` are also central in `U(gl j)`, and act on the vector of `P` by
their highest-weight eigenvalues `TauCeti.capelliEigenvalue` at the row of length `j`. The same
argument, with `TauCeti.eq_of_forall_capelliEigenvalue_eq` in place of
`TauCeti.eq_of_forall_gelfandEigenvalue_eq`, shows that these scalars determine the pattern too.

## Main results

* `TauCeti.GTPattern.eq_of_forall_gelfandEigenvalue_eq`: the Gelfand-invariant eigenvalues of the
  rows of a Gelfand-Tsetlin pattern determine the pattern.
* `TauCeti.GTPattern.eq_of_forall_capelliEigenvalue_eq`: the Capelli-invariant eigenvalues of the
  rows of a Gelfand-Tsetlin pattern determine the pattern.

## References

* I. M. Gelfand and M. L. Tsetlin, *Finite-dimensional representations of the group of unimodular
  matrices*, Doklady Akad. Nauk SSSR **71** (1950), 825–828.
* A. Molev, *Yangians and Classical Lie Algebras* (2007), Chapter 7.
-/

public section

namespace TauCeti.GTPattern

variable {n : ℕ}

/-- **The Gelfand-Tsetlin eigencharacter separates patterns.** Over a commutative ring of
characteristic zero, two Gelfand-Tsetlin patterns are equal as soon as, at every level `j ≤ n`,
their rows of length `j` have the same highest-weight eigenvalues of the Gelfand invariants of
`gl j` in degrees `1, …, j`. -/
theorem eq_of_forall_gelfandEigenvalue_eq {K : Type*} [CommRing K] [CharZero K]
    {P Q : GTPattern n}
    (h : ∀ j ≤ n, ∀ r ∈ Finset.Icc 1 j,
      gelfandEigenvalue (fun i : Fin j => (P i j : K)) r =
        gelfandEigenvalue (fun i : Fin j => (Q i j : K)) r) :
    P = Q :=
  ext_of_forall_row_eq fun j hj ↦ TauCeti.eq_of_forall_gelfandEigenvalue_eq (K := K)
    (fun _ b hab ↦ P.entry_anti hab b.isLt) (fun _ b hab ↦ Q.entry_anti hab b.isLt)
    (by simpa using h j hj)

/-- **The Capelli eigencharacter separates patterns.** Over a commutative ring of characteristic
zero, two Gelfand-Tsetlin patterns are equal as soon as, at every level `k ≤ n`, their rows of
length `k` have the same highest-weight eigenvalues of the Capelli invariants of `gl k` in degrees
`1, …, k`. -/
theorem eq_of_forall_capelliEigenvalue_eq {K : Type*} [CommRing K] [CharZero K]
    {P Q : GTPattern n}
    (h : ∀ k ≤ n, ∀ r ∈ Finset.Icc 1 k,
      capelliEigenvalue (fun i : Fin k ↦ (P i k : K)) r =
        capelliEigenvalue (fun i : Fin k ↦ (Q i k : K)) r) :
    P = Q :=
  ext_of_forall_row_eq fun k hk ↦ TauCeti.eq_of_forall_capelliEigenvalue_eq (K := K)
    (fun _ b hab ↦ P.entry_anti hab b.isLt) (fun _ b hab ↦ Q.entry_anti hab b.isLt) (h k hk)

end TauCeti.GTPattern
