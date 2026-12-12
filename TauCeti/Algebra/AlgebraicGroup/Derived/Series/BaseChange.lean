/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Derived.FreeBaseChange
public import TauCeti.Algebra.AlgebraicGroup.Derived.Series.Basic

/-!
# The derived series commutes with free base change

Let `H` be a commutative Hopf algebra over a commutative ring `k`, and let `K` be a commutative
`k`-algebra that is free as a `k`-module, for instance a field extension of a field `k`. Then
every term of the scheme-theoretic derived series of the affine group of `H` base-changes to the
corresponding term of the derived series of the base change:

```text
  baseChangeHopfIdeal (derivedSeriesDefiningIdeal H n) =
    derivedSeriesDefiningIdeal (baseChange H) n.
```

No smoothness, connectedness, reducedness or finite-type hypothesis is needed. In particular the
derived series of an affine group over a field reaches the identity at the same index as the
derived series of its base change to any extension field, which reduces questions about
termination of the derived series to an algebraically closed field.

This extends `TauCeti.CommHopfAlgCat.baseChangeHopfIdeal_derivedDefiningIdeal`, the case of the
first term, to the whole series. The solvability criterion for geometrically reduced groups over
an arbitrary field in `TauCeti.Algebra.AlgebraicGroup.Solvable.Derived.Series` rests on it.

## Main results

* `CommHopfAlgCat.baseChangeHopfIdeal_derivedSeriesDefiningIdeal`: the derived series commutes
  with free base change.
* `CommHopfAlgCat.derivedSeriesDefiningIdeal_baseChange_eq_augmentation_iff`: along a nonzero
  free base change, the derived series reaches the identity at the same index before and after.

## References

* J. S. Milne, *Algebraic Groups* (2017), §6d.
-/

public section

open _root_.CommHopfAlgCat _root_.CommHopfAlgCat.Hom

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u v w

variable {k : Type u} {K : Type w} [CommRing k] [CommRing K] [Algebra k K]

/-- **The derived series commutes with free base change.** Each term of the scheme-theoretic
derived series of the base change is the base change of the corresponding term. In particular,
this holds for every field extension. -/
@[simp]
theorem baseChangeHopfIdeal_derivedSeriesDefiningIdeal [Module.Free k K]
    (H : _root_.CommHopfAlgCat.{v} k) (n : ℕ) :
    baseChangeHopfIdeal (K := K) (derivedSeriesDefiningIdeal H n) =
      derivedSeriesDefiningIdeal (baseChange (K := K) H) n := by
  induction n with
  | zero =>
    rw [derivedSeriesDefiningIdeal_zero, derivedSeriesDefiningIdeal_zero, baseChangeHopfIdeal_bot]
  | succ n ih =>
    rw [derivedSeriesDefiningIdeal_succ, derivedSeriesDefiningIdeal_succ, ← ih,
      baseChangeHopfIdeal_comapOfSurjective, baseChangeHopfIdeal_derivedDefiningIdeal,
      ← comapOfSurjective_derivedDefiningIdeal
        (quotientBaseChangeIso (K := K) (derivedSeriesDefiningIdeal H n)),
      HopfIdeal.comapOfSurjective_comapOfSurjective]
    congr 1
    exact congrArg _root_.CommHopfAlgCat.Hom.hom
      (mkQuotient_comp_quotientBaseChangeIso_hom (K := K) (derivedSeriesDefiningIdeal H n)).symm

/-- Along a nonzero free base change, in particular along every field extension, the derived
series of the base change reaches the identity at index `n` exactly when the original derived
series does. -/
theorem derivedSeriesDefiningIdeal_baseChange_eq_augmentation_iff [Module.Free k K]
    [Nontrivial K] (H : _root_.CommHopfAlgCat.{v} k) (n : ℕ) :
    derivedSeriesDefiningIdeal (baseChange (K := K) H) n =
        HopfIdeal.augmentation K (baseChange (K := K) H) ↔
      derivedSeriesDefiningIdeal H n = HopfIdeal.augmentation k H := by
  rw [← baseChangeHopfIdeal_derivedSeriesDefiningIdeal, ← baseChangeHopfIdeal_augmentation,
    (baseChangeHopfIdeal_injective (K := K)).eq_iff]

end CommHopfAlgCat
