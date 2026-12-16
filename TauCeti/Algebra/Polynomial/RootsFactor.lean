/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# The factor of a polynomial carrying a selected part of its roots

For a predicate `P` on an integral domain `R` and `p : R[X]`, `Polynomial.rootsFactor P p` is the
product of the linear factors `X - C a` over the roots `a` of `p` that satisfy `P`, counted with
multiplicity. It is monic, it divides `p`, its roots are exactly the roots of `p` satisfying `P`,
and its degree is their number.

## Main definitions

* `Polynomial.rootsFactor P p`: the monic factor of `p` whose roots are the roots of `p`
  satisfying `P`.

## Main results

* `Polynomial.monic_rootsFactor`, `Polynomial.roots_rootsFactor`,
  `Polynomial.natDegree_rootsFactor`, `Polynomial.rootsFactor_dvd`.
-/

public section

noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] (P : R → Prop) [DecidablePred P] (p : R[X])

/-- The monic factor of `p` whose roots are the roots of `p` satisfying `P`, with their
multiplicities: the product of `X - C a` over these roots `a`. -/
def rootsFactor : R[X] :=
  ((p.roots.filter P).map fun a ↦ X - C a).prod

theorem rootsFactor_def : rootsFactor P p = ((p.roots.filter P).map fun a ↦ X - C a).prod :=
  (rfl)

theorem monic_rootsFactor : (rootsFactor P p).Monic :=
  monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a

theorem rootsFactor_ne_zero : rootsFactor P p ≠ 0 :=
  (monic_rootsFactor P p).ne_zero

@[simp]
theorem roots_rootsFactor : (rootsFactor P p).roots = p.roots.filter P :=
  roots_multiset_prod_X_sub_C _

theorem natDegree_rootsFactor :
    (rootsFactor P p).natDegree = Multiset.card (p.roots.filter P) :=
  natDegree_multiset_prod_X_sub_C_eq_card _

theorem rootsFactor_dvd : rootsFactor P p ∣ p :=
  (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (Multiset.filter_le _ _))).trans
    (prod_multiset_X_sub_C_dvd p)

end Polynomial
