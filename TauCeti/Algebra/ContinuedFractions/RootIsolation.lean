/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Squarefree.Basic
public import TauCeti.Algebra.ContinuedFractions.Denominators
public import TauCeti.Order.Interval.Set.UnorderedInterval
import Mathlib.FieldTheory.Perfect
import TauCeti.Order.Interval.Finite

/-!
# Root isolation between consecutive convergents

`Polynomial.countP_roots_between_convs_le_one` gives the isolation conclusion of Vincent's
method over an archimedean ordered field. For a squarefree polynomial, the open interval
between consecutive convergents eventually contains at most one root in the field, counted
with multiplicity. The partial denominators need only be at least one, not integers, and
the continued fraction may terminate.

Unlike the bound on sign variations in Vincent's theorem, this conclusion needs only the
shrinking gaps of `SimpContFract.eventually_abs_convs_sub_convs_succ_lt`: every pair of
distinct points of a finite set is eventually too far apart to fit in one such interval.
This works even for closed intervals and does not require the convergents to have a limit
in the field.

## References

* M. Mignotte, *Mathematics for Computer Algebra*, Springer, 1992, Theorem 5.6, pp. 202–204.
* A. G. Akritas, *Elements of Computer Algebra with Applications*, Wiley, 1989,
  Theorem 7.3.8, p. 366.
-/

public section

open Filter Set

namespace Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- **Isolation between convergents.** Let `f` be squarefree over an Archimedean ordered field
`K` and `c` a simple continued fraction over `K` with partial denominators at least one.
Every sufficiently late pair of consecutive convergents has at most one root of `f` in `K`
strictly between them, counted with multiplicity. -/
theorem countP_roots_between_convs_le_one (f : K[X]) (hf : Squarefree f) (c : SimpContFract K)
    (hc : ∀ n b, (c : GenContFract K).partDens.get? n = some b → 1 ≤ b) :
    ∃ M, ∀ m ≥ M, f.roots.countP (fun x => x ∈ uIoo ((c : GenContFract K).convs m)
      ((c : GenContFract K).convs (m + 1))) ≤ 1 := by
  have hn := nodup_roots (PerfectField.separable_iff_squarefree.mpr hf)
  apply eventually_atTop.1
  filter_upwards [f.roots.toFinset.finite_toSet.eventually_subsingleton_inter_uIcc
    (fun _ hε ↦ c.eventually_abs_convs_sub_convs_succ_lt hc hε)] with m hm
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_card_of_nodup (hn.filter _),
    Multiset.toFinset_filter, Finset.card_le_one_iff_subsingleton]
  simp only [Finset.coe_filter, ← Finset.mem_coe, ← inter_ofPred_eq_sep, ofPred_mem_eq]
  exact hm.anti (inter_subset_inter_right _ uIoo_subset_uIcc_self)

end Polynomial
