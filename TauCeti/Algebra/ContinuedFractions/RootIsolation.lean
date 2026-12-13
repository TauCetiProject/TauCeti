/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import TauCeti.Algebra.ContinuedFractions.Denominators
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.FieldTheory.Perfect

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

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

/-- For a simple continued fraction with partial denominators at least one, the closed interval
between consecutive convergents eventually meets a given finite set in at most one point. -/
theorem SimpContFract.eventually_subsingleton_inter_uIcc_convs (c : SimpContFract K)
    (hc : ∀ n b, (c : GenContFract K).partDens.get? n = some b → 1 ≤ b)
    {s : Set K} (hs : s.Finite) :
    ∀ᶠ m in atTop, (s ∩ uIcc ((c : GenContFract K).convs m)
      ((c : GenContFract K).convs (m + 1))).Subsingleton := by
  let q := (c : GenContFract K).convs
  have hpair : ∀ᶠ m in atTop, ∀ x ∈ s, ∀ y ∈ s,
      x ∈ uIcc (q m) (q (m + 1)) → y ∈ uIcc (q m) (q (m + 1)) → x = y := by
    refine hs.eventually_all.mpr fun x _ => hs.eventually_all.mpr fun y _ => ?_
    by_cases h : x = y
    · exact Eventually.of_forall fun _ _ _ => h
    filter_upwards [c.eventually_abs_convs_sub_convs_succ_lt hc
      (abs_pos.mpr (sub_ne_zero.mpr h))] with m hm
    intro hx hy
    rw [abs_sub_comm] at hm
    exact (hm.not_ge (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hy hx))).elim
  filter_upwards [hpair] with m hm
  exact fun x hx y hy => hm x hx.1 y hy.1 hx.2 hy.2

namespace Polynomial

/-- **Isolation between convergents.** For a squarefree polynomial and a simple continued
fraction with partial denominators at least one, every sufficiently late pair of consecutive
convergents has at most one root strictly between them, counted with multiplicity. -/
theorem countP_roots_between_convs_le_one {f : K[X]} (hf : Squarefree f) (c : SimpContFract K)
    (hc : ∀ n b, (c : GenContFract K).partDens.get? n = some b → 1 ≤ b) :
    ∃ M, ∀ m ≥ M, f.roots.countP (fun x =>
      min ((c : GenContFract K).convs m) ((c : GenContFract K).convs (m + 1)) < x ∧
        x < max ((c : GenContFract K).convs m) ((c : GenContFract K).convs (m + 1))) ≤ 1 := by
  have hn := nodup_roots (PerfectField.separable_iff_squarefree.mpr hf)
  apply eventually_atTop.1
  filter_upwards [c.eventually_subsingleton_inter_uIcc_convs hc f.roots.toFinset.finite_toSet]
    with m hm
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_card_of_nodup (hn.filter _),
    Multiset.toFinset_filter, Finset.card_le_one_iff_subsingleton]
  rw [← Icc_min_max] at hm
  refine hm.anti fun x hx => ?_
  obtain ⟨hr, hbetween⟩ := Finset.mem_filter.mp hx
  exact ⟨hr, Ioo_subset_Icc_self hbetween⟩

end Polynomial
