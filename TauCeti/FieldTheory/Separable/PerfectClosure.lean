/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import TauCeti.FieldTheory.IntermediateField.Adjoin.AlgebraicIndependent

/-!
# Separable generation of perfect fields

A field extension `E / k` is separably generated (Mathlib's `Algebra.IsSeparablyGenerated`) if it
has a transcendence basis `s` with `E` separable algebraic over `k(s)`. In positive
characteristic a perfect field is separably generated only in the trivial way: a perfect field
`E` of characteristic `p > 0` is separably generated over `k` exactly when it is separable
algebraic over `k`. If `E` were separable over `k(s)`, then `k(s)` would be perfect, but a member
of an algebraically independent family is never a `p`-th power in the field the family generates
(`AlgebraicIndependent.pow_ne_of_mem_adjoin`). In characteristic zero every transcendence basis is
separating, so the characteristic hypothesis cannot be dropped.

This shows that finite generation cannot be dropped from Rosenlicht's criterion
`TauCeti.exists_isTranscendenceBasis_and_isSeparable_of_fixedField_eq_bot`: for an infinite
perfect field `K` of positive characteristic, the `K`-automorphisms of the perfect closure of
`K(t)` fix only `K` (`TauCeti.RatFunc.fixedField_top_eq_bot_of_isPurelyInseparable`), but it is not
separably generated over `K` (`TauCeti.RatFunc.not_isSeparablyGenerated_of_perfectField`), and so
it is not finitely generated over `K` (`TauCeti.RatFunc.not_essFiniteType_of_perfectField`).

## Main results

* `Algebra.isSeparablyGenerated_iff_isSeparable_of_perfectField`: a perfect field of positive
  characteristic is separably generated over `k` if and only if it is separable over `k`.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §3, Lemma and Corollary, pp. 4–5.
* S. MacLane, *Modular fields. I. Separating transcendence bases*, Duke Math. J. 5 (1939),
  372–393.
-/

public section

namespace Algebra

/-- **A perfect field of positive characteristic is separably generated only when separable**:
if `E` is perfect and `k` has prime characteristic `p`, then `E / k` has a separating
transcendence basis if and only if `E` is separable algebraic over `k`.

The characteristic hypothesis cannot be dropped: in characteristic zero every field is perfect and
every transcendence basis is separating, while `ℚ(t)` is not algebraic over `ℚ`. -/
theorem isSeparablyGenerated_iff_isSeparable_of_perfectField (k E : Type*) [Field k] [Field E]
    [Algebra k E] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField E] :
    IsSeparablyGenerated k E ↔ Algebra.IsSeparable k E := by
  refine ⟨fun ⟨s, hs, hsep⟩ ↦ ?_, fun _ ↦ inferInstance⟩
  -- A separating transcendence basis is empty: `k(s)` is perfect, so its members are `p`-th powers.
  have : IsEmpty s := by
    refine ⟨fun y ↦ ?_⟩
    let L := IntermediateField.adjoin k (s : Set E)
    have := perfectField_of_isSeparable_of_perfectField_top L E
    have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
    have : ExpChar L p := .prime Fact.out
    obtain ⟨r, hr⟩ := surjective_frobenius L p ⟨y, IntermediateField.subset_adjoin k _ y.property⟩
    refine hs.1.pow_ne_of_mem_adjoin (Fact.out : p.Prime).one_lt y (r := r) ?_ ?_
    · simp
    · simpa [frobenius_def] using congrArg Subtype.val hr
  rw [isSeparable_iff_isSeparablyGenerated_and_isAlgebraic]
  exact ⟨⟨s, hs, hsep⟩, hs.isEmpty_iff_isAlgebraic.1 this⟩

end Algebra
