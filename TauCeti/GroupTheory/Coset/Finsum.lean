/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Sums over a set parametrised by the cosets of a subgroup

Let `M` be a group, `L ≤ M` a subgroup and `r : M → X` a map whose fibres are the left cosets of
`L`, so that `r` parametrises its image by `M ⧸ L`. If translation by some `a ∈ M` multiplies
`F ∘ r` by a constant `c ≠ 1`, then `F` has sum zero over the image of `r`
(`QuotientGroup.finsum_mem_range_eq_zero_of_translate`): the translation permutes `M ⧸ L`.

## Main results

* `QuotientGroup.finsum_mem_range_eq_zero_of_translate`

## Provenance

Adapted from `New.Variety.finsum_mem_range_eq_zero_of_translate` in
`src/Lib/Shimura/TraceFormula/MarkedDefiniteSums.lean` of the community repository
`https://github.com/leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0),
which descends from `https://github.com/lsernau/grh-lean`, Copyright 2026 Anthropic, PBC. The
values lie in any semiring without zero divisors on the right in place of `ℂ`. The companion
finiteness lemma `New.Variety.finite_range_inter_support` is
`QuotientGroup.finite_range_inter_support` in `TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic`.
-/

public section

open Function Set MulAction

namespace QuotientGroup

variable {M X : Type*} [Group M] {L : Subgroup M} {r : M → X}

/-- The descent of `r : M → X` to the left cosets `M ⧸ L` when its fibres are the cosets of `L`. -/
private noncomputable abbrev liftCoset (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L) : M ⧸ L → X :=
  Quotient.lift r fun m m' h ↦ (hr m m').2 (leftRel_apply.1 h)

/-- **Sums that a translation multiplies by a constant `c ≠ 1` vanish.** Let the fibres of `r` be
the cosets of `L`. If translation by `a` multiplies `F ∘ r` by a constant `c ≠ 1`, the sum of `F`
over the image of `r` is zero. -/
theorem finsum_mem_range_eq_zero_of_translate {R : Type*} [Semiring R] [IsRightCancelMulZero R]
    {F : X → R} (hr : ∀ m m' : M, r m = r m' ↔ m⁻¹ * m' ∈ L) {a : M} {c : R} (hc : c ≠ 1)
    (h_translate : ∀ m : M, F (r (a * m)) = c * F (r m)) :
    ∑ᶠ p ∈ range r, F p = 0 := by
  have h_inj : Injective (liftCoset hr) :=
    Quotient.ind₂ fun m m' h ↦ QuotientGroup.eq.2 ((hr m m').1 h)
  -- translation by `a` permutes the cosets and multiplies the sum by `c`
  have h_sum : c * ∑ᶠ q : M ⧸ L, F (liftCoset hr q) = ∑ᶠ q : M ⧸ L, F (liftCoset hr q) := by
    rw [mul_finsum]
    exact finsum_eq_of_bijective (MulAction.toPerm a) (MulAction.toPerm a).bijective
      (Quotient.ind fun m ↦ (h_translate m).symm)
  rw [← (range_quotient_lift (s := leftRel L) _ : range (liftCoset hr) = range r),
    finsum_mem_range h_inj]
  exact eq_zero_of_mul_eq_self_left hc h_sum

end QuotientGroup
