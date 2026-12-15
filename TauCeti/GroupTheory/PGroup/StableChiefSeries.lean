/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import TauCeti.GroupTheory.Nilpotent.StableChiefSeries

/-!
# Elementary abelian factors of chief series of `p`-groups with operators

Let a monoid `Γ` act by endomorphisms on a nilpotent group `G`, for instance a finite `p`-group.
By `TauCeti.GroupTheory.Nilpotent.StableChiefSeries`, the `Γ`-chief series of `G` are its maximal
central `Γ`-series, and their factors are abelian with no `Γ`-stable subgroups other than the
trivial ones. This file shows that when `G` is moreover a `p`-group these factors have exponent
dividing `p`. Hence every factor of a maximal central `Γ`-series of a finite `p`-group is a nonzero
`𝔽_p`-vector space on which `Γ` acts with no stable subspace other than `0` and the whole space,
that is, a simple `𝔽_p[Γ]`-module; by the Jordan–Hölder theorem
`TauCeti.StableChiefSeries.exists_equiv_factorIso` the multiset of these modules does not depend
on the series. The results here are stated for the factor groups and their `Γ`-actions; the
`𝔽_p`-module structure is not constructed.

For a covering `x ⋖ y`, centrality makes the elements of `y` whose `p`-th power lies in `x` a
`Γ`-stable normal subgroup (`TauCeti.StableNormalSubgroup.torsionBy`) strictly above `x`, hence
equal to `y`.

## Main results

* `TauCeti.StableNormalSubgroup.pow_mem_of_covBy`: for a nilpotent `p`-group, the factor of a
  covering has exponent dividing `p`.
* `TauCeti.StableNormalSubgroup.pow_eq_one_of_covBy`: the same, stated in the factor group.

## References

* N. Fakhruddin, C. Khare, S. Patrikis, *Lifting and automorphy of reducible mod `p` Galois
  representations over global fields*, Invent. Math. 228 (2022), Appendix A, before Lemma A.3.
-/

public section

open Subgroup

namespace TauCeti.StableNormalSubgroup

variable {Γ G : Type*} [Monoid Γ] [Group G] [MulDistribMulAction Γ G]
  {x y : StableNormalSubgroup Γ G}

/-- **The factors of a `Γ`-chief series of a nilpotent `p`-group have exponent dividing `p`.** If
`x ⋖ y` among the `Γ`-stable normal subgroups, then `a ^ p ∈ x` for every `a ∈ y`. -/
theorem pow_mem_of_covBy {p : ℕ} (hG : IsPGroup p G) [Group.IsNilpotent G] (h : x ⋖ y) {a : G}
    (ha : a ∈ (y : Subgroup G)) : a ^ p ∈ (x : Subgroup G) := by
  let K := x.torsionBy y (commutator_le_of_covBy h) p
  have hxK : x ≤ K := fun b hb ↦ mem_torsionBy.mpr ⟨Subtype.coe_le_coe.mpr h.le hb, pow_mem hb p⟩
  -- Some `b ∈ y` lies outside `x` but has `b ^ p ∈ x`: take a suitable `p`-power of any
  -- element of `y` outside `x`.
  have hxK' : x ≠ K := by
    obtain ⟨b, hby, hbx⟩ := exists_mem_notMem_of_lt (Subtype.coe_lt_coe.mpr h.lt)
    obtain ⟨k, hk⟩ := hG b
    have hex : ∃ n, b ^ p ^ n ∈ (x : Subgroup G) := ⟨k, hk ▸ one_mem _⟩
    classical
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero fun h0 : Nat.find hex = 0 ↦
      hbx (by simpa [h0] using Nat.find_spec hex)
    refine fun he ↦ Nat.find_min hex (by omega : m < Nat.find hex) ?_
    have hmem : b ^ p ^ m ∈ (K : Subgroup G) := mem_torsionBy.mpr ⟨pow_mem hby _, by
      rw [← pow_mul, ← pow_succ, ← hm]
      exact Nat.find_spec hex⟩
    exact he ▸ hmem
  rcases h.eq_or_eq hxK (Subtype.coe_le_coe.mp fun b hb ↦ (mem_torsionBy.mp hb).1) with hKx | hKy
  · exact absurd hKx.symm hxK'
  · exact (mem_torsionBy.mp ((congrArg Subtype.val hKy).ge ha)).2

/-- The factor of a covering of `Γ`-stable normal subgroups of a nilpotent `p`-group has exponent
dividing `p`. -/
theorem pow_eq_one_of_covBy {p : ℕ} (hG : IsPGroup p G) [Group.IsNilpotent G] (h : x ⋖ y)
    (q : x.Factor y) : q ^ p = 1 :=
  QuotientGroup.induction_on q fun a ↦ by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_subgroupOf, coe_pow]
    exact pow_mem_of_covBy hG h a.property

end TauCeti.StableNormalSubgroup
