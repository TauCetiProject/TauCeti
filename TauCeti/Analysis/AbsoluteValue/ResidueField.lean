/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.ValuationSubring

/-!
# Absolute values with finite residue field

An absolute value `v` has *finite residue field* (`AbsoluteValue.HasFiniteResidueField`) when
there is a finite set `s` such that every `x` with `v x ≤ 1` has `v (x - y) < 1` for some
`y ∈ s`. This is the elementary form, stated without a valuation ring, of the finiteness
condition in the second axiom of Artin and Whaples, beside the discreteness condition
`AbsoluteValue.IsDiscrete`. Axiom 2 imposes it only on nonarchimedean absolute values; for an
archimedean `v` it carries no residue-field meaning.

The condition depends only on the equivalence class of `v`
(`AbsoluteValue.IsEquiv.hasFiniteResidueField_iff`, on any ring). For a
nonarchimedean absolute value on a field it says that the residue field of the valuation subring
`{x | v x ≤ 1}` is finite (`AbsoluteValue.hasFiniteResidueField_iff_finite_residueField`).

## References

* E. Artin and G. Whaples, *Axiomatic characterization of fields by the product formula for
  valuations*, Bull. Amer. Math. Soc. 51 (1945), 469–492, §1.
-/

public section

open IsLocalRing

namespace AbsoluteValue

/-- An absolute value `v` has **finite residue field** if there is a finite set `s` such that
every `x` with `v x ≤ 1` has `v (x - y) < 1` for some `y ∈ s`: the closed unit ball is covered by
finitely many open unit balls. For a nonarchimedean `v` on a field this says that the residue
field of its valuation subring is finite
(`AbsoluteValue.hasFiniteResidueField_iff_finite_residueField`). For an archimedean `v` there is
no residue field and the condition has no such meaning: the real absolute value of `ℚ` satisfies
it with `s = {-1/2, 1/2}`. -/
def HasFiniteResidueField {R S : Type*} [Ring R] [Semiring S] [PartialOrder S]
    (v : AbsoluteValue R S) : Prop :=
  ∃ s : Finset R, ∀ x, v x ≤ 1 → ∃ y ∈ s, v (x - y) < 1

/-- The defining property of an absolute value with finite residue field. -/
theorem hasFiniteResidueField_iff {R S : Type*} [Ring R] [Semiring S] [PartialOrder S]
    {v : AbsoluteValue R S} :
    v.HasFiniteResidueField ↔ ∃ s : Finset R, ∀ x, v x ≤ 1 → ∃ y ∈ s, v (x - y) < 1 :=
  Iff.rfl

/-- Equivalent absolute values have finite residue field simultaneously. -/
theorem IsEquiv.hasFiniteResidueField_iff {R S : Type*} [Ring R] [Semiring S] [PartialOrder S]
    [IsDomain S] {v w : AbsoluteValue R S} (h : v.IsEquiv w) :
    v.HasFiniteResidueField ↔ w.HasFiniteResidueField := by
  -- On the zero ring every absolute value is zero.
  rcases subsingleton_or_nontrivial R with hR | hR
  · obtain rfl : v = w := AbsoluteValue.ext fun x ↦ by simp [Subsingleton.elim x 0]
    rfl
  simp only [HasFiniteResidueField, h.le_one_iff, h.lt_one_iff]

variable {K S : Type*} [Field K] [Semifield S] [LinearOrder S] [IsStrictOrderedRing S]
  {v : AbsoluteValue K S}

/-- A nonarchimedean absolute value on a field has finite residue field if and only if the
residue field of its valuation subring is finite: the open unit balls in the closed unit ball are
the residue classes (`AbsoluteValue.residue_eq_residue_iff_sub_lt_one`). -/
theorem hasFiniteResidueField_iff_finite_residueField (hv : IsNonarchimedean v) :
    v.HasFiniteResidueField ↔ Finite (ResidueField (v.valuationSubring hv)) := by
  constructor
  · -- Every residue class has a representative in the finite set of integral elements of `s`.
    rintro ⟨s, hs⟩
    refine Finite.of_surjective
      (fun y : {y : s // v y ≤ 1} ↦ residue (v.valuationSubring hv)
        ⟨y.val, (mem_valuationSubring_iff hv).2 y.property⟩) fun r ↦ ?_
    obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨y, hy, hay⟩ := hs a ((mem_valuationSubring_iff hv).1 a.property)
    have hy₁ : v y ≤ 1 := by
      simpa using (mem_valuationSubring_iff hv).1
        (sub_mem a.property ((mem_valuationSubring_iff hv).2 hay.le))
    exact ⟨⟨⟨y, hy⟩, hy₁⟩, ((residue_eq_residue_iff_sub_lt_one hv).2 hay).symm⟩
  · -- A representative of each residue class gives the finite set.
    intro hfin
    classical
    have := Fintype.ofFinite (ResidueField (v.valuationSubring hv))
    choose f hf using residue_surjective (R := v.valuationSubring hv)
    refine ⟨Finset.univ.image fun r ↦ (f r : K), fun x hx ↦ ?_⟩
    let a : v.valuationSubring hv := ⟨x, (mem_valuationSubring_iff hv).2 hx⟩
    exact ⟨f (residue _ a), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      (residue_eq_residue_iff_sub_lt_one hv).1 (hf (residue _ a)).symm⟩

end AbsoluteValue
