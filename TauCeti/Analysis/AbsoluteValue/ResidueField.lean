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
every `x` with `v x ≤ 1` has `v (x - y) < 1` for some `y ∈ s`. For a nonarchimedean `v` on a
field this says that the residue field of its valuation subring is finite
(`AbsoluteValue.hasFiniteResidueField_iff_finite_residueField`). For an archimedean `v` there is
no residue field and the condition has no such meaning: the real absolute value of `ℚ` satisfies
it with `s = {-1/2, 1/2}`. -/
def HasFiniteResidueField {R : Type*} [Ring R] (v : AbsoluteValue R ℝ) : Prop :=
  ∃ s : Finset R, ∀ x, v x ≤ 1 → ∃ y ∈ s, v (x - y) < 1

/-- The defining property of an absolute value with finite residue field. -/
theorem hasFiniteResidueField_iff {R : Type*} [Ring R] {v : AbsoluteValue R ℝ} :
    v.HasFiniteResidueField ↔ ∃ s : Finset R, ∀ x, v x ≤ 1 → ∃ y ∈ s, v (x - y) < 1 :=
  Iff.rfl

/-- Equivalent absolute values have finite residue field simultaneously. -/
theorem IsEquiv.hasFiniteResidueField_iff {R : Type*} [Ring R] {v w : AbsoluteValue R ℝ}
    (h : v.IsEquiv w) : v.HasFiniteResidueField ↔ w.HasFiniteResidueField := by
  -- On the zero ring every absolute value is zero.
  rcases subsingleton_or_nontrivial R with hR | hR
  · obtain rfl : v = w := AbsoluteValue.ext fun x ↦ by simp [Subsingleton.elim x 0]
    rfl
  simp only [HasFiniteResidueField, h.le_one_iff, h.lt_one_iff]

variable {K : Type*} [Field K] {v : AbsoluteValue K ℝ}

/-- A nonarchimedean absolute value on a field has finite residue field if and only if the
residue field of its valuation subring is finite. -/
theorem hasFiniteResidueField_iff_finite_residueField (hv : IsNonarchimedean v) :
    v.HasFiniteResidueField ↔ Finite (ResidueField (v.valuationSubring hv)) := by
  have hres {a b : v.valuationSubring hv} :
      residue (v.valuationSubring hv) a = residue (v.valuationSubring hv) b ↔ v (a - b) < 1 := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, AddSubgroupClass.coe_sub]
  constructor
  · -- The members of `s` in the valuation subring represent every residue class.
    rintro ⟨s, hs⟩
    let t : Set (v.valuationSubring hv) := Subtype.val ⁻¹' (s : Set K)
    have : Finite t := (s.finite_toSet.preimage Subtype.val_injective.injOn).to_subtype
    refine Finite.of_surjective (fun y : t ↦ residue (v.valuationSubring hv) y.val) fun r ↦ ?_
    obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨y, hy, hay⟩ := hs a ((mem_valuationSubring_iff hv).1 a.property)
    have hy1 : v y ≤ 1 := by
      have := hv a (y - a)
      rw [add_sub_cancel, v.map_sub] at this
      exact this.trans (max_le ((mem_valuationSubring_iff hv).1 a.property) hay.le)
    exact ⟨⟨⟨y, (mem_valuationSubring_iff hv).2 hy1⟩, hy⟩, hres.2 (by rwa [v.map_sub])⟩
  · -- A representative of each residue class gives the finite set.
    intro hfin
    classical
    have := Fintype.ofFinite (ResidueField (v.valuationSubring hv))
    choose f hf using residue_surjective (R := v.valuationSubring hv)
    refine ⟨Finset.univ.image fun r ↦ (f r : K), fun x hx ↦ ?_⟩
    let a : v.valuationSubring hv := ⟨x, (mem_valuationSubring_iff hv).2 hx⟩
    exact ⟨f (residue _ a), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      hres.1 (hf (residue _ a)).symm⟩

end AbsoluteValue
