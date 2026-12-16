/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
public import TauCeti.Topology.Algebra.GroupWithZero.Order
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import TauCeti.Algebra.GroupWithZero.Range

/-!
# Discreteness of an absolute value

The elementary condition used in the axioms of Artin and Whaples is a gap below one.
It is invariant under equivalence and, for a nonarchimedean absolute value, says precisely
that the value group is discrete in the positive reals. For a nontrivial absolute value
this is also the criterion for its valuation ring to be a discrete valuation ring.

The bridge is Mathlib's `Subgroup.isCyclic_iff_discreteTopology` applied to the value
group of `AbsoluteValue.toValuation`. The trivial absolute value has a discrete value
group too, but its valuation ring is the whole field.
-/

public section

namespace AbsoluteValue

open scoped NNReal

/-- An absolute value is **discrete** if its values strictly below one are bounded away
from one. -/
def IsDiscrete {R : Type*} [Semiring R] (v : AbsoluteValue R ℝ) : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ x, v x < 1 → v x ≤ c

/-- The gap criterion for discreteness. -/
theorem isDiscrete_iff {R : Type*} [Semiring R] {v : AbsoluteValue R ℝ} :
    v.IsDiscrete ↔ ∃ c : ℝ, c < 1 ∧ ∀ x, v x < 1 → v x ≤ c :=
  Iff.rfl

variable {K : Type*} [Field K] {v w : AbsoluteValue K ℝ}

/-- Equivalent absolute values have a gap below one simultaneously. -/
theorem IsEquiv.isDiscrete_iff (h : v.IsEquiv w) : v.IsDiscrete ↔ w.IsDiscrete := by
  suffices ∀ {a b : AbsoluteValue K ℝ}, a.IsEquiv b → a.IsDiscrete → b.IsDiscrete from
    ⟨this h, this h.symm⟩
  rintro a b hab ⟨c, hc, hbound⟩
  obtain ⟨t, ht, he⟩ := isEquiv_iff_exists_rpow_eq.mp hab
  have hc₀ : 0 ≤ c := by simpa using hbound 0 (by simp)
  refine ⟨c ^ t, Real.rpow_lt_one hc₀ hc ht, fun x hx ↦ ?_⟩
  rw [← congrFun he x]
  exact Real.rpow_le_rpow (a.nonneg x) (hbound x (hab.lt_one_iff.mpr hx)) ht.le

/-- A gap below one is equivalent to discreteness of the group of nonzero values in
`ℝ≥0ˣ`, with its subspace topology. -/
theorem isDiscrete_iff_discreteTopology_valueGroup (hv : IsNonarchimedean v) :
    v.IsDiscrete ↔ DiscreteTopology (v.toValuation hv).valueGroup := by
  let u := v.toValuation hv
  constructor
  · -- A nondiscrete subgroup would be dense, meeting the gap.
    rintro ⟨c, hc, hbound⟩
    rw [← Subgroup.isCyclic_iff_discreteTopology]
    by_contra hn
    obtain ⟨d, hd, hd'⟩ := exists_between (max_lt zero_lt_one hc)
    obtain ⟨hd₀, hcd⟩ := max_lt_iff.mp hd
    let a : ℝ≥0ˣ := Units.mk0 ⟨d, hd₀.le⟩ (ne_of_gt (NNReal.coe_pos.mp hd₀))
    have ha : a < 1 := Units.val_lt_val.mp (NNReal.coe_lt_coe.mp hd')
    obtain ⟨b, hb, hab, hb₁⟩ :=
      (Subgroup.dense_iff_not_isCyclic.mpr hn).exists_between ha
    obtain ⟨x, hx⟩ := MonoidWithZeroHom.mem_valueGroup_iff.mp hb
    have hx' : v x = (b : ℝ≥0) := (coe_toValuation_apply hv x).symm.trans (congrArg _ hx)
    have hxb : v x < 1 := by
      rw [hx']
      exact NNReal.coe_lt_coe.mpr (Units.val_lt_val.mpr hb₁)
    apply (not_lt_of_ge (hbound x hxb))
    rw [hx']
    exact hcd.trans (NNReal.coe_lt_coe.mpr (Units.val_lt_val.mpr hab))
  · -- Take the lower endpoint of an interval isolating one.
    intro h
    rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff] at h
    obtain ⟨s, hs, he⟩ := h
    have h₁ : (1 : ℝ≥0ˣ) ∈ s := by
      simpa using (Set.ext_iff.mp he (1 : u.valueGroup)).mpr rfl
    obtain ⟨a, b, ⟨ha, hb⟩, hs'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hs.mem_nhds h₁)
    refine ⟨(a : ℝ≥0), NNReal.coe_lt_coe.mpr (Units.val_lt_val.mpr ha), fun x hx ↦ ?_⟩
    by_contra! hax
    have hax' : (a : ℝ≥0) < u x := by
      simpa only [u, ← NNReal.coe_lt_coe, coe_toValuation_apply] using hax
    have hx' : u x < 1 := by
      simpa only [u, ← NNReal.coe_lt_coe, coe_toValuation_apply, NNReal.coe_one] using hx
    let y : u.valueGroup := ⟨Units.mk0 (u x) (zero_le.trans_lt hax').ne',
      u.mem_valueGroup (Set.mem_range_self x)⟩
    have hy : (y : ℝ≥0ˣ) ∈ Set.Ioo a 1 := ⟨Units.val_lt_val.mp hax', Units.val_lt_val.mp hx'⟩
    have hy₁ : y = 1 := (Set.ext_iff.mp he y).mp (hs' ⟨hy.1, hy.2.trans hb⟩)
    exact hy.2.ne (congrArg Subtype.val hy₁)

/-- For a nontrivial nonarchimedean absolute value, discreteness is equivalent to the
valuation ring being a discrete valuation ring. -/
theorem isDiscrete_iff_isDiscreteValuationRing (hv : IsNonarchimedean v) (hnt : v.IsNontrivial) :
    v.IsDiscrete ↔ IsDiscreteValuationRing (v.valuationSubring hv) := by
  rw [isDiscrete_iff_discreteTopology_valueGroup hv, ← Subgroup.isCyclic_iff_discreteTopology,
    ← valuationSubring_toValuation hv]
  constructor
  · intro h
    have : (v.toValuation hv).IsNontrivial := by
      obtain ⟨x, hx, hx'⟩ := hnt
      exact ⟨x, by simp [hx], fun he ↦ hx' (by simpa using congrArg NNReal.toReal he)⟩
    infer_instance
  · intro h
    have : (v.toValuation hv).IsRankOneDiscrete :=
      .of_isEquiv (v.toValuation hv).isEquiv_valuation_valuationSubring.symm
    infer_instance

end AbsoluteValue
