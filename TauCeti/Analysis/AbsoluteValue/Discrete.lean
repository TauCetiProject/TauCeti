/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.ValuationSubring
public import TauCeti.RingTheory.Valuation.Approximation
public import TauCeti.Topology.Algebra.GroupWithZero.Order
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
import TauCeti.Algebra.GroupWithZero.Range
import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt

/-!
# Discreteness of an absolute value

The elementary condition used in the axioms of Artin and Whaples is a gap below one.
It is invariant under equivalence and, for a nonarchimedean absolute value, says precisely
that the value group is discrete in the positive reals. For a nontrivial absolute value
this is also the criterion for its valuation ring to be a discrete valuation ring.

The bridge is Mathlib's `Subgroup.isCyclic_iff_discreteTopology` applied to the value
group of `AbsoluteValue.toValuation`. The trivial absolute value has a discrete value
group too, but its valuation ring is the whole field.

`AbsoluteValue.exists_uniformizer_of_forall_eq_zpow` gives a uniformizer of a nontrivial absolute
value whose nonzero values are powers of one nonzero real number.

The real absolute value of a `ℤᵐ⁰`-valued valuation is discrete
(`Valuation.isDiscrete_toRealAbsoluteValue`), because such a valuation takes no value strictly
between `exp (-1)` and `1`.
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
theorem isDiscrete_iff_discreteTopology_valueGroup {K : Type*} [DivisionRing K]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) :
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
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, he⟩ :=
      (nhds_basis_Ioo (1 : ℝ≥0ˣ)).exists_inter_eq_singleton_of_mem_discrete
        (SetLike.isDiscrete_iff_discreteTopology.mpr h) u.valueGroup.one_mem
    refine ⟨(a : ℝ≥0), NNReal.coe_lt_coe.mpr (Units.val_lt_val.mpr ha), fun x hx ↦ ?_⟩
    by_contra! hax
    have hax' : (a : ℝ≥0) < u x := by
      simpa only [u, ← NNReal.coe_lt_coe, coe_toValuation_apply] using hax
    have hx' : u x < 1 := by
      simpa only [u, ← NNReal.coe_lt_coe, coe_toValuation_apply, NNReal.coe_one] using hx
    let y : ℝ≥0ˣ := Units.mk0 (u x) (zero_le.trans_lt hax').ne'
    have hy : y < 1 := Units.val_lt_val.mp hx'
    apply hy.ne
    rw [← Set.mem_singleton_iff, ← he]
    exact ⟨⟨Units.val_lt_val.mp hax', hy.trans hb⟩, u.mem_valueGroup (Set.mem_range_self x)⟩

/-- If the nonzero values of a nontrivial absolute value `v` are powers of a real number `c ≠ 0`,
then `v` has a uniformizer: an element `π` with `0 < v π < 1` such that every nonzero value of `v`
is a power of `v π`. -/
theorem exists_uniformizer_of_forall_eq_zpow (hnt : v.IsNontrivial) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = c ^ n) :
    ∃ π : K, 0 < v π ∧ v π < 1 ∧ ∀ x : K, x ≠ 0 → ∃ n : ℤ, v x = v π ^ n := by
  -- The group of nonzero values is contained in the powers of `c`, so it is cyclic.
  let f : Kˣ →* ℝˣ := Units.map v.toMonoidHom
  have hle : f.range ≤ Subgroup.zpowers (Units.mk0 c hc) := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨n, hn⟩ := h x x.ne_zero
    exact ⟨n, Units.ext (by simp [f, hn])⟩
  obtain ⟨g, hg⟩ := f.range.isCyclic_iff_exists_zpowers_eq.mp (Subgroup.isCyclic_of_le hle)
  obtain ⟨p, rfl⟩ : g ∈ f.range := hg ▸ Subgroup.mem_zpowers g
  have hpow (x : K) (hx : x ≠ 0) : ∃ n : ℤ, v x = v p ^ n := by
    obtain ⟨n, hn⟩ : f (Units.mk0 x hx) ∈ Subgroup.zpowers (f p) := hg ▸ ⟨_, rfl⟩
    exact ⟨n, by simpa [f] using congrArg Units.val hn.symm⟩
  have hp : v p ≠ 1 := fun hp ↦ by
    obtain ⟨x, hx0, hx1⟩ := hnt
    obtain ⟨n, hn⟩ := hpow x hx0
    exact hx1 (by rw [hn, hp, one_zpow])
  -- The uniformizer is the generator with value less than `1`.
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · exact ⟨p, v.pos p.ne_zero, hlt, hpow⟩
  · refine ⟨p⁻¹, v.pos (inv_ne_zero p.ne_zero), ?_, fun x hx ↦ ?_⟩
    · rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    · obtain ⟨n, hn⟩ := hpow x hx
      exact ⟨-n, by rw [hn, map_inv₀, inv_zpow, zpow_neg, inv_inv]⟩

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

namespace Valuation

open scoped NNReal WithZero

/-- The real absolute value of a `ℤᵐ⁰`-valued valuation is discrete: the valuation takes no value
strictly between `exp (-1)` and `1`. -/
theorem isDiscrete_toRealAbsoluteValue {K : Type*} [DivisionRing K] (v : Valuation K ℤᵐ⁰) :
    v.toRealAbsoluteValue.IsDiscrete := by
  have h2 : (1 : ℝ≥0) < 2 := one_lt_two
  refine ⟨WithZeroMulInt.toNNReal h2.ne_zero (WithZero.exp (-1)), ?_, fun x hx ↦ ?_⟩
  · exact_mod_cast (WithZeroMulInt.toNNReal_lt_one_iff h2).mpr
      (TauCeti.lt_one_iff_le_exp_neg_one.mpr le_rfl)
  · rw [toRealAbsoluteValue_apply]
    exact_mod_cast (WithZeroMulInt.toNNReal_strictMono h2).monotone
      (TauCeti.lt_one_iff_le_exp_neg_one.mp ((toRealAbsoluteValue_lt_one_iff v).mp hx))

end Valuation
