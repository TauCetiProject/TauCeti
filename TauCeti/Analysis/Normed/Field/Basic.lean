/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Algebra.Order.Archimedean.Basic

/-!
# Separating radii by norms of a nontrivially normed field, and solving norm equations

In a nontrivially normed field `𝕜` the norms need not be dense, so two radii `0 < r < s` need not
be separated by the norm of an element of `𝕜`. Even so, `NormedField.exists_norm_lt_forall_norm_le`
gives a nonzero scalar of norm below `s` dominating all norms below `r`.
The radii are separated after raising to a power.
`NormedField.exists_pow_lt_norm_lt_pow` gives `m > 0` and `c : 𝕜` with `rᵐ < ‖c‖ < sᵐ`, also for
`r = 0`. Compare `NormedField.exists_lt_norm_lt`, which separates the radii themselves in a densely
normed field. Iterating, the norms of a sequence in a densely normed field decrease strictly inside
any interval `(r, s)`: `NormedField.exists_strictAnti_norm_mem_Ioo`.
Over an algebraically closed field `m`-th roots exist, so the radii themselves are separated:
`NormedField.exists_lt_norm_lt_of_isAlgClosed`. So such a sequence exists there too:
`NormedField.exists_strictAnti_norm_mem_Ioo_of_isAlgClosed`.
If instead the norms accumulate at `1`, then for `r < 1` and any `n` some `ϖ` with `‖ϖ‖ < 1` has
`r < ‖ϖ‖ ^ n`: `NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt`.

The same roots solve norm equations: over an algebraically closed normed field, every norm `‖c‖`
is an `N`-th power `‖d‖ ^ N` for every `N > 0` (`NormedField.exists_norm_pow_eq_of_isAlgClosed`),
and for a multiset `s` containing `0` and any `c`, some `d` has `∏_{a ∈ s} max ‖d‖ ‖a‖ = ‖c‖`
(`NormedField.exists_prod_map_max_norm_eq_of_isAlgClosed`). For a nonarchimedean norm the left
side is the Gauss norm at radius `‖d‖` of the polynomial with roots `s`, so `‖d‖` is a radius at
which that Gauss norm equals `‖c‖`.

A normed field whose norm takes every positive real value is densely normed
(`DenselyNormedField.ofForallExistsNormEq`).

Finally, `NormedField.iSup_eNorm_eq_top` records that the extended norms of a nontrivially normed
field have supremum `⊤`, `TauCeti.norm_sub_div_le_of_dist_inv_mul_le` turns a bound on the
ratio `w⁻¹ * F` near `c⁻¹` into a relative error bound for `F - w / c`,
`TauCeti.norm_pow_div_le_norm_inv` bounds `‖z ^ m / a‖` by `‖a⁻¹‖` when `‖z‖ ≤ 1`,
`TauCeti.norm_div_sub_one_le` bounds `‖D / x - 1‖` by `(‖D - 1‖ + ‖x - 1‖) / (1 - ‖x - 1‖)`,
`TauCeti.norm_zpow_le_max_of_norm_le` bounds `‖z ^ m‖ ≤ max ‖z₀ ^ m‖ ‖z₁ ^ m‖` for
`‖z₀‖ ≤ ‖z‖ ≤ ‖z₁‖` (`z₀ ≠ 0`) and `m : ℤ`, and
`TauCeti.norm_inv_sub_inv_of_norm_eq_one` (with `b = 1` specialization
`TauCeti.norm_inv_sub_one_eq_of_norm_eq_one`) shows `‖a⁻¹ - b⁻¹‖ = ‖a - b‖` for unit-norm elements
(adapted from `New.Selmer.ellVal_inv_sub_inv` in `src/New/Congruences/Selmer/StickelbergerLine.lean`
of https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

/-- The inverse of an element of norm greater than one has norm less than one. -/
theorem TauCeti.norm_inv_lt_one_of_one_lt_norm {K : Type*} [NormedDivisionRing K]
    {j : K} (hj : 1 < ‖j‖) : ‖j⁻¹‖ < 1 := by
  simpa only [norm_inv] using inv_lt_one_of_one_lt₀ hj

/-- A power of an element of norm at most one, divided by `a`, has norm at most `‖a⁻¹‖`. -/
theorem TauCeti.norm_pow_div_le_norm_inv {K : Type*} [NormedDivisionRing K] {z : K}
    (hz : ‖z‖ ≤ 1) (m : ℕ) (a : K) : ‖z ^ m / a‖ ≤ ‖a⁻¹‖ := by
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

/-- In a normed division ring, elements of norm `1` satisfy `‖a⁻¹ - b⁻¹‖ = ‖a - b‖`. -/
theorem TauCeti.norm_inv_sub_inv_of_norm_eq_one {K : Type*} [NormedDivisionRing K] {a b : K}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a⁻¹ - b⁻¹‖ = ‖a - b‖ := by
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by simp [ha])
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by simp [hb])
  simpa [ha, hb, dist_eq_norm] using dist_inv_inv₀ ha0 hb0

/-- In a normed division ring, an element of norm `1` satisfies `‖x⁻¹ - 1‖ = ‖x - 1‖`. -/
theorem TauCeti.norm_inv_sub_one_eq_of_norm_eq_one {K : Type*} [NormedDivisionRing K] {x : K}
    (hx : ‖x‖ = 1) : ‖x⁻¹ - 1‖ = ‖x - 1‖ := by
  simpa using norm_inv_sub_inv_of_norm_eq_one hx norm_one

namespace NormedField

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜]

/-- Over a nontrivially normed field `𝕜`, the norms are unbounded, so `⨆ x : 𝕜, ‖x‖ₑ = ⊤`. -/
@[simp]
theorem iSup_eNorm_eq_top : (⨆ x : 𝕜, ‖x‖ₑ) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨x, hx⟩ := exists_lt_nnNorm 𝕜 r
  exact (ENNReal.coe_le_coe.mpr hx.le).trans (le_iSup (fun y : 𝕜 ↦ ‖y‖ₑ) x)

open Set in
/-- Given positive radii `t < R`, some nonzero scalar has norm below `R` dominating
all norms strictly below `t`. -/
theorem exists_norm_lt_forall_norm_le
    {t R : ℝ} (ht₀ : 0 < t) (ht : t < R) :
    ∃ a : 𝕜, a ≠ 0 ∧ ‖a‖ < R ∧ ∀ b : 𝕜, ‖b‖ < t → ‖b‖ ≤ ‖a‖ := by
  have hR : 0 < R := ht₀.trans ht
  -- Pick a norm below R dominating every norm below t. Multiplication by any
  -- ratio b/a with ‖b‖ < t preserves the cut below R if ‖a‖ is close to its supremum.
  let S := norm '' {c : 𝕜 | ‖c‖ < R}
  have hbd : BddAbove S := ⟨R, by rintro _ ⟨c, hc, rfl⟩; exact le_of_lt hc⟩
  obtain ⟨u, hu, huR⟩ := NormedField.exists_norm_lt 𝕜 hR
  have huS : ‖u‖ ∈ S := ⟨u, huR, rfl⟩
  have hS := hu.trans_le (le_csSup hbd huS)
  have hlt : sSup S * t / R < sSup S :=
    (div_lt_iff₀ hR).mpr (mul_lt_mul_of_pos_left ht hS)
  obtain ⟨_, ⟨a, haR, rfl⟩, hat⟩ := exists_lt_of_lt_csSup ⟨_, huS⟩ hlt
  have ha₀ : 0 < ‖a‖ := (div_pos (mul_pos hS ht₀) hR).trans hat
  refine ⟨a, norm_pos_iff.mp ha₀, haR, fun b hbt ↦ le_of_not_gt fun hab ↦ ?_⟩
  apply (div_lt_self hS ((one_lt_div ha₀).mpr hab)).not_ge
  refine csSup_le ⟨_, huS⟩ ?_
  rintro _ ⟨c, hcR, rfl⟩
  rw [le_div_iff₀ (div_pos (ha₀.trans hab) ha₀), ← norm_div, ← norm_mul]
  apply le_csSup hbd
  refine ⟨_, ?_, rfl⟩
  rw [mem_ofPred_eq, norm_mul, norm_div, ← mul_div_assoc, div_lt_iff₀ ha₀, mul_comm R]
  exact (mul_le_mul (le_csSup hbd ⟨c, hcR, rfl⟩) hbt.le (norm_nonneg _) hS.le).trans_lt
    ((div_lt_iff₀ hR).mp hat)

/-- **Two radii `0 ≤ r < s` are separated by a norm after raising to a power**: there are `m > 0`
and `c : 𝕜` with `rᵐ < ‖c‖ < sᵐ`. -/
theorem exists_pow_lt_norm_lt_pow {r s : ℝ} (hr₀ : 0 ≤ r) (hlt : r < s) :
    ∃ (m : ℕ) (c : 𝕜), 0 < m ∧ r ^ m < ‖c‖ ∧ ‖c‖ < s ^ m := by
  obtain ⟨c, hc₀, hc₁⟩ := exists_norm_lt_one 𝕜
  obtain ⟨n, m, hn, hl, hr⟩ := TauCeti.exists_pow_lt_zpow_lt_pow hr₀ hlt hc₀ hc₁
  exact ⟨n, c ^ m, hn, by rwa [norm_zpow], by rwa [norm_zpow]⟩

/-- **The norms of an algebraically closed nontrivially normed field are dense**: two radii
`0 ≤ r < s` are separated by the norm of an element. This is the conclusion of
`NormedField.exists_lt_norm_lt` without a `DenselyNormedField` instance. -/
theorem exists_lt_norm_lt_of_isAlgClosed [IsAlgClosed 𝕜] {r s : ℝ} (hr₀ : 0 ≤ r) (hlt : r < s) :
    ∃ c : 𝕜, r < ‖c‖ ∧ ‖c‖ < s := by
  obtain ⟨m, c, hm₀, hm, hc⟩ := exists_pow_lt_norm_lt_pow 𝕜 hr₀ hlt
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hm₀
  rw [norm_pow] at hm hc
  exact ⟨d, (pow_lt_pow_iff_left₀ hr₀ (norm_nonneg d) hm₀.ne').mp hm,
    (pow_lt_pow_iff_left₀ (norm_nonneg d) (hr₀.trans hlt.le) hm₀.ne').mp hc⟩

/-- **The norms of a densely normed field contain a strictly decreasing sequence in any interval**
`(r, s)` with `0 ≤ r < s`. -/
theorem exists_strictAnti_norm_mem_Ioo (𝕜 : Type*) [DenselyNormedField 𝕜] {r s : ℝ} (hr₀ : 0 ≤ r)
    (hlt : r < s) : ∃ c : ℕ → 𝕜, StrictAnti (fun n ↦ ‖c n‖) ∧ ∀ n, ‖c n‖ ∈ Set.Ioo r s := by
  -- `next y` has norm strictly between `r` and `‖y‖` whenever `r < ‖y‖`
  have hnext (y : 𝕜) : ∃ z : 𝕜, r < ‖y‖ → r < ‖z‖ ∧ ‖z‖ < ‖y‖ := by
    by_cases hy : r < ‖y‖
    · obtain ⟨z, hz⟩ := exists_lt_norm_lt 𝕜 hr₀ hy
      exact ⟨z, fun _ ↦ hz⟩
    · exact ⟨0, fun h ↦ (hy h).elim⟩
  choose next hnext using hnext
  obtain ⟨c₀, hc₀⟩ := exists_lt_norm_lt 𝕜 hr₀ hlt
  have hmem (n : ℕ) : r < ‖next^[n] c₀‖ ∧ ‖next^[n] c₀‖ < s := by
    induction n with
    | zero => exact hc₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hnext _ ih.1).1, (hnext _ ih.1).2.trans ih.2⟩
  refine ⟨fun n ↦ next^[n] c₀, strictAnti_nat_of_succ_lt fun n ↦ ?_, hmem⟩
  simpa only [Function.iterate_succ_apply'] using (hnext _ (hmem n).1).2

/-- **The norms of an algebraically closed nontrivially normed field contain a strictly decreasing
sequence in any interval** `(r, s)` with `0 ≤ r < s`. -/
theorem exists_strictAnti_norm_mem_Ioo_of_isAlgClosed [IsAlgClosed 𝕜] {r s : ℝ} (hr₀ : 0 ≤ r)
    (hlt : r < s) : ∃ c : ℕ → 𝕜, StrictAnti (fun n ↦ ‖c n‖) ∧ ∀ n, ‖c n‖ ∈ Set.Ioo r s :=
  let _ : DenselyNormedField 𝕜 :=
    { (inferInstance : NormedField 𝕜) with
      lt_norm_lt := fun _ _ ↦ exists_lt_norm_lt_of_isAlgClosed 𝕜 }
  exists_strictAnti_norm_mem_Ioo 𝕜 hr₀ hlt

/-- **If the norms of `𝕜` accumulate at `1`, some element of norm less than one has `n`-th power
of norm above any `r < 1`**: for every `n` some `ϖ` with `0 < ‖ϖ‖ < 1` has `r < ‖ϖ‖ ^ n`. The
accumulation hypothesis already makes the norm of `𝕜` nontrivial. -/
theorem exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt {𝕜 : Type*} [NormedDivisionRing 𝕜]
    (hacc : ∀ ε : ℝ, 1 < ε → ∃ x : 𝕜, 1 < ‖x‖ ∧ ‖x‖ < ε) {r : ℝ} (hr : r < 1) (n : ℕ) :
    ∃ ϖ : 𝕜, 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ r < ‖ϖ‖ ^ n := by
  -- take `ϖ = x⁻¹` for some `x` with `1 < ‖x‖` and `r < ‖x‖⁻¹ ^ n`
  suffices ∃ x : 𝕜, 1 < ‖x‖ ∧ r < ‖x‖⁻¹ ^ n by
    obtain ⟨x, hx1, hxr⟩ := this
    refine ⟨x⁻¹, ?_, ?_, ?_⟩ <;> rw [norm_inv]
    exacts [inv_pos.mpr (zero_lt_one.trans hx1), inv_lt_one_of_one_lt₀ hx1, hxr]
  obtain ⟨x₀, hx₀, -⟩ := hacc 2 one_lt_two
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨x₀, hx₀, by simpa using hr⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · exact ⟨x₀, hx₀, hr0.trans_lt (pow_pos (inv_pos.mpr (zero_lt_one.trans hx₀)) n)⟩
  -- otherwise take `1 < ‖x‖ < r ^ (-1 / n)`
  obtain ⟨x, hx1, hxε⟩ := hacc (r⁻¹ ^ (n : ℝ)⁻¹)
    (Real.one_lt_rpow ((one_lt_inv₀ hr0).mpr hr) (by simpa using Nat.pos_of_ne_zero hn))
  have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx1
  refine ⟨x, hx1, ?_⟩
  rw [inv_pow, lt_inv_comm₀ hr0 (by positivity)]
  calc ‖x‖ ^ n < (r⁻¹ ^ (n : ℝ)⁻¹) ^ n := pow_lt_pow_left₀ hxε hx0.le hn
    _ = r⁻¹ := Real.rpow_inv_natCast_pow (by positivity) hn

/-- **Every norm is an `N`-th power of a norm over an algebraically closed field**: for every `c`
and every `N > 0`, an `N`-th root `d` of `c` satisfies `‖d‖ ^ N = ‖c‖`. -/
theorem exists_norm_pow_eq_of_isAlgClosed {𝕜 : Type*} [NormedField 𝕜] [IsAlgClosed 𝕜] (c : 𝕜)
    {N : ℕ} (hN : 0 < N) : ∃ d : 𝕜, ‖d‖ ^ N = ‖c‖ := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c hN
  exact ⟨d, by rw [← norm_pow, hd]⟩

/-- **Solving `∏_{a ∈ s} max ‖d‖ ‖a‖ = ‖c‖` over an algebraically closed field**: if `0 ∈ s`, then
for every `c` some `d` satisfies this equation. For a nonarchimedean norm its left side is the
Gauss norm at radius `‖d‖` of the polynomial `∏_{a ∈ s} (T - a)`, so `‖d‖` is a radius at which
that Gauss norm equals `‖c‖`. -/
theorem exists_prod_map_max_norm_eq_of_isAlgClosed {𝕜 : Type*} [NormedField 𝕜] [IsAlgClosed 𝕜]
    {s : Multiset 𝕜} (hs : 0 ∈ s) (c : 𝕜) :
    ∃ d : 𝕜, (s.map fun a ↦ max ‖d‖ ‖a‖).prod = ‖c‖ := by
  set φ : ℝ → ℝ := fun t ↦ (s.map fun a ↦ max t ‖a‖).prod with hφ
  have hφ₀ : φ 0 = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨0, hs, by simp⟩)
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨0, by rw [norm_zero]; exact hφ₀⟩
  -- a real solution `r > 0` exists by the intermediate value theorem; at `r` the left side is
  -- `r ^ m ‖∏_{‖a‖ > r} a‖` with `m ≥ 1`, so `r` is the norm of an `m`-th root in `𝕜`
  -- `φ` is continuous, vanishes at `0` and is at least `t` for `t ≥ 1`
  have hcont : Continuous φ :=
    continuous_multiset_prod _ fun a _ ↦ continuous_id.max continuous_const
  set t₁ := max 1 ‖c‖
  have ht₁ : ‖c‖ ≤ φ t₁ := by
    have hcard : Multiset.card s ≠ 0 := (Multiset.card_pos_iff_exists_mem.mpr ⟨0, hs⟩).ne'
    calc ‖c‖ ≤ t₁ := le_max_right _ _
      _ ≤ t₁ ^ Multiset.card s := le_self_pow₀ (le_max_left _ _) hcard
      _ = (s.map fun _ ↦ t₁).prod := by simp
      _ ≤ φ t₁ := Multiset.prod_map_le_prod_map₀ _ _
          (fun _ _ ↦ zero_le_one.trans (le_max_left _ _)) fun _ _ ↦ le_max_left _ _
  obtain ⟨r, ⟨hr₀, -⟩, hφr⟩ := intermediate_value_Icc (zero_le_one.trans (le_max_left _ _))
    hcont.continuousOn ⟨hφ₀.symm ▸ norm_nonneg c, ht₁⟩
  have hr : 0 < r := by
    refine hr₀.lt_of_ne fun h ↦ hc ?_
    rw [← h, hφ₀] at hφr
    exact norm_eq_zero.mp hφr.symm
  -- split `s` into the elements of norm at most `r` and the others
  set s₁ := s.filter fun a ↦ ‖a‖ ≤ r
  set s₂ := s.filter fun a ↦ ¬ ‖a‖ ≤ r
  have hsplit : φ r = r ^ Multiset.card s₁ * ‖s₂.prod‖ := by
    have h₁ : s₁.map (fun a ↦ max r ‖a‖) = s₁.map fun _ ↦ r :=
      Multiset.map_congr rfl fun a ha ↦ max_eq_left (Multiset.mem_filter.mp ha).2
    have h₂ : s₂.map (fun a ↦ max r ‖a‖) = s₂.map norm :=
      Multiset.map_congr rfl fun a ha ↦ max_eq_right (le_of_not_ge (Multiset.mem_filter.mp ha).2)
    simp only [hφ]
    rw [← Multiset.filter_add_not (fun a ↦ ‖a‖ ≤ r) s, Multiset.map_add, Multiset.prod_add, h₁, h₂,
      Multiset.norm_prod, Multiset.map_const', Multiset.prod_replicate]
  have hm : Multiset.card s₁ ≠ 0 := (Multiset.card_pos_iff_exists_mem.mpr
    ⟨0, Multiset.mem_filter.mpr ⟨hs, by simpa using hr.le⟩⟩).ne'
  have hs₂ : s₂.prod ≠ 0 := Multiset.prod_ne_zero fun h ↦
    (Multiset.mem_filter.mp h).2 (by simpa using hr.le)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (c / s₂.prod) (Nat.pos_of_ne_zero hm)
  have hdr : ‖d‖ = r := by
    rw [← pow_left_inj₀ (norm_nonneg d) hr.le hm, ← norm_pow, hd, norm_div,
      div_eq_iff (norm_ne_zero_iff.mpr hs₂), ← hsplit, hφr]
  exact ⟨d, by rw [hdr]; exact hφr⟩

end NormedField

/-- A normed field whose norm takes every positive real value is densely normed. The underlying
normed field is the given one, so that over a `NontriviallyNormedField` this structure induces the
original `NontriviallyNormedField` up to structure eta. -/
@[expose, instance_reducible]
def DenselyNormedField.ofForallExistsNormEq {𝕜 : Type*} [h' : NormedField 𝕜]
    (h : ∀ r : ℝ, 0 < r → ∃ x : 𝕜, ‖x‖ = r) : DenselyNormedField 𝕜 where
  toNormedField := h'
  lt_norm_lt r₁ r₂ h₀ hr := by
    obtain ⟨x, hx⟩ := h ((r₁ + r₂) / 2) (by linarith)
    exact ⟨x, by linarith, by linarith⟩

namespace TauCeti

/-- A bound on the ratio `w⁻¹ * F` near `c⁻¹` is a relative error bound for `w / c`: if
`dist (w⁻¹ * F) c⁻¹ ≤ η / ‖c‖` and `w ≠ 0`, then `‖F - w / c‖ ≤ η * ‖w / c‖`. In a field the
ratio `w⁻¹ * F` is `F / w`. -/
theorem norm_sub_div_le_of_dist_inv_mul_le {𝕜 : Type*} [NormedDivisionRing 𝕜] {F w c : 𝕜}
    {η : ℝ} (hw : w ≠ 0) (h : dist (w⁻¹ * F) c⁻¹ ≤ η / ‖c‖) : ‖F - w / c‖ ≤ η * ‖w / c‖ := by
  have heq : F - w / c = w * (w⁻¹ * F - c⁻¹) := by
    rw [mul_sub, mul_inv_cancel_left₀ hw, div_eq_mul_inv]
  rw [heq, norm_mul, ← dist_eq_norm, norm_div]
  calc ‖w‖ * dist (w⁻¹ * F) c⁻¹ ≤ ‖w‖ * (η / ‖c‖) := mul_le_mul_of_nonneg_left h (norm_nonneg w)
    _ = η * (‖w‖ / ‖c‖) := by ring

/-- A quotient perturbation bound. If the first denominator has norm at least one and the
second numerator has norm at most that of its denominator, the quotient difference is
bounded by the sum of the numerator and denominator differences. -/
theorem norm_div_sub_div_le_of_one_le_norm {𝕜 : Type*} [NormedDivisionRing 𝕜]
    {a b c d : 𝕜} (ha : 1 ≤ ‖a‖) (hd : ‖d‖ ≤ ‖c‖) :
    ‖b / a - d / c‖ ≤ ‖b - d‖ + ‖a - c‖ := by
  have ha' : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ha)
  -- `‖d / c‖ ≤ 1`, also for `c = 0`, where `d / c = 0`
  have hdc : ‖d / c‖ ≤ 1 := by
    rw [norm_div]
    exact div_le_one_of_le₀ hd (norm_nonneg c)
  have he : b / a - d / c = ((b - d) - (d / c) * (a - c)) / a := by
    rcases eq_or_ne c 0 with rfl | hc
    · obtain rfl : d = 0 := by simpa using hd
      simp
    rw [mul_sub, div_mul_cancel₀ d hc, sub_sub_sub_cancel_right, sub_div,
      mul_div_cancel_right₀ _ ha']
  rw [he, norm_div]
  refine (div_le_self (norm_nonneg _) ha).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hdc)

/-- A quotient of two elements near `1` is near `1`: if `‖x - 1‖ < 1`, then
`‖D / x - 1‖ ≤ (‖D - 1‖ + ‖x - 1‖) / (1 - ‖x - 1‖)`. -/
theorem norm_div_sub_one_le {𝕜 : Type*} [NormedDivisionRing 𝕜] {x D : 𝕜} (hx : ‖x - 1‖ < 1) :
    ‖D / x - 1‖ ≤ (‖D - 1‖ + ‖x - 1‖) / (1 - ‖x - 1‖) := by
  have hx1 : 1 - ‖x - 1‖ ≤ ‖x‖ := by
    have := norm_sub_norm_le (1 : 𝕜) x
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hx0 : 0 < ‖x‖ := by linarith
  rw [div_sub_one (norm_pos_iff.1 hx0), norm_div]
  refine div_le_div₀ (by positivity) ?_ (by linarith) hx1
  linarith [norm_sub_le_norm_sub_add_norm_sub D 1 x, norm_sub_rev (1 : 𝕜) x]

/-- In a normed division ring, if `z₀ ≠ 0` and `‖z₀‖ ≤ ‖z‖ ≤ ‖z₁‖`, then
`‖z ^ m‖ ≤ max ‖z₀ ^ m‖ ‖z₁ ^ m‖` for every integer `m`. -/
theorem norm_zpow_le_max_of_norm_le {K : Type*} [NormedDivisionRing K] {z₀ z z₁ : K}
    (hz₀ : z₀ ≠ 0) (hzr : ‖z₀‖ ≤ ‖z‖) (hzR : ‖z‖ ≤ ‖z₁‖) (m : ℤ) :
    ‖z ^ m‖ ≤ max ‖z₀ ^ m‖ ‖z₁ ^ m‖ := by
  have hr : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  rw [norm_zpow, norm_zpow, norm_zpow]
  rcases le_or_gt 0 m with hm | hm
  · exact le_max_of_le_right (zpow_le_zpow_left₀ hm (norm_nonneg z) hzR)
  · refine le_max_of_le_left ?_
    have hle : ‖z₀‖ ^ (-m) ≤ ‖z‖ ^ (-m) := zpow_le_zpow_left₀ (by omega) hr.le hzr
    simpa [zpow_neg] using inv_anti₀ (zpow_pos hr (-m)) hle

open Filter
open scoped Topology

/-- Division by a unit-norm scalar moves the distance to that scalar to the distance to one. -/
theorem norm_one_sub_div_eq {K : Type*} [NormedDivisionRing K] {ζ : K} (hζ : ‖ζ‖ = 1)
    (z : K) : ‖1 - z / ζ‖ = ‖z - ζ‖ := by
  have h0 : ζ ≠ 0 := norm_ne_zero_iff.1 (by rw [hζ]; exact one_ne_zero)
  rw [one_sub_div h0, norm_div, hζ, div_one, norm_sub_rev]

/-- As `z → ζ` with `z ≠ ζ`, `1 / |1 - z/ζ|` tends to `∞`. -/
theorem tendsto_inv_norm_one_sub_div_atTop {K : Type*} [NormedDivisionRing K] {ζ : K}
    (hζ : ζ ≠ 0) :
    Tendsto (fun z : K ↦ ‖1 - z / ζ‖⁻¹) (𝓝[≠] ζ) atTop := by
  simp only [one_sub_div hζ, norm_div, inv_div, norm_sub_rev ζ, div_eq_mul_inv ‖ζ‖]
  exact (tendsto_inv_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE ζ)).const_mul_atTop
    (norm_pos_iff.mpr hζ)

end TauCeti
