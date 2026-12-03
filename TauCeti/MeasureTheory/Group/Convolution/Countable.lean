/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import TauCeti.MeasureTheory.Group.Convolution.Power
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Convolution singleton masses on countable discrete monoids and groups

This file characterizes positive singleton masses of convolutions and convolution powers on
countable discrete monoids and groups with measurable singletons via products of lists in
`MeasureTheory.Measure.positiveSingletons` and membership in `Submonoid.closure`, and records the
singleton-mass convolution formulas `mconv_apply_singleton` and `measureReal_mconv_singleton`
(together with their `@[to_additive]` counterparts).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal MeasureTheory

namespace MeasureTheory.Measure

section Countable

variable {M : Type*} [Monoid M] [Countable M] [MeasurableSpace M] [MeasurableSingletonClass M]

/-- On a countable monoid with measurable singletons, a singleton has positive mass under `μ ∗ₘ ν`
if and only if it is the product of two atoms of positive mass. -/
@[to_additive /-- On a countable additive monoid with measurable singletons, a singleton has
positive mass under `μ ∗ ν` if and only if it is the sum of two atoms of positive mass. -/]
theorem mconv_apply_singleton_pos_iff (μ ν : Measure M) (g : M) :
    0 < (μ ∗ₘ ν) {g} ↔ ∃ x y, 0 < μ {x} ∧ 0 < ν {y} ∧ x * y = g := by
  classical
  have hmul : (μ ∗ₘ ν) {g} =
      ∑' x : M, (∑' y : M, ({g} : Set M).indicator (1 : M → ℝ≥0∞) (x * y) * ν {y}) * μ {x} := by
    rw [← lintegral_indicator_one (measurableSet_singleton g),
      lintegral_mconv (measurable_one.indicator (measurableSet_singleton g))]
    simp_rw [lintegral_countable']
  rw [hmul, pos_iff_ne_zero, ne_eq, tsum_eq_zero_iff]
  simp only [mul_eq_zero, tsum_eq_zero_iff, not_forall, not_or, ← pos_iff_ne_zero]
  constructor
  · rintro ⟨x, ⟨y, hy⟩, hx⟩
    exact ⟨x, y, hx, hy.2, by
      have h1 := hy.1
      simp only [Set.indicator_apply, Set.mem_singleton_iff] at h1
      split_ifs at h1 with hxy
      · exact hxy
      · simp at h1⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨x, ⟨y, by simp [hy]⟩, hx⟩

/-- On a countable monoid with measurable singletons, `g` has positive mass under `μ.mconvPow n`
if and only if it is a product of `n` elements of positive `μ`-mass. -/
@[to_additive convolutionPower_apply_singleton_pos_iff /-- On a countable additive monoid with
measurable singletons, `g` has positive mass under `μ.convolutionPower n` if and only if it is a
sum of `n` elements of positive `μ`-mass. -/]
theorem mconvPow_apply_singleton_pos_iff (μ : Measure M) (n : ℕ) (g : M) :
    0 < (μ.mconvPow n) {g} ↔
      ∃ l : List M, l.length = n ∧ (∀ x ∈ l, 0 < μ {x}) ∧ l.prod = g := by
  induction n generalizing g with
  | zero =>
    rw [mconvPow_zero, dirac_apply' _ (measurableSet_singleton g)]
    constructor
    · intro h
      have hg : g = 1 := by
        by_contra hne
        simp [Ne.symm hne] at h
      exact ⟨[], rfl, by simp, hg.symm⟩
    · rintro ⟨l, hl0, -, rfl⟩
      obtain rfl := List.length_eq_zero_iff.mp hl0
      simp
  | succ n ih =>
    rw [mconvPow_succ, mconv_apply_singleton_pos_iff]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨l, hlen, hl, rfl⟩ := (ih x).mp hx
      refine ⟨l ++ [y], by simp [hlen], ?_, by simp⟩
      intro z hz
      rw [List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hl z hz
      · exact hy
    · rintro ⟨l, hlen, hl, rfl⟩
      have hl_ne : l ≠ [] := List.ne_nil_of_length_eq_add_one hlen
      refine ⟨l.dropLast.prod, l.getLast hl_ne, (ih _).mpr ⟨l.dropLast, ?_, ?_, rfl⟩,
        hl _ (List.getLast_mem hl_ne), ?_⟩
      · simp [hlen]
      · exact fun z hz ↦ hl z (List.dropLast_subset l hz)
      · simpa using congr_arg List.prod (List.dropLast_append_getLast hl_ne)

/-- On a countable monoid with measurable singletons, positive singleton mass at times `m` and `n`
implies positive singleton mass of the product at time `m + n`. -/
@[to_additive convolutionPower_add_apply_singleton_pos /-- On a countable additive monoid with
measurable singletons, positive singleton mass at times `m` and `n` implies positive singleton mass
of the sum at time `m + n`. -/]
theorem mconvPow_add_apply_singleton_pos {μ : Measure M} {m n : ℕ} {a b : M}
    (hm : 0 < (μ.mconvPow m) {a}) (hn : 0 < (μ.mconvPow n) {b}) :
    0 < (μ.mconvPow (m + n)) {a * b} := by
  rw [mconvPow_add]
  exact (mconv_apply_singleton_pos_iff _ _ _).mpr ⟨a, b, hm, hn, rfl⟩

/-- On a countable monoid with measurable singletons, positive singleton mass at time `m` and under
`μ` implies positive singleton mass of the product at time `m + 1`. -/
@[to_additive convolutionPower_succ_apply_singleton_pos /-- On a countable additive monoid with
measurable singletons, positive singleton mass at time `m` and under `μ` implies positive singleton
mass of the sum at time `m + 1`. -/]
theorem mconvPow_succ_apply_singleton_pos {μ : Measure M} {m : ℕ} {a b : M}
    (hm : 0 < (μ.mconvPow m) {a}) (hb : 0 < μ {b}) :
    0 < (μ.mconvPow (m + 1)) {a * b} :=
  mconvPow_add_apply_singleton_pos (n := 1) hm (by rwa [mconvPow_one])

/-- On a countable monoid with measurable singletons, an element has positive mass under some
convolution power of `μ` if and only if it lies in the submonoid generated by
`μ.positiveSingletons`. -/
@[to_additive exists_pos_convolutionPower_apply_singleton_iff /-- On a countable additive monoid
with measurable singletons, an element has positive mass under some convolution power of `μ` if and
only if it lies in the add-submonoid generated by `μ.positiveSingletons`. -/]
theorem exists_pos_mconvPow_apply_singleton_iff (μ : Measure M) (g : M) :
    (∃ n : ℕ, 0 < (μ.mconvPow n) {g}) ↔ g ∈ Submonoid.closure μ.positiveSingletons := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨l, -, hl, rfl⟩ := (mconvPow_apply_singleton_pos_iff μ n g).mp hn
    exact Submonoid.list_prod_mem _ fun x hx ↦
      Submonoid.subset_closure ((mem_positiveSingletons_iff μ x).2 (pos_iff_ne_zero.mp (hl x hx)))
  · intro hg
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
    exact ⟨l.length, (mconvPow_apply_singleton_pos_iff μ l.length l.prod).mpr
      ⟨l, rfl, fun x hx ↦ pos_iff_ne_zero.mpr ((mem_positiveSingletons_iff μ x).1 (hl x hx)), rfl⟩⟩

end Countable

section CountableGroup

variable {G : Type*} [Group G] [Countable G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- On a countable group with measurable singletons, the singleton mass of a convolution is
given by the convolution sum `(μ ∗ₘ ν) {g} = ∑' h, μ {h} * ν {h⁻¹ * g}`. -/
@[to_additive /-- On a countable additive group with measurable singletons, the singleton mass of
a convolution is given by the convolution sum `(μ ∗ ν) {g} = ∑' h, μ {h} * ν {-h + g}`. -/]
theorem mconv_apply_singleton (μ ν : Measure G) (g : G) :
    (μ ∗ₘ ν) {g} = ∑' h : G, μ {h} * ν {h⁻¹ * g} := by
  rw [mconv, Measure.map_apply measurable_mul (measurableSet_singleton g),
    Measure.prod_apply (measurable_mul (measurableSet_singleton g))]
  have hpre (h : G) : Prod.mk h ⁻¹' ((fun p : G × G ↦ p.1 * p.2) ⁻¹' {g}) = {h⁻¹ * g} :=
    Set.preimage_mul_left_singleton
  simp_rw [hpre, lintegral_countable', mul_comm (ν _)]

end CountableGroup

section FintypeGroup

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- On a finite group with measurable singletons, the real singleton mass of a convolution of
finite measures is `∑ h, μ.real {h} * ν.real {h⁻¹ * g}`. -/
@[to_additive /-- On a finite additive group with measurable singletons, the real singleton mass of
a convolution of finite measures is `∑ h, μ.real {h} * ν.real {-h + g}`. -/]
theorem measureReal_mconv_singleton (μ ν : Measure G)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (g : G) :
    (μ ∗ₘ ν).real {g} = ∑ h : G, μ.real {h} * ν.real {h⁻¹ * g} := by
  rw [measureReal_def, mconv_apply_singleton, tsum_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  simp [measureReal_def]

end FintypeGroup

end MeasureTheory.Measure
