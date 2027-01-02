/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Count
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.DiscreteCount

/-!
# `ℓ^p` norms as `L^p` seminorms of the counting measure

On a countable type with measurable singletons, the `L^p` seminorm `eLpNorm f p count` of a
function `f` for the counting measure is its `ℓ^p` norm: the sum `(∑' i, ‖f i‖ ^ p) ^ (1 / p)` for
finite `p` and the supremum `⨆ i, ‖f i‖` for `p = ∞`. This file records these formulas and the
resulting comparison with Mathlib's sequence spaces `lp`: for `p ≠ 0`, `f` lies in `ℓ^p` exactly
when its counting-measure seminorm is finite, and for `1 ≤ p` and `f ∈ lp` the seminorm is the `lp`
norm. The membership comparison is the countable case of
`MeasureTheory.AEStronglyMeasurable.memLp_count_iff`, since on a countable type every function is
strongly measurable. The statements comparing these seminorms with real sums need no countability,
since for finite `p ≠ 0` a function with finite `L^p` seminorm for the counting measure has
countable support.

This lets estimates proved with the measure-theoretic `L^p` machinery, such as Schur's test for
integral kernels, be read as estimates in `lp`.

## Main results

* `MeasureTheory.eLpNorm_count_eq_tsum`, `MeasureTheory.eLpNorm_count_top`: the two formulas.
* `MeasureTheory.eLpNorm_count_le_of_exponent_le`: for `0 < p ≤ q`, the `ℓ^q` norm is at most
  the `ℓ^p` norm, including `q = ∞`.
* `MeasureTheory.eLpNorm_count_pow`: the `ℓ^p` norm of a geometric sequence `(x ^ k)_k`, `x ≤ 1`.
* `MeasureTheory.eLpNorm_count_fin_eq_sum_range`: on `Fin n`, the first formula for the first `n`
  terms of a sequence, as a finite sum.
* `MeasureTheory.eLpNorm_comp_equiv_count`, `MeasureTheory.eLpNorm_comp_neg_count`,
  `MeasureTheory.eLpNorm_equivMapDomain_count`: reindexing by an equivalence, such as the
  reflection `i ↦ -i`, preserves these seminorms, also for finitely supported functions.
* `MeasureTheory.memℓp_iff_eLpNorm_count_lt_top`: `Memℓp f p ↔ eLpNorm f p count < ∞` for
  `p ≠ 0`.
* `MeasureTheory.eLpNorm_count_indicator_singleton_le`: a function supported on one point `a`
  has `ℓ^p` norm at most the extended norm of its value at `a`.
* `MeasureTheory.eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ`: a sequence on `ℕ` is
  controlled in `ℓ^p` by its first term and its tail.
* `MeasureTheory.eLpNorm_restrict_iUnion_le_rpow_mul_eLpNorm_count`: a function dominated on each
  set of a countable family of sets of measure at most `M` by the terms of a sequence `g` has
  `L^p` seminorm on their union at most `M ^ (1 / p)` times the `ℓ^p` norm of `g`.
* `TauCeti.tsum_eNorm_rpow_eq_ofReal`: for summable `‖h ·‖ ^ s`, the extended sum
  `∑' x, ‖h x‖ₑ ^ s` is the real sum; it transfers `ℓ^p` bounds in `ℝ≥0∞` to real sums.
* `MeasureTheory.eLpNorm_count_lt_top_iff_summable`: for finite `p ≠ 0`, `eLpNorm f p count < ∞`
  exactly when `∑ y, ‖f y‖ ^ p` converges.
* `MeasureTheory.eLpNorm_count_rpow_eq_ofReal_tsum`: in that case `eLpNorm f p count ^ p` is the
  real sum `∑' y, ‖f y‖ ^ p`.
* `MeasureTheory.summable_and_tsum_rpow_le_of_eLpNorm_count_le`: a bound
  `eLpNorm g p count ≤ ε * eLpNorm f p count` as an inequality between real sums.
* `lp.eLpNorm_count`: `eLpNorm f p count = ‖f‖ₑ` for `1 ≤ p` and `f ∈ lp`.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal NNReal

variable {α ε E : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  [TopologicalSpace ε] [ContinuousENorm ε] [NormedAddCommGroup E] {p : ℝ≥0∞}

namespace MeasureTheory

/-- For finite `p ≠ 0`, the `L^p` seminorm for the counting measure is
`(∑' i, ‖f i‖ ^ p) ^ (1 / p)`. -/
theorem eLpNorm_count_eq_tsum (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : α → ε) :
    eLpNorm f p count = (∑' i, ‖f i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp .of_discrete, lintegral_count]

/-- The `L^q` seminorm for the counting measure on `Fin n` of the first `n` terms of a sequence
is `(∑ j < n, ‖g j‖ ^ q) ^ (1 / q)`, for real `q > 0`. -/
theorem eLpNorm_count_fin_eq_sum_range (g : ℕ → ε) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun j : Fin n ↦ g j) (.ofReal q) count =
      (∑ j ∈ Finset.range n, ‖g j‖ₑ ^ q) ^ (1 / q) := by
  rw [eLpNorm_count_eq_tsum (by simpa using hq) ENNReal.ofReal_ne_top, tsum_fintype,
    ENNReal.toReal_ofReal hq.le, Fin.sum_univ_eq_sum_range (fun j ↦ ‖g j‖ₑ ^ q)]

/-- The `L^∞` seminorm for the counting measure is the supremum `⨆ i, ‖f i‖`. -/
theorem eLpNorm_count_top (f : α → ε) : eLpNorm f ∞ count = ⨆ i, ‖f i‖ₑ := by
  rw [eLpNorm_exponent_top .of_discrete, eLpNormEssSup_count]

/-- **`ℓ^p ⊆ ℓ^q` with norm at most `1`.** For `0 < p ≤ q`, including `q = ∞`, the `ℓ^q` norm of
a function on a countable type is at most its `ℓ^p` norm. -/
theorem eLpNorm_count_le_of_exponent_le {q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) (f : α → ε) :
    eLpNorm f q count ≤ eLpNorm f p count := by
  rcases eq_or_ne q ∞ with rfl | hq
  · rw [eLpNorm_count_top]
    exact iSup_le fun i ↦ eNorm_le_eLpNorm_count f i hp
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hq0 : q ≠ 0 := (pos_iff_ne_zero.2 hp |>.trans_le hpq).ne'
  rw [eLpNorm_count_eq_tsum hq0 hq, eLpNorm_count_eq_tsum hp hp']
  exact ENNReal.Lq_le_Lp_tsum _ (ENNReal.toReal_pos hp hp') (ENNReal.toReal_mono hq hpq)

/-- The `ℓ^p` norm of the geometric sequence `(x ^ k)_{k ∈ ℕ}` with ratio `x ≤ 1` is
`((1 - x ^ p)⁻¹) ^ (1 / p)`, the `p`-th root of the sum of the geometric series of ratio `x ^ p`.
For `p = ∞` both sides are `1`, since `1 / ∞ = 0`. -/
theorem eLpNorm_count_pow {x : ℝ≥0∞} (hx : x ≤ 1) (hp : p ≠ 0) :
    eLpNorm (fun k : ℕ ↦ x ^ k) p count = (1 - x ^ p.toReal)⁻¹ ^ (1 / p.toReal) := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · rw [eLpNorm_count_top]
    simp only [eNorm_eq_self, ENNReal.toReal_top, div_zero, ENNReal.rpow_zero]
    exact le_antisymm (iSup_le fun k ↦ pow_le_one₀ zero_le hx) (le_iSup_of_le 0 (pow_zero x).ge)
  · rw [eLpNorm_count_eq_tsum hp hp', ← ENNReal.tsum_geometric]
    simp only [eNorm_eq_self]
    congr 2 with k
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm]

/-- Reindexing by an equivalence preserves the `L^p` seminorm for the counting measure. -/
theorem eLpNorm_comp_equiv_count {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [Countable β] (e : β ≃ α) (f : α → ε) :
    eLpNorm (fun i ↦ f (e i)) p count = eLpNorm f p count := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [eLpNorm_exponent_zero .of_discrete, eLpNorm_exponent_zero .of_discrete]
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [eLpNorm_count_top, eLpNorm_count_top]
    exact e.iSup_comp (g := fun i ↦ ‖f i‖ₑ)
  · rw [eLpNorm_count_eq_tsum hp0 hp, eLpNorm_count_eq_tsum hp0 hp,
      e.tsum_eq fun i ↦ ‖f i‖ₑ ^ p.toReal]

/-- Reflection `i ↦ -i` preserves the `L^p` seminorm for the counting measure. -/
theorem eLpNorm_comp_neg_count [InvolutiveNeg α] (f : α → ε) :
    eLpNorm (fun i ↦ f (-i)) p count = eLpNorm f p count :=
  eLpNorm_comp_equiv_count (Equiv.neg α) f

/-- Reindexing a finitely supported function by an equivalence (`Finsupp.equivMapDomain`)
preserves its `L^p` seminorm for the counting measure. -/
theorem eLpNorm_equivMapDomain_count {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    [Countable β] [Zero ε] (e : α ≃ β) (c : α →₀ ε) :
    eLpNorm (c.equivMapDomain e) p count = eLpNorm c p count := by
  simpa only [← Finsupp.equivMapDomain_apply] using eLpNorm_comp_equiv_count e.symm c

/-- For `p ≠ 0`, a function lies in `ℓ^p` exactly when its `L^p` seminorm for the counting
measure is finite. -/
theorem memℓp_iff_eLpNorm_count_lt_top {f : α → E} (hp : p ≠ 0) :
    Memℓp f p ↔ eLpNorm f p count < ∞ := by
  rw [← memLp_iff_eLpNorm_of_ne_zero hp, AEStronglyMeasurable.of_discrete.memLp_count_iff]

/-- The `ℓ^p` norm of a function supported on a single point `a` is at most the extended norm of
its value at `a`. -/
theorem eLpNorm_count_indicator_singleton_le {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β]
    (f : β → ε) (a : β) (p : ℝ≥0∞) :
    eLpNorm (({a} : Set β).indicator f) p count ≤ ‖f a‖ₑ := by
  have h := eLpNorm_indicator_const_le (μ := count) (c := f a) p
    (measurableSet_singleton a).nullMeasurableSet
  have heq : ({a} : Set β).indicator (fun _ ↦ f a) = ({a} : Set β).indicator f :=
    indicator_congr fun b hb ↦ by rw [Set.mem_singleton_iff.mp hb]
  rwa [count_singleton, ENNReal.one_rpow, mul_one, heq] at h

/-- The `ℓ^p` norm of a sequence on `ℕ` is controlled by its first term and the `ℓ^p` norm of its
tail: `‖f‖_p ≤ LpAddConst p (‖f 0‖ + ‖(f (n + 1))_n‖_p)`. -/
theorem eLpNorm_count_le_LpAddConst_mul_add_eLpNorm_succ {ε : Type*} [TopologicalSpace ε]
    [ENorm ε] (f : ℕ → ε) (p : ℝ≥0∞) :
    eLpNorm f p count ≤ ENNReal.LpAddConst p * (‖f 0‖ₑ + eLpNorm (fun n ↦ f (n + 1)) p count) := by
  -- pass to the sequence `a` of extended norms, which can be split into its head and its tail
  have hnorm (g : ℕ → ε) : eLpNorm g p count = eLpNorm (fun n ↦ ‖g n‖ₑ) p count :=
    eLpNorm_congr_eNorm_ae .of_discrete .of_discrete (.of_forall fun _ ↦ (eNorm_eq_self _).symm)
  set a : ℕ → ℝ≥0∞ := fun n ↦ ‖f n‖ₑ
  have htail : eLpNorm (({0}ᶜ : Set ℕ).indicator a) p count =
      eLpNorm (fun n ↦ a (n + 1)) p count := by
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [eLpNorm_exponent_zero .of_discrete, eLpNorm_exponent_zero .of_discrete]
    rcases eq_or_ne p ∞ with rfl | hp
    · rw [eLpNorm_count_top, eLpNorm_count_top, ← sup_iSup_nat_succ]
      simp
    · rw [eLpNorm_count_eq_tsum hp0 hp, eLpNorm_count_eq_tsum hp0 hp,
        tsum_eq_zero_add' CompleteLattice.summable]
      simp [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp)]
  calc eLpNorm f p count
      = eLpNorm (({0} : Set ℕ).indicator a + ({0}ᶜ : Set ℕ).indicator a) p count := by
        rw [indicator_self_add_compl, hnorm f]
    _ ≤ ENNReal.LpAddConst p * (eLpNorm (({0} : Set ℕ).indicator a) p count +
          eLpNorm (({0}ᶜ : Set ℕ).indicator a) p count) := eLpNorm_add_le' _
    _ ≤ ENNReal.LpAddConst p * (‖f 0‖ₑ + eLpNorm (fun n ↦ f (n + 1)) p count) := by
        rw [htail, hnorm fun n ↦ f (n + 1)]
        gcongr
        exact eLpNorm_count_indicator_singleton_le a 0 p

/-- **`L^p` norms on a union bounded by `ℓ^p` norms**: if each set `S j` of a countable family has
`ν`-measure at most `M` and `‖f‖ ≤ g j` on `S j`, then for an `f` a.e. strongly measurable on the
union, the `L^p(ν)` seminorm of `f` on `⋃ j, S j` is at most `M ^ (1 / p)` times the `ℓ^p` norm of
`g`. -/
theorem eLpNorm_restrict_iUnion_le_rpow_mul_eLpNorm_count {β ε' : Type*} [MeasurableSpace β]
    [TopologicalSpace ε'] [ENorm ε'] {ν : Measure β} {S : α → Set β}
    (hS : ∀ j, MeasurableSet (S j)) {M : ℝ≥0∞} (hM : ∀ j, ν (S j) ≤ M) {f : β → ε'}
    (hf : AEStronglyMeasurable f (ν.restrict (⋃ j, S j)))
    {g : α → ℝ≥0∞} (h : ∀ j, ∀ x ∈ S j, ‖f x‖ₑ ≤ g j) :
    eLpNorm f p (ν.restrict (⋃ j, S j)) ≤ M ^ p.toReal⁻¹ * eLpNorm g p count := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [eLpNorm_exponent_zero hf]
    exact bot_le
  rcases eq_or_ne p ∞ with rfl | hp_top
  · -- `p = ∞`: almost every point of the union lies in one of the sets
    rw [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul, eLpNorm_exponent_top hf,
      eLpNorm_count_top]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.iUnion hS)] with x hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    exact (h j x hj).trans (le_iSup_of_le j (eNorm_eq_self (g j)).ge)
  · -- finite `p`: integrate `‖f‖ ^ p ≤ g j ^ p` over each set
    have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp_top hf, eLpNorm_count_eq_tsum hp hp_top,
      one_div, ← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr.le)]
    refine ENNReal.rpow_le_rpow ?_ (inv_nonneg.2 hr.le)
    calc ∫⁻ x in ⋃ j, S j, ‖f x‖ₑ ^ p.toReal ∂ν
        ≤ ∑' j, ∫⁻ x in S j, ‖f x‖ₑ ^ p.toReal ∂ν := lintegral_iUnion_le _ _
      _ ≤ ∑' j, ∫⁻ _ in S j, g j ^ p.toReal ∂ν :=
          tsum_le_tsum fun j ↦ setLIntegral_mono' (hS j) fun x hx ↦
            ENNReal.rpow_le_rpow (h j x hx) hr.le
      _ ≤ ∑' j, M * ‖g j‖ₑ ^ p.toReal := tsum_le_tsum fun j ↦ by
          rw [setLIntegral_const, mul_comm, eNorm_eq_self]
          gcongr
          exact hM j
      _ = M * ∑' j, ‖g j‖ₑ ^ p.toReal := ENNReal.tsum_mul_left

end MeasureTheory

namespace TauCeti

/-- If `‖h ·‖ ^ s` is summable for some `s ≥ 0`, the extended sum `∑' x, ‖h x‖ₑ ^ s` is its real
sum viewed as an extended real. -/
theorem tsum_eNorm_rpow_eq_ofReal {ι X : Type*} [SeminormedAddGroup X] {h : ι → X} {s : ℝ}
    (hs : 0 ≤ s) (hh : Summable fun x ↦ ‖h x‖ ^ s) :
    ∑' x, ‖h x‖ₑ ^ s = ENNReal.ofReal (∑' x, ‖h x‖ ^ s) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hh]
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hs]

end TauCeti

namespace MeasureTheory

omit [Countable α] in
/-- For finite `p ≠ 0`, the `L^p` seminorm of `f` for the counting measure is finite exactly when
`∑ y, ‖f y‖ ^ p` converges. -/
theorem eLpNorm_count_lt_top_iff_summable (hp0 : p ≠ 0) (hp : p ≠ ∞) (f : α → E) :
    eLpNorm f p count < ∞ ↔ Summable fun y ↦ ‖f y‖ ^ p.toReal := by
  rw [← memLp_iff_eLpNorm_of_ne_zero hp0, memLp_count_iff_memℓp hp,
    memℓp_gen_iff (ENNReal.toReal_pos hp0 hp)]

omit [Countable α] in
/-- For finite `p ≠ 0`, if `∑ y, ‖f y‖ ^ p` converges, its value is the `p`-th power of the `L^p`
seminorm of `f` for the counting measure. -/
theorem eLpNorm_count_rpow_eq_ofReal_tsum (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → E}
    (hf : Summable fun y ↦ ‖f y‖ ^ p.toReal) :
    eLpNorm f p count ^ p.toReal = ENNReal.ofReal (∑' y, ‖f y‖ ^ p.toReal) := by
  have hmeas : AEStronglyMeasurable f count :=
    aestronglyMeasurable_of_eLpNorm_lt_top ((eLpNorm_count_lt_top_iff_summable hp0 hp f).2 hf)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hmeas, lintegral_count, one_div,
    ENNReal.rpow_inv_rpow (ENNReal.toReal_pos hp0 hp).ne',
    TauCeti.tsum_eNorm_rpow_eq_ofReal ENNReal.toReal_nonneg hf]

omit [Countable α] in
/-- An inequality `‖g‖ₚ ≤ ε ‖f‖ₚ` between seminorms for the counting measure, with `p ≠ 0` finite,
written with real sums: if `∑ y, ‖f y‖ ^ p` converges, then so does `∑ y, ‖g y‖ ^ p`, and it is at
most `ε ^ p` times as large. -/
theorem summable_and_tsum_rpow_le_of_eLpNorm_count_le {F : Type*} [NormedAddCommGroup F]
    {f : α → E} {g : α → F} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (hf : Summable fun y ↦ ‖f y‖ ^ p.toReal) {ε : ℝ} (hε : 0 ≤ ε)
    (h : eLpNorm g p count ≤ ENNReal.ofReal ε * eLpNorm f p count) :
    (Summable fun y ↦ ‖g y‖ ^ p.toReal) ∧
      ∑' y, ‖g y‖ ^ p.toReal ≤ ε ^ p.toReal * ∑' y, ‖f y‖ ^ p.toReal := by
  have hg : Summable fun y ↦ ‖g y‖ ^ p.toReal :=
    (eLpNorm_count_lt_top_iff_summable hp0 hp g).1
      (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((eLpNorm_count_lt_top_iff_summable hp0 hp f).2 hf)))
  refine ⟨hg, ?_⟩
  have h' := ENNReal.rpow_le_rpow h (ENNReal.toReal_nonneg (a := p))
  rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    eLpNorm_count_rpow_eq_ofReal_tsum hp0 hp hg, eLpNorm_count_rpow_eq_ofReal_tsum hp0 hp hf,
    ENNReal.ofReal_rpow_of_nonneg hε ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul (by positivity)] at h'
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h'

end MeasureTheory

namespace lp

/-- For `f ∈ ℓ^p`, the `L^p` seminorm of `f` for the counting measure is its `ℓ^p` norm. -/
theorem eLpNorm_count [Fact (1 ≤ p)] (f : lp (fun _ : α ↦ E) p) :
    eLpNorm (⇑f) p count = ‖f‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · refine (eLpNorm_count_top _).trans (le_antisymm (iSup_le fun i ↦ ?_) ?_)
    · simpa only [eNorm_le_iff_norm_le] using lp.norm_apply_le_norm hp0 f i
    · have hfin : (⨆ i, ‖f i‖ₑ) ≠ ∞ := by
        rw [← eLpNorm_count_top]
        exact ((memℓp_iff_eLpNorm_count_lt_top hp0).1 (lp.memℓp f)).ne
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin]
      refine ENNReal.ofReal_le_ofReal (lp.norm_le_of_forall_le ENNReal.toReal_nonneg fun i ↦ ?_)
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hfin (le_iSup (fun i ↦ ‖f i‖ₑ) i)
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hsum : Summable fun i ↦ ‖f i‖ ^ p.toReal := (memℓp_gen_iff hp').1 (lp.memℓp f)
  rw [eLpNorm_count_eq_tsum hp0 hp_top, ← ofReal_norm, lp.norm_eq_tsum_rpow hp',
    ← ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun i ↦ by positivity) (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun i ↦ by positivity) hsum]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le]

/-- For a dependent ℓᵖ family, the counting-measure seminorm of the coordinate norms
is the norm of the family. This includes the supremum endpoint. -/
theorem eLpNorm_count_norm {F : α → Type*} [∀ i, NormedAddCommGroup (F i)]
    [Fact (1 ≤ p)] (f : lp F p) : eLpNorm (fun i ↦ ‖f i‖) p count = ‖f‖ₑ := by
  exact (eLpNorm_count (lp.toNorm f)).trans
    (by rw [← ofReal_norm, lp.norm_toNorm, ofReal_norm])

end lp
