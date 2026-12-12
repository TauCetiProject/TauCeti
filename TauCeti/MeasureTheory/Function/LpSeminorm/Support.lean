/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable

/-!
# `Lᵖ` norms of functions supported in a set

A function bounded by `C` and vanishing almost everywhere outside a set `s` has
`eLpNorm f p μ ≤ μ s ^ (1/p) C` (`MeasureTheory.eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero`).
This sharpens Mathlib's `MeasureTheory.eLpNorm_le_of_ae_bound`, which has the measure of the
whole space in place of `μ s`, and is the usual way to bound the `Lᵖ` norm of a compactly
supported function. It is derived from the bound `eLpNorm f p μ ≤ C μ s ^ (1/p)` for a bound
`C : ℝ≥0∞` on the extended norm (`MeasureTheory.eLpNorm_le_of_ae_eNorm_bound_of_ae_compl_eq_zero`),
which sharpens `MeasureTheory.eLpNorm_le_of_ae_eNorm_bound` in the same way. The same bound for
the real-valued norm `MeasureTheory.lpNorm`, when `μ s` is finite, is
`MeasureTheory.lpNorm_le_of_ae_bound_of_ae_compl_eq_zero`, and for the norm of the class in
`Lᵖ(μ)` it is `MeasureTheory.MemLp.norm_toLp_le_of_ae_compl_eq_zero`.

A function vanishing almost everywhere outside a set `s` has the same `Lᵖ` norm for `μ` and for
`μ.restrict s` (`MeasureTheory.eLpNorm_restrict_eq_of_ae_compl_eq_zero`), the almost-everywhere
version of Mathlib's `MeasureTheory.eLpNorm_restrict_eq_of_support_subset`. For classes in `Lᵖ`
this says that restricting an element of `Lᵖ(μ|t)` vanishing off `s ⊆ t` to `Lᵖ(μ|s)` preserves
its norm (`MeasureTheory.Lp.norm_eq_norm_of_ae_eq_restrict`). Applying Mathlib's
`MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ` to `μ.restrict s` gives Hölder's comparison
`eLpNorm f p μ ≤ eLpNorm f q μ μ(s)^(1/p - 1/q)`, `p ≤ q`, for such a function
(`MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_compl_eq_zero`).

For `0 < p < ∞` the `p`-th power of the `Lᵖ` seminorm is additive on functions whose supports are
almost everywhere disjoint (`MeasureTheory.AEDisjoint.eLpNorm_add_rpow`), also over a finite
family with pairwise almost everywhere disjoint supports
(`MeasureTheory.eLpNorm_finsetSum_rpow_of_pairwise_aedisjoint`), and likewise for the norms
of classes in `Lᵖ` (`MeasureTheory.Lp.norm_add_rpow_of_aedisjoint`). For `p = 1` this says that
the `L¹` seminorm itself is additive on them (`MeasureTheory.AEDisjoint.eLpNorm_one_add`), in
particular on functions with disjoint supports (`Disjoint.eLpNorm_one_add`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}

/-- A function vanishing almost everywhere outside a set `s` has the same `Lᵖ` seminorm for `μ` and
for `μ.restrict s`. Neither `f` nor `s` needs to be measurable. -/
theorem eLpNorm_restrict_eq_of_ae_compl_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} {s : Set α} {p : ℝ≥0∞}
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    eLpNorm f p (μ.restrict s) = eLpNorm f p μ := by
  by_cases hfm : AEStronglyMeasurable f μ
  · -- Pass to a strongly measurable representative `g`. Its `Lᵖ` seminorm for any measure is
    -- carried by the measurable set `u` where `‖g‖ₑ ≠ 0`, and `μ`-almost all of `u` lies in `s`.
    obtain ⟨g, hg, hfg⟩ := hfm
    set u := {x | ‖g x‖ₑ ≠ 0}
    have hu : MeasurableSet u := hg.eNorm (measurableSet_singleton 0).compl
    have key (ν : Measure α) : eLpNorm g p (ν.restrict u) = eLpNorm g p ν := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hu.nullMeasurableSet]
      refine eLpNorm_congr_eNorm_ae (hg.indicator hu).aestronglyMeasurable
        hg.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ u
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, eNorm_zero]
        exact (not_not.1 hx).symm
    have hus : (u ∩ s : Set α) =ᵐ[μ] u := by
      filter_upwards [hf, hfg] with x hx hxg
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, not_not.1 fun hxs ↦ h ?_⟩⟩
      rw [← hxg, hx hxs, eNorm_zero]
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hfg), eLpNorm_congr_ae hfg, ← key (μ.restrict s),
      ← key μ, Measure.restrict_restrict hu, Measure.restrict_congr_set hus]
  · -- Both sides are `∞`, since `f` is not a.e. strongly measurable for `μ.restrict s` either.
    rw [eLpNorm_of_not_aestronglyMeasurable hfm, eLpNorm_of_not_aestronglyMeasurable
      fun h ↦ hfm (h.of_restrict_of_ae_compl_eq aestronglyMeasurable_const hf)]

/-- **Hölder's comparison of `Lᵖ` seminorms on a set.** For `p ≤ q`, a function vanishing almost
everywhere outside a set `s` has `eLpNorm f p μ ≤ eLpNorm f q μ μ(s)^(1/p - 1/q)`. -/
theorem eLpNorm_le_eLpNorm_mul_rpow_measure_of_ae_compl_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} {s : Set α} {p q : ℝ≥0∞} (hpq : p ≤ q)
    (hf : AEStronglyMeasurable f μ) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    eLpNorm f p μ ≤ eLpNorm f q μ * μ s ^ (1 / p.toReal - 1 / q.toReal) := by
  rw [← eLpNorm_restrict_eq_of_ae_compl_eq_zero (p := p) hfs,
    ← eLpNorm_restrict_eq_of_ae_compl_eq_zero (p := q) hfs, ← Measure.restrict_apply_univ]
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq hf.restrict

/-- A function bounded by `C` almost everywhere in extended norm and vanishing almost everywhere
outside a set `s` has `Lᵖ` seminorm at most `C μ(s)^(1/p)`. -/
theorem eLpNorm_le_of_ae_eNorm_bound_of_ae_compl_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} {s : Set α} {C : ℝ≥0∞} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) :
    eLpNorm f p μ ≤ C * μ s ^ p.toReal⁻¹ := by
  rw [← eLpNorm_restrict_eq_of_ae_compl_eq_zero hfs, ← Measure.restrict_apply_univ, ← smul_eq_mul]
  exact eLpNorm_le_of_ae_eNorm_bound hf.restrict (ae_restrict_of_ae hfC)

/-- A function bounded by `C` almost everywhere and vanishing almost everywhere outside a set `s`
has `Lᵖ` seminorm at most `μ(s)^(1/p) C`. -/
theorem eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero {E : Type*} [SeminormedAddGroup E] {f : α → E}
    {s : Set α} {C : ℝ} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f p μ ≤ μ s ^ p.toReal⁻¹ * ENNReal.ofReal C := by
  rw [mul_comm]
  refine eLpNorm_le_of_ae_eNorm_bound_of_ae_compl_eq_zero hf hfs (hfC.mono fun x hx ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

/-- A function bounded by `C ≥ 0` almost everywhere and vanishing almost everywhere outside a set
`s` of finite measure has real `Lᵖ` norm at most `μ(s)^(1/p) C`. No measurability is needed, since
`lpNorm` vanishes on functions that are not almost everywhere strongly measurable. -/
theorem lpNorm_le_of_ae_bound_of_ae_compl_eq_zero {f : α → F} {s : Set α} {C : ℝ} {p : ℝ≥0∞}
    (hs : μ s ≠ ⊤) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hC : 0 ≤ C) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    lpNorm f p μ ≤ (μ s ^ p.toReal⁻¹).toReal * C := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [lpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hs) ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero hf hfs hfC)
  · rw [lpNorm, eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.toReal_top]
    positivity

/-- The `Lᵖ(μ)` class of a function vanishing almost everywhere outside a set `s` of finite
measure and bounded by `C` almost everywhere has norm at most `μ(s)^(1/p) C`. -/
theorem MemLp.norm_toLp_le_of_ae_compl_eq_zero {f : α → F} {p : ℝ≥0∞} (hf : MemLp f p μ)
    {s : Set α} (hs : μ s ≠ ⊤) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ (μ s ^ p.toReal⁻¹).toReal * C := by
  rw [Lp.norm_toLp]
  exact lpNorm_le_of_ae_bound_of_ae_compl_eq_zero hs hfs hC hfC

/-- Let `s ⊆ t`. If `f ∈ Lᵖ(μ|t)` vanishes almost everywhere off `s`, then every `g ∈ Lᵖ(μ|s)`
agreeing with `f` almost everywhere on `s` has the same norm as `f`. -/
theorem Lp.norm_eq_norm_of_ae_eq_restrict {s t : Set α} {p : ℝ≥0∞} (hst : s ⊆ t)
    {f : Lp F p (μ.restrict t)} {g : Lp F p (μ.restrict s)} (hgf : g =ᵐ[μ.restrict s] f)
    (hf : ∀ᵐ x ∂μ.restrict t, x ∉ s → f x = 0) : ‖g‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgf, ← Measure.restrict_restrict_of_subset hst,
    eLpNorm_restrict_eq_of_ae_compl_eq_zero hf]

/-- The `p`-th power of the `Lᵖ` seminorm, `0 < p < ∞`, is additive on functions whose supports
are almost everywhere disjoint, provided `f` is almost everywhere strongly measurable. -/
theorem AEDisjoint.eLpNorm_add_rpow {E : Type*} [SeminormedAddCommGroup E] {f g : α → E}
    {p : ℝ≥0∞} (h : AEDisjoint μ (Function.support f) (Function.support g)) (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (f + g) p μ ^ p.toReal = eLpNorm f p μ ^ p.toReal + eLpNorm g p μ ^ p.toReal := by
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  by_cases hg : AEStronglyMeasurable g μ
  swap
  · -- Both sides are infinite: `f + g` is not a.e. strongly measurable either.
    have hfg : ¬AEStronglyMeasurable (f + g) μ := fun hfg ↦ hg <| by simpa using hfg.sub hf
    simp [eLpNorm_of_not_aestronglyMeasurable hg, eLpNorm_of_not_aestronglyMeasurable hfg,
      ENNReal.top_rpow_of_pos hP]
  rw [eLpNorm_eq_eLpNorm' hp0 hp (hf.add hg), eLpNorm_eq_eLpNorm' hp0 hp hf,
    eLpNorm_eq_eLpNorm' hp0 hp hg, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hP,
    ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hP, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' hP,
    ← lintegral_add_left' (hf.eNorm.pow_const _)]
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with x hx
  by_cases hfx : f x = 0
  · simp [hfx, ENNReal.zero_rpow_of_pos hP]
  · simp [Function.notMem_support.1 fun hgx ↦ hx ⟨Function.mem_support.2 hfx, hgx⟩,
      ENNReal.zero_rpow_of_pos hP]

/-- The `p`-th power of the `Lᵖ` seminorm, `0 < p < ∞`, is additive over a finite family of
almost everywhere strongly measurable functions whose supports are pairwise almost everywhere
disjoint. -/
theorem eLpNorm_finsetSum_rpow_of_pairwise_aedisjoint {E ι : Type*} [SeminormedAddCommGroup E]
    {s : Finset ι} {f : ι → α → E}
    (hs : (s : Set ι).Pairwise fun i j ↦
      AEDisjoint μ (Function.support (f i)) (Function.support (f j)))
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLpNorm (∑ i ∈ s, f i) p μ ^ p.toReal = ∑ i ∈ s, eLpNorm (f i) p μ ^ p.toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp)]
  | insert a s ha ih =>
    simp only [Finset.coe_insert, Set.pairwise_insert] at hs
    -- The support of the sum over `s` lies in the union of the supports, each almost everywhere
    -- disjoint from that of `f a`.
    have hdisj : AEDisjoint μ (Function.support (f a)) (Function.support (∑ i ∈ s, f i)) := by
      refine AEDisjoint.mono ?_ subset_rfl fun x hx ↦ Finset.support_sum s f <| by
        rwa [Function.mem_support, ← Finset.sum_apply]
      rw [AEDisjoint, Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff s.countable_toSet).2 fun i hi ↦
        (hs.2 i hi fun h ↦ ha (h ▸ hi)).1
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hdisj.eLpNorm_add_rpow hp0 hp (hf a (Finset.mem_insert_self a s)),
      ih hs.1 fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- The `L¹` seminorm is additive on functions whose supports are almost everywhere disjoint. -/
theorem AEDisjoint.eLpNorm_one_add {E : Type*} [SeminormedAddCommGroup E] {f g : α → E}
    (h : AEDisjoint μ (Function.support f) (Function.support g)) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (f + g) 1 μ = eLpNorm f 1 μ + eLpNorm g 1 μ := by
  simpa using h.eLpNorm_add_rpow one_ne_zero ENNReal.one_ne_top hf

/-- For `0 < p < ∞`, the `p`-th powers of the `Lᵖ` norms add over two classes whose supports
intersect in a null set. -/
theorem Lp.norm_add_rpow_of_aedisjoint {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) {f g : Lp F p μ}
    (hfg : AEDisjoint μ (Function.support f) (Function.support g)) :
    ‖f + g‖ ^ p.toReal = ‖f‖ ^ p.toReal + ‖g‖ ^ p.toReal := by
  simp only [Lp.norm_def, ENNReal.toReal_rpow, eLpNorm_congr_ae (Lp.coeFn_add f g),
    hfg.eLpNorm_add_rpow hp0 hp (Lp.aestronglyMeasurable f)]
  exact ENNReal.toReal_add
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (Lp.eLpNorm_ne_top f))
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (Lp.eLpNorm_ne_top g))

/-- The `L¹` seminorm is additive on functions with disjoint supports. -/
theorem _root_.Disjoint.eLpNorm_one_add {E : Type*} [SeminormedAddCommGroup E] {f g : α → E}
    (h : Disjoint (Function.support f) (Function.support g)) (hf : AEStronglyMeasurable f μ) :
    eLpNorm (f + g) 1 μ = eLpNorm f 1 μ + eLpNorm g 1 μ :=
  h.aedisjoint.eLpNorm_one_add hf

end MeasureTheory
