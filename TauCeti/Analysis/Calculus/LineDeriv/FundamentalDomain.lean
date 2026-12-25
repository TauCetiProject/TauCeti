/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Group.FundamentalDomain.Translation

/-!
# The divergence theorem over a fundamental domain for periodic Lipschitz functions

Let `Λ` be a countable group of translations of a finite-dimensional real space `E`, with
fundamental domain `F`, and let `K ⊆ E` be compact. The functions considered here are
`Λ`-periodic, Lipschitz, and supported in the translates `Λ + K` of `K`; the quotient `E/Λ` need
not be compact.

* `MeasureTheory.IsAddFundamentalDomain.integrableOn_of_support_subset`: a bounded measurable
  function supported in `Λ + K` is integrable over `F`.
* `MeasureTheory.IsAddFundamentalDomain.exists_lipschitzOnWith_setIntegral`: the integral over `F`
  of a Lipschitz function on a time slab, supported in `Λ + K` at each time, is Lipschitz in time.
* `MeasureTheory.IsAddFundamentalDomain.setIntegral_lineDeriv_eq_zero`: the integral over `F` of a
  directional derivative of such a function vanishes. There are no boundary terms, because the
  integral over `F` of a periodic function is translation invariant.
* `MeasureTheory.IsAddFundamentalDomain.setIntegral_sub_eq_integral_divergence`: for functions
  `f` and `gᵢ` on a time slab `[a, b] × E`,
  `∫_F f(b, ·) - ∫_F f(a, ·) = ∫ₐᵇ ∫_F (∂ₜf + Σᵢ ∂_{vᵢ} gᵢ)`.
  This is the form in which energy identities for first-order systems with periodic coefficients
  use the divergence theorem.
* `LocallyLipschitzOn.exists_lipschitzOnWith_of_periodic`: on a slab `[a, b] × E` a locally
  Lipschitz function which is periodic in space and supported in `[a, b] × (Λ + K)` is Lipschitz.

For `Λ = ⊥` and `F = E` these are the statements for functions with compact support in space.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] {Λ : AddSubgroup E} {K : Set E}

/-! ### Periodic functions supported in the translates of a compact set -/

/-- A point is in the support set `Λ + K` exactly when a translate by a period is in `K`. -/
private theorem mem_coe_add_iff {x : E} : x ∈ (Λ : Set E) + K ↔ ∃ ℓ ∈ Λ, x - ℓ ∈ K := by
  constructor
  · rintro ⟨ℓ, hℓ, k, hk, rfl⟩
    exact ⟨ℓ, hℓ, by simpa using hk⟩
  · rintro ⟨ℓ, hℓ, hk⟩
    exact ⟨ℓ, hℓ, _, hk, by simp⟩

/-- A periodic function on a slab, supported in `Λ + K` with `K` compact and continuous on
`[a, b] × K`, is bounded. -/
private theorem exists_norm_le_of_periodic {V : Type*} [NormedAddCommGroup V] {a b : ℝ}
    {f : ℝ × E → V} (hf : ContinuousOn f (Icc a b ×ˢ K)) (hK : IsCompact K)
    (hper : ∀ ℓ ∈ Λ, ∀ t ∈ Icc a b, ∀ x, f (t, x + ℓ) = f (t, x))
    (hsupp : ∀ t ∈ Icc a b, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc a b, ∀ x, ‖f (t, x)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hf
  refine ⟨max M 0, le_max_right _ _, fun t ht x ↦ ?_⟩
  by_cases hx : f (t, x) = 0
  · simp [hx]
  · obtain ⟨ℓ, hℓ, hk⟩ := mem_coe_add_iff.1 (hsupp t ht hx)
    have := hper ℓ hℓ t ht (x - ℓ)
    rw [sub_add_cancel] at this
    rw [this]
    exact (hM _ ⟨ht, hk⟩).trans (le_max_left _ _)

/-- On a slab `[a, b] × E` a locally Lipschitz function which is `Λ`-periodic in space and whose
support lies in the translates by `Λ` of a compact set is Lipschitz. -/
theorem LocallyLipschitzOn.exists_lipschitzOnWith_of_periodic [ProperSpace E] {a b : ℝ}
    {V : Type*} [NormedAddCommGroup V]
    {f : ℝ × E → V} (hf : LocallyLipschitzOn (Icc a b ×ˢ univ) f)
    (hper : ∀ ℓ ∈ Λ, ∀ t ∈ Icc a b, ∀ x, f (t, x + ℓ) = f (t, x)) (hK : IsCompact K)
    (hsupp : ∀ t ∈ Icc a b, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K) :
    ∃ C, LipschitzOnWith C f (Icc a b ×ˢ univ) := by
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_periodic
    (hf.continuousOn.mono (prod_mono_right (subset_univ K))) hK hper hsupp
  obtain ⟨C, hC⟩ := (hf.mono (prod_mono_right (subset_univ _))).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (hK.cthickening (r := 1)))
  -- The bound at two points, the first of which has its space component in `Λ + K`: translate
  -- that component to `K`, and use the Lipschitz bound near `K` or the bound of `f`.
  have key : ∀ p ∈ Icc a b ×ˢ (univ : Set E), ∀ q ∈ Icc a b ×ˢ (univ : Set E),
      p.2 ∈ (Λ : Set E) + K → dist (f p) (f q) ≤ max (C : ℝ) (2 * M) * dist p q := by
    rintro ⟨s, x⟩ ⟨hs, -⟩ ⟨t, y⟩ ⟨ht, -⟩ hx
    obtain ⟨ℓ, hℓ, hk⟩ := mem_coe_add_iff.1 hx
    rcases le_or_gt (dist (s, x) (t, y)) 1 with h1 | h1
    · have hd : dist (s, x - ℓ) (t, y - ℓ) = dist (s, x) (t, y) := by
        simp [Prod.dist_eq]
      have hy : y - ℓ ∈ cthickening 1 K := by
        refine mem_cthickening_of_dist_le _ (x - ℓ) _ _ hk ?_
        rw [dist_sub_right, dist_comm]
        exact (le_max_right _ _).trans h1
      have := hC.dist_le_mul (s, x - ℓ) ⟨hs, self_subset_cthickening K hk⟩ (t, y - ℓ) ⟨ht, hy⟩
      rw [← hper ℓ hℓ s hs, ← hper ℓ hℓ t ht, sub_add_cancel, sub_add_cancel, hd] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    · calc dist (f (s, x)) (f (t, y)) ≤ ‖f (s, x)‖ + ‖f (t, y)‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * M := by linarith [hM s hs x, hM t ht y]
        _ ≤ 2 * M * dist (s, x) (t, y) := le_mul_of_one_le_right (by positivity) h1.le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  refine ⟨(max (C : ℝ) (2 * M)).toNNReal, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_of_le_left C.coe_nonneg)]
  by_cases hp' : p.2 ∈ (Λ : Set E) + K
  · exact key p hp q hq hp'
  by_cases hq' : q.2 ∈ (Λ : Set E) + K
  · rw [dist_comm, dist_comm p]
    exact key q hq p hp hq'
  · have h0 (r : ℝ × E) (hr : r ∈ Icc a b ×ˢ (univ : Set E)) (hr' : r.2 ∉ (Λ : Set E) + K) :
        f r = 0 := by
      by_contra h
      exact hr' (hsupp r.1 hr.1 h)
    rw [h0 p hp hp', h0 q hq hq', dist_self]
    exact mul_nonneg (le_max_of_le_left C.coe_nonneg) dist_nonneg

namespace MeasureTheory.IsAddFundamentalDomain

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {F : Set E}
  [Countable Λ]

section Integrable

omit [NormedSpace ℝ E]

/-- The part of a fundamental domain in the translates `Λ + K` of a compact set has finite
measure. -/
theorem measure_inter_coe_add_lt_top [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hF : IsAddFundamentalDomain Λ F μ) (hK : IsCompact K) : μ (F ∩ ((Λ : Set E) + K)) < ⊤ := by
  have h : (Λ : Set E) + K = ⋃ ℓ : Λ, ℓ +ᵥ K := by
    ext x
    simp [mem_coe_add_iff, mem_iUnion, mem_vadd_set_iff_neg_vadd_mem, AddSubgroup.vadd_def,
      neg_add_eq_sub]
  rw [inter_comm, h]
  exact (hF.measure_iUnion_vadd_inter_le K).trans_lt hK.measure_lt_top

/-- A bounded measurable function supported in the translates `Λ + K` of a compact set is
integrable over a fundamental domain of `Λ`. -/
theorem integrableOn_of_support_subset {V : Type*} [NormedAddCommGroup V]
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hF : IsAddFundamentalDomain Λ F μ) (hK : IsCompact K) {f : E → V}
    (hf : AEStronglyMeasurable f (μ.restrict F)) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M)
    (hsupp : support f ⊆ (Λ : Set E) + K) : IntegrableOn f F μ := by
  have hfin := hF.measure_inter_coe_add_lt_top hK
  have h : IntegrableOn f (F ∩ ((Λ : Set E) + K)) μ :=
    .of_bound hfin (hf.mono_set inter_subset_left) M (.of_forall hM)
  refine h.of_ae_sdiff_eq_zero hF.nullMeasurableSet (.of_forall fun x hx ↦ ?_)
  by_contra hne
  exact hx.2 ⟨hx.1, hsupp hne⟩

/-- A continuous `Λ`-periodic function supported in the translates `Λ + K` of a compact set is
integrable over a fundamental domain of `Λ`. -/
theorem integrableOn_of_continuous_of_support_subset {V : Type*} [NormedAddCommGroup V]
    [SecondCountableTopologyEither E V] [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hF : IsAddFundamentalDomain Λ F μ) (hK : IsCompact K) {f : E → V} (hf : Continuous f)
    (hper : ∀ ℓ ∈ Λ, Periodic f ℓ) (hsupp : support f ⊆ (Λ : Set E) + K) : IntegrableOn f F μ := by
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_periodic (a := 0) (b := 0) (f := fun q : ℝ × E ↦ f q.2)
    (hf.comp continuous_snd).continuousOn hK (fun ℓ hℓ _ _ x ↦ hper ℓ hℓ x) fun _ _ ↦ hsupp
  exact hF.integrableOn_of_support_subset hK hf.aestronglyMeasurable
    (fun x ↦ hM 0 (by simp) x) hsupp

/-- On a slab `[a, b] × E` let `f` be Lipschitz and supported in the translates `Λ + K` of a compact
set. Then the integral of `f` over a fundamental domain of `Λ` is a Lipschitz function of time. -/
theorem exists_lipschitzOnWith_setIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hF : IsAddFundamentalDomain Λ F μ) (hK : IsCompact K)
    {a b : ℝ} {f : ℝ × E → V} {C : ℝ≥0} (hf : LipschitzOnWith C f (Icc a b ×ˢ univ))
    (hsupp : ∀ t ∈ Icc a b, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K)
    (hint : ∀ t ∈ Icc a b, IntegrableOn (fun x ↦ f (t, x)) F μ) :
    ∃ D, LipschitzOnWith D (fun t ↦ ∫ x in F, f (t, x) ∂μ) (Icc a b) := by
  set A := F ∩ ((Λ : Set E) + K)
  refine ⟨C * (μ A).toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  have h : ∫ x in F, (f (s, x) - f (t, x)) ∂μ = ∫ x in A, (f (s, x) - f (t, x)) ∂μ := by
    refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := μ) (s := A)
      (f := fun x ↦ f (s, x) - f (t, x)) hF.nullMeasurableSet
      inter_subset_left (.of_forall fun x hx ↦ ?_))
    have h0 (r : ℝ) (hr : r ∈ Icc a b) : f (r, x) = 0 :=
      by_contra fun hne ↦ hx.2 ⟨hx.1, hsupp r hr hne⟩
    rw [h0 s hs, h0 t ht, sub_zero]
  rw [dist_eq_norm, ← integral_sub (hint s hs) (hint t ht), h]
  refine (norm_setIntegral_le_of_norm_le_const (hF.measure_inter_coe_add_lt_top hK)
    (C := C * dist s t) fun x _ ↦ ?_).trans_eq ?_
  · simpa [← dist_eq_norm, Prod.dist_eq] using
      hf.dist_le_mul (s, x) ⟨hs, mem_univ x⟩ (t, x) ⟨ht, mem_univ x⟩
  · rw [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
    ring

end Integrable

omit [MeasurableSpace E] [BorelSpace E] [Countable Λ] in
/-- A directional derivative of a function supported in `Λ + K` vanishes off the translates of a
closed thickening of `K`. -/
private theorem support_lineDeriv_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E → V} (hsupp : support g ⊆ (Λ : Set E) + K) (v : E) :
    support (fun x ↦ lineDeriv ℝ g x v) ⊆ (Λ : Set E) + cthickening ‖v‖ K := by
  intro x hx
  by_contra hxK
  refine hx ?_
  have h0 : (fun t : ℝ ↦ g (x + t • v)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) one_pos] with t ht
    by_contra hne
    obtain ⟨ℓ, hℓ, hk⟩ := mem_coe_add_iff.1 (hsupp hne)
    refine hxK (mem_coe_add_iff.2 ⟨ℓ, hℓ, mem_cthickening_of_dist_le _ _ _ _ hk ?_⟩)
    rw [dist_eq_norm, show x - ℓ - (x + t • v - ℓ) = -(t • v) by abel, norm_neg, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg v) (by simpa using ht)
  simp only [lineDeriv, h0.deriv_eq, deriv_const]

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

/-- **The integral of a derivative over a fundamental domain vanishes.** Let `g` be a Lipschitz
function which is periodic under a countable group `Λ` of translations and supported in the
translates of a compact set. Then the integral over a fundamental domain of `Λ` of its derivative
in any direction is zero. -/
theorem setIntegral_lineDeriv_eq_zero (hF : IsAddFundamentalDomain Λ F μ) {g : E → ℝ} {C : ℝ≥0}
    (hg : LipschitzWith C g) (hper : ∀ ℓ ∈ Λ, Periodic g ℓ) (hK : IsCompact K)
    (hsupp : support g ⊆ (Λ : Set E) + K) (v : E) : ∫ x in F, lineDeriv ℝ g x v ∂μ = 0 := by
  -- The derivative is tested against the indicator `φ` of the part of `F` near the support.
  set K' := cthickening ‖v‖ K
  have hKK' : (Λ : Set E) + K ⊆ (Λ : Set E) + K' := add_subset_add_left (self_subset_cthickening K)
  have hK' : IsCompact K' := hK.cthickening
  set A := F ∩ ((Λ : Set E) + K')
  have hKm : MeasurableSet ((Λ : Set E) + K') := by
    rw [← iUnion_add_left_image]
    exact .biUnion (countable_coe_iff.1 ‹Countable Λ›) fun ℓ _ ↦
      (hK'.image (continuous_const_add ℓ)).measurableSet
  have hAm : NullMeasurableSet A μ := hF.nullMeasurableSet.inter hKm.nullMeasurableSet
  have hφ : Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ :=
    (integrableOn_const (hF.measure_inter_coe_add_lt_top hK').ne).integrable_indicator₀ hAm
  -- Functions supported in `Λ + K'` integrate against `φ` as over `F`.
  have hint (h : E → ℝ) (hh : support h ⊆ (Λ : Set E) + K') :
      ∫ x, h x * A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = ∫ x in F, h x ∂μ := by
    rw [← integral_indicator₀ hF.nullMeasurableSet]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hxF : x ∈ F
    · by_cases hx : h x = 0
      · simp [hx, hxF]
      · simp [A, hxF, hh hx]
    · simp [A, hxF]
  have hT := hg.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul (μ := μ) hφ v
  rw [hint _ (support_lineDeriv_subset hsupp v)] at hT
  refine tendsto_nhds_unique hT (tendsto_const_nhds.congr' ?_)
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_periodic (a := 0) (b := 0) (f := fun q : ℝ × E ↦ g q.2)
    (hg.continuous.comp continuous_snd).continuousOn hK (fun ℓ hℓ _ _ x ↦ hper ℓ hℓ x)
    fun _ _ ↦ hsupp
  have hgi : IntegrableOn g F μ :=
    hF.integrableOn_of_continuous_of_support_subset hK hg.continuous hper hsupp
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  -- The increment along `t v` is supported in `Λ + K'`, and its integral over `F` vanishes.
  have hshift : support (fun x ↦ g (x + t • v)) ⊆ (Λ : Set E) + K' := by
    intro x hx
    obtain ⟨ℓ, hℓ, hk⟩ := mem_coe_add_iff.1 (hsupp hx)
    refine mem_coe_add_iff.2 ⟨ℓ, hℓ, mem_cthickening_of_dist_le _ _ _ _ hk ?_⟩
    rw [dist_eq_norm, show x - ℓ - (x + t • v - ℓ) = -(t • v) by abel, norm_neg, norm_smul,
      Real.norm_of_nonneg ht.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) ht.2
  have hgi' : IntegrableOn (fun x ↦ g (x + t • v)) F μ := hF.integrableOn_of_support_subset hK'
    (hg.continuous.comp (continuous_add_const _)).aestronglyMeasurable
    (fun x ↦ hM 0 (by simp) _) hshift
  rw [hint (fun x ↦ t⁻¹ • (g (x + t • v) - g x)), integral_smul, integral_sub hgi' hgi,
    hF.setIntegral_comp_add_right hper, sub_self, smul_zero]
  intro x hx
  by_contra hxK
  refine hx ?_
  have h1 : g (x + t • v) = 0 := by_contra fun h ↦ hxK (hshift h)
  have h2 : g x = 0 := by_contra fun h ↦ hxK (hKK' (hsupp h))
  simp [h1, h2]

/-! ### The divergence theorem on a time slab -/

section Slab

variable {ι : Type*} [Fintype ι] {a b : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The time derivative of a function on a slab is the derivative of its time slices. -/
private theorem lineDeriv_time_eq_deriv (f : ℝ × E → ℝ) (t : ℝ) (x : E) :
    lineDeriv ℝ f (t, x) (1, 0) = deriv (fun s ↦ f (s, x)) t := by
  simp only [lineDeriv, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk, add_zero]
  simpa using deriv_comp_const_add (fun s ↦ f (s, x)) t 0

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Countable Λ] in
/-- The time derivative of a function supported in `Λ + K` at each time is supported there. -/
private theorem support_lineDeriv_time_subset {f : ℝ × E → ℝ}
    (hfK : ∀ t, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K) (t : ℝ) :
    support (fun x ↦ lineDeriv ℝ f (t, x) (1, 0)) ⊆ (Λ : Set E) + K := by
  intro x hne
  by_contra hxK
  refine hne ?_
  have h0 : (fun s ↦ f (s, x)) = fun _ ↦ 0 := funext fun s ↦ by_contra fun h ↦ hxK (hfK s h)
  simp only [lineDeriv_time_eq_deriv, h0, deriv_const]

/-- The time derivative of a Lipschitz function supported in `Λ + K` at each time is integrable
over a fundamental domain. -/
private theorem integrableOn_lineDeriv_time (hF : IsAddFundamentalDomain Λ F μ) {f : ℝ × E → ℝ}
    {C : ℝ≥0} (hf : LipschitzWith C f) (hK : IsCompact K)
    (hfK : ∀ t, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K) (t : ℝ) :
    IntegrableOn (fun x ↦ lineDeriv ℝ f (t, x) (1, 0)) F μ :=
  hF.integrableOn_of_support_subset hK
    ((measurable_lineDeriv hf.continuous).comp measurable_prodMk_left).aestronglyMeasurable
    (fun x ↦ norm_lineDeriv_le_of_lipschitz ℝ (x₀ := (t, x)) (v := (1, 0)) hf)
    (support_lineDeriv_time_subset hfK t)

/-- The increment of the integral over a fundamental domain is the time integral of the integral of
the time derivative, for functions defined at all times. -/
private theorem setIntegral_sub_eq_integral_lineDeriv_time (hF : IsAddFundamentalDomain Λ F μ)
    (hab : a ≤ b) {f : ℝ × E → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) (hfb : ∃ M : ℝ, ∀ q, ‖f q‖ ≤ M)
    (hK : IsCompact K) (hfK : ∀ t, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K) :
    ∫ x in F, f (b, x) ∂μ - ∫ x in F, f (a, x) ∂μ =
      ∫ t in a..b, ∫ x in F, lineDeriv ℝ f (t, x) (1, 0) ∂μ := by
  obtain ⟨M, hM⟩ := hfb
  have hfi (t : ℝ) : IntegrableOn (fun x ↦ f (t, x)) F μ :=
    hF.integrableOn_of_support_subset hK
      (hf.continuous.comp (Continuous.prodMk_right t)).aestronglyMeasurable
      (fun x ↦ hM _) (hfK t)
  -- The fundamental theorem of calculus in time, and Fubini's theorem.
  have hftc (x : E) : f (b, x) - f (a, x) = ∫ t in Ioc a b, lineDeriv ℝ f (t, x) (1, 0) := by
    have hL : LipschitzWith C fun s ↦ f (s, x) := by
      simpa [comp_def] using hf.comp (LipschitzWith.prodMk_right x)
    rw [← intervalIntegral.integral_of_le hab]
    simp only [lineDeriv_time_eq_deriv]
    exact (hL.lipschitzOnWith.absolutelyContinuousOnInterval.integral_deriv_eq_sub).symm
  rw [← integral_sub (hfi b) (hfi a), intervalIntegral.integral_of_le hab]
  simp only [hftc]
  refine integral_integral_swap (f := fun x t ↦ lineDeriv ℝ f (t, x) (1, 0)) ?_
  -- Integrability on the product: a bounded function supported in a set of finite measure.
  have hfin := hF.measure_inter_coe_add_lt_top hK
  have hon : IntegrableOn (uncurry fun (x : E) (t : ℝ) ↦ lineDeriv ℝ f (t, x) (1, 0))
      ((F ∩ ((Λ : Set E) + K)) ×ˢ Ioc a b) (μ.prod volume) := by
    refine Measure.integrableOn_of_bounded ?_
      ((measurable_lineDeriv hf.continuous).comp measurable_swap).aestronglyMeasurable
      (.of_forall fun q ↦ norm_lineDeriv_le_of_lipschitz ℝ hf)
    rw [Measure.prod_prod]
    exact (ENNReal.mul_lt_top hfin measure_Ioc_lt_top).ne
  rw [Measure.prod_restrict]
  refine hon.of_ae_sdiff_eq_zero
    (hF.nullMeasurableSet.prod measurableSet_Ioc.nullMeasurableSet) (.of_forall fun q hq ↦ ?_)
  by_contra hne
  exact hq.2 ⟨⟨hq.1.1, support_lineDeriv_time_subset hfK q.2 hne⟩, hq.1.2⟩

/-- The divergence theorem for functions defined at all times. -/
private theorem setIntegral_sub_eq_integral_divergence_aux (hF : IsAddFundamentalDomain Λ F μ)
    (hab : a ≤ b) {f : ℝ × E → ℝ} {g : ι → ℝ × E → ℝ} {C : ℝ≥0} {D : ι → ℝ≥0}
    (hf : LipschitzWith C f) (hg : ∀ i, LipschitzWith (D i) (g i))
    (hfb : ∃ M : ℝ, ∀ q, ‖f q‖ ≤ M)
    (hgper : ∀ i, ∀ ℓ ∈ Λ, ∀ t x, g i (t, x + ℓ) = g i (t, x)) (hK : IsCompact K)
    (hfK : ∀ t, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K)
    (hgK : ∀ i t, support (fun x ↦ g i (t, x)) ⊆ (Λ : Set E) + K) (v : ι → E) :
    ∫ x in F, f (b, x) ∂μ - ∫ x in F, f (a, x) ∂μ =
      ∫ t in a..b, ∫ x in F, (lineDeriv ℝ f (t, x) (1, 0) +
        ∑ i, lineDeriv ℝ (g i) (t, x) (0, v i)) ∂μ := by
  -- The space derivatives are derivatives of the slices, and integrate to zero at each time.
  have hx (i : ι) (t : ℝ) (x : E) :
      lineDeriv ℝ (g i) (t, x) (0, v i) = lineDeriv ℝ (fun y ↦ g i (t, y)) x (v i) := by
    simp only [lineDeriv, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  have hslice (i : ι) (t : ℝ) : LipschitzWith (D i) fun y ↦ g i (t, y) := by
    simpa [comp_def] using (hg i).comp (LipschitzWith.prodMk_left t)
  have hxi (i : ι) (t : ℝ) : IntegrableOn (fun x ↦ lineDeriv ℝ (g i) (t, x) (0, v i)) F μ := by
    simp only [hx]
    exact hF.integrableOn_of_support_subset hK.cthickening
      (measurable_lineDeriv (hslice i t).continuous).aestronglyMeasurable
      (fun x ↦ norm_lineDeriv_le_of_lipschitz ℝ (hslice i t))
      (support_lineDeriv_subset (hgK i t) (v i))
  have hzero (t : ℝ) : ∫ x in F, (lineDeriv ℝ f (t, x) (1, 0) +
      ∑ i, lineDeriv ℝ (g i) (t, x) (0, v i)) ∂μ = ∫ x in F, lineDeriv ℝ f (t, x) (1, 0) ∂μ := by
    rw [integral_add (hF.integrableOn_lineDeriv_time hf hK hfK t)
      (integrable_finsetSum _ fun i _ ↦ hxi i t), integral_finsetSum _ fun i _ ↦ hxi i t]
    simp only [hx, hF.setIntegral_lineDeriv_eq_zero (hslice _ t)
      (fun ℓ hℓ x ↦ hgper _ ℓ hℓ t x) hK (hgK _ t), Finset.sum_const_zero, add_zero]
  simp only [hzero]
  exact hF.setIntegral_sub_eq_integral_lineDeriv_time hab hf hfb hK hfK

/-- **The divergence theorem over a fundamental domain.** On a slab `[a, b] × E` let `f` and `gᵢ`
be Lipschitz functions, periodic in space under a countable group `Λ` of translations, and
supported in the translates `Λ + K` of a compact set. Then, for vectors `vᵢ` of `E` and a
fundamental domain `F` of `Λ`,
`∫_F f(b, ·) - ∫_F f(a, ·) = ∫ₐᵇ ∫_F (∂ₜf + Σᵢ ∂_{vᵢ} gᵢ)`. -/
theorem setIntegral_sub_eq_integral_divergence (hF : IsAddFundamentalDomain Λ F μ)
    (hab : a ≤ b) {f : ℝ × E → ℝ} {g : ι → ℝ × E → ℝ} {C : ℝ≥0} {D : ι → ℝ≥0}
    (hf : LipschitzOnWith C f (Icc a b ×ˢ univ))
    (hg : ∀ i, LipschitzOnWith (D i) (g i) (Icc a b ×ˢ univ))
    (hfper : ∀ ℓ ∈ Λ, ∀ t ∈ Icc a b, ∀ x, f (t, x + ℓ) = f (t, x))
    (hgper : ∀ i, ∀ ℓ ∈ Λ, ∀ t ∈ Icc a b, ∀ x, g i (t, x + ℓ) = g i (t, x)) (hK : IsCompact K)
    (hfK : ∀ t ∈ Icc a b, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K)
    (hgK : ∀ i, ∀ t ∈ Icc a b, support (fun x ↦ g i (t, x)) ⊆ (Λ : Set E) + K) (v : ι → E) :
    ∫ x in F, f (b, x) ∂μ - ∫ x in F, f (a, x) ∂μ =
      ∫ t in a..b, ∫ x in F, (lineDeriv ℝ f (t, x) (1, 0) +
        ∑ i, lineDeriv ℝ (g i) (t, x) (0, v i)) ∂μ := by
  -- Extend the functions to all times by their values at `a` and `b`.
  let e : ℝ × E → ℝ × E := fun q ↦ (projIcc a b hab q.1, q.2)
  have he : LipschitzWith 1 e := by
    simpa using ((LipschitzWith.subtypeVal (Icc a b)).comp
      ((LipschitzWith.projIcc hab).comp LipschitzWith.prod_fst)).prodMk
        (LipschitzWith.prod_snd (X := ℝ) (Y := E))
  have hmaps : MapsTo e univ (Icc a b ×ˢ univ) := fun q _ ↦
    ⟨(projIcc a b hab q.1).property, mem_univ _⟩
  have hel {t : ℝ} (ht : t ∈ Icc a b) (x : E) : e (t, x) = (t, x) := by
    simp [e, projIcc_of_mem hab ht]
  have hderiv (h : ℝ × E → ℝ) {t : ℝ} (ht : t ∈ Ioo a b) (x : E) (w : ℝ × E) :
      lineDeriv ℝ (h ∘ e) (t, x) w = lineDeriv ℝ h (t, x) w := by
    refine Filter.EventuallyEq.lineDeriv_eq ?_
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds ht.1 ht.2) (univ_mem (f := 𝓝 x))] with q hq
    exact congrArg h (hel (Ioo_subset_Icc_self hq.1) q.2)
  obtain ⟨M, -, hM⟩ := exists_norm_le_of_periodic
    (hf.continuousOn.mono (prod_mono_right (subset_univ K))) hK hfper hfK
  have key := hF.setIntegral_sub_eq_integral_divergence_aux (f := f ∘ e) (g := fun i ↦ g i ∘ e)
    hab (lipschitzOnWith_univ.1 (hf.comp he.lipschitzOnWith hmaps))
    (fun i ↦ lipschitzOnWith_univ.1 ((hg i).comp he.lipschitzOnWith hmaps))
    ⟨M, fun q ↦ hM _ (projIcc a b hab q.1).property _⟩
    (fun i ℓ hℓ t x ↦ hgper i ℓ hℓ _ (projIcc a b hab t).property x) hK
    (fun t ↦ hfK _ (projIcc a b hab t).property)
    (fun i t ↦ hgK i _ (projIcc a b hab t).property) v
  simp only [comp_apply, hel (left_mem_Icc.2 hab), hel (right_mem_Icc.2 hab)] at key
  rw [key]
  refine intervalIntegral.integral_congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le hab] at ht
  simp only [hderiv _ ht]

end Slab

end MeasureTheory.IsAddFundamentalDomain
