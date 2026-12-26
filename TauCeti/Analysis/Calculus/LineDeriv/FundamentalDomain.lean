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
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Algebra.Group.Subgroup.Pointwise.Set
import TauCeti.Analysis.Calculus.LineDeriv.Prod
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.MeasureTheory.Group.FundamentalDomain.Translation
import TauCeti.MeasureTheory.Group.Subgroup
import TauCeti.Topology.MetricSpace.Lipschitz.Compact

/-!
# The divergence theorem over a fundamental domain for periodic Lipschitz functions

Let `Λ` be a countable group of translations of a finite-dimensional real space `E`, with
fundamental domain `F`, and let `K ⊆ E` be compact. The functions considered here are
`Λ`-periodic, Lipschitz, and supported in the translates `Λ + K` of `K`; the quotient `E/Λ` need
not be compact.

* `MeasureTheory.IsAddFundamentalDomain.setIntegral_lineDeriv_eq_zero`: the integral over `F` of a
  directional derivative of such a function vanishes. There are no boundary terms, because the
  integral over `F` of a periodic function is translation invariant.
* `MeasureTheory.IsAddFundamentalDomain.setIntegral_sub_eq_integral_divergence`: for functions
  `f` and `gᵢ` on a time slab `[a, b] × E`,
  `∫_F f(b, ·) - ∫_F f(a, ·) = ∫ₐᵇ ∫_F (∂ₜf + Σᵢ ∂_{vᵢ} gᵢ)`.
  This is the form in which energy identities for first-order systems with periodic coefficients
  use the divergence theorem.

For `Λ = ⊥` and `F = E` these are the statements for functions with compact support in space.

## Acknowledgments

The proof of `setIntegral_lineDeriv_eq_zero` adapts that of Mathlib's
`LipschitzWith.integral_lineDeriv_mul_eq` (`Mathlib.Analysis.Calculus.Rademacher`), which is for
compactly supported functions on the whole space, to periodic functions and fundamental domains. It
uses the limit of difference quotients proved there,
`LipschitzWith.integral_inv_smul_sub_mul_tendsto_integral_lineDeriv_mul`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Pointwise Topology

variable {E : Type*} [NormedAddCommGroup E] {Λ : AddSubgroup E} {K : Set E}

namespace MeasureTheory.IsAddFundamentalDomain

variable [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {F : Set E}
  [Countable Λ]

omit [MeasurableSpace E] [BorelSpace E] [Countable Λ] in
/-- Moving a function supported in `Λ + K` by at most `v` keeps its support in the translates of a
closed thickening of `K`. -/
private theorem support_comp_add_smul_subset {V : Type*} [Zero V] {g : E → V}
    (hsupp : support g ⊆ (Λ : Set E) + K) (v : E) {t : ℝ} (ht : ‖t‖ ≤ 1) :
    support (fun x ↦ g (x + t • v)) ⊆ (Λ : Set E) + cthickening ‖v‖ K := by
  intro x hx
  obtain ⟨ℓ, hℓ, hk⟩ := AddSubgroup.mem_coe_add_iff.1 (hsupp hx)
  refine AddSubgroup.mem_coe_add_iff.2 ⟨ℓ, hℓ, mem_cthickening_of_dist_le _ _ _ _ hk ?_⟩
  rw [dist_sub_right, dist_self_add_right, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg v) ht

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
    exact hxK (support_comp_add_smul_subset hsupp v (by simpa using ht) hne)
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
  have hAm : NullMeasurableSet A μ :=
    hF.nullMeasurableSet.inter (Λ.measurableSet_coe_add hK'.measurableSet).nullMeasurableSet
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
  obtain ⟨M, -, hM⟩ := hK.exists_norm_le_of_periodic hg.continuous.continuousOn hper hsupp
  have hgi : IntegrableOn g F μ :=
    hF.integrableOn_of_continuous_of_support_subset hK hg.continuous hper hsupp
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  -- The increment along `t v` is supported in `Λ + K'`, and its integral over `F` vanishes.
  have hshift : support (fun x ↦ g (x + t • v)) ⊆ (Λ : Set E) + K' :=
    support_comp_add_smul_subset hsupp v (by simpa [abs_of_pos ht.1] using ht.2)
  have hgi' : IntegrableOn (fun x ↦ g (x + t • v)) F μ := hF.integrableOn_of_support_subset hK'
    (hg.continuous.comp (continuous_add_const _)).aestronglyMeasurable
    (fun x ↦ hM _) hshift
  rw [hint (fun x ↦ t⁻¹ • (g (x + t • v) - g x)), integral_smul, integral_sub hgi' hgi,
    hF.setIntegral_comp_add_right
      (Λ.forall_vadd_ae_eq_iff.2 fun ℓ hℓ ↦ .of_forall (hper ℓ hℓ)),
    sub_self, smul_zero]
  intro x hx
  by_contra hxK
  refine hx ?_
  have h1 : g (x + t • v) = 0 := by_contra fun h ↦ hxK (hshift h)
  have h2 : g x = 0 := by_contra fun h ↦ hxK (hKK' (hsupp h))
  simp [h1, h2]

/-! ### The divergence theorem on a time slab -/

section Slab

variable {ι : Type*} [Fintype ι] {a b : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Countable Λ] in
/-- The time derivative of a function supported in `Λ + K` at each time is supported there. -/
private theorem support_lineDeriv_time_subset {f : ℝ × E → ℝ}
    (hfK : ∀ t, support (fun x ↦ f (t, x)) ⊆ (Λ : Set E) + K) (t : ℝ) :
    support (fun x ↦ lineDeriv ℝ f (t, x) (1, 0)) ⊆ (Λ : Set E) + K := by
  intro x hne
  by_contra hxK
  refine hne ?_
  have h0 : (fun s ↦ f (s, x)) = fun _ ↦ 0 := funext fun s ↦ by_contra fun h ↦ hxK (hfK s h)
  simp only [TauCeti.lineDeriv_one_zero, h0, deriv_const]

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
    simp only [TauCeti.lineDeriv_one_zero]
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
  have hslice (i : ι) (t : ℝ) : LipschitzWith (D i) fun y ↦ g i (t, y) := by
    simpa [comp_def] using (hg i).comp (LipschitzWith.prodMk_left t)
  have hxi (i : ι) (t : ℝ) : IntegrableOn (fun x ↦ lineDeriv ℝ (g i) (t, x) (0, v i)) F μ := by
    simp only [TauCeti.lineDeriv_zero_mk]
    exact hF.integrableOn_of_support_subset hK.cthickening
      (measurable_lineDeriv (hslice i t).continuous).aestronglyMeasurable
      (fun x ↦ norm_lineDeriv_le_of_lipschitz ℝ (hslice i t))
      (support_lineDeriv_subset (hgK i t) (v i))
  have hzero (t : ℝ) : ∫ x in F, (lineDeriv ℝ f (t, x) (1, 0) +
      ∑ i, lineDeriv ℝ (g i) (t, x) (0, v i)) ∂μ = ∫ x in F, lineDeriv ℝ f (t, x) (1, 0) ∂μ := by
    rw [integral_add (hF.integrableOn_lineDeriv_time hf hK hfK t)
      (integrable_finsetSum _ fun i _ ↦ hxi i t), integral_finsetSum _ fun i _ ↦ hxi i t]
    simp only [TauCeti.lineDeriv_zero_mk, hF.setIntegral_lineDeriv_eq_zero (hslice _ t)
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
  obtain ⟨M, -, hM⟩ := hK.exists_norm_le_of_periodic_slab
    (hf.continuousOn.mono (prod_mono_right (subset_univ K))) hfper hfK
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
