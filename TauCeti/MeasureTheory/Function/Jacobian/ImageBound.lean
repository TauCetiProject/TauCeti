/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.MeasureTheory.Function.LusinN.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Images of arbitrary sets under differentiable maps

Let `f : E → E` be differentiable within an arbitrary set `s` of a finite-dimensional real normed
space with an additive Haar measure `μ`, with derivative `f' x` at `x ∈ s`. Mathlib bounds
`μ (f '' s)` by `∫⁻ x in s, |det f' x| ∂μ` for measurable `s`
(`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`). For arbitrary `s`, outer measure
still satisfies the cruder bound `μ (f '' s) ≤ K μ s` when `|det f' x| ≤ K` on `s`
(`MeasureTheory.addHaar_image_le_mul_of_forall_abs_det_le`), and the image of `s` is null when
`det f' = 0` almost everywhere on `s` (`MeasureTheory.addHaar_image_eq_zero_of_ae_det_eq_zero`).

On the real line these give, for `f` with derivative `f'` at every point of an arbitrary set `A`:
`λ(f(A)) ≤ K λ(A)` when `|f'| ≤ K` on `A` (`TauCeti.volume_image_le_of_abs_deriv_le`;
J. J. Benedetto and W. Czaja, *Integration and Modern Analysis*, Birkhäuser 2009, Lemma 4.6.1,
p. 195), and `λ(f(A)) = 0` when `f' = 0` almost everywhere on `A`
(`TauCeti.volume_image_eq_zero_of_ae_deriv_eq_zero`; the backward direction of Benedetto–Czaja,
Theorem 4.6.4, p. 198).

The proof of the bound follows Mathlib's proof of
`MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv`: partition `s` into the traces of
countably many disjoint measurable sets `t n` on which `f` is close to the linear map `f' yₙ`
(`exists_partition_approximatesLinearOn_of_hasFDerivWithinAt`), on each of which `f` expands
outer measure by at most `|det f' yₙ| + ε` (`MeasureTheory.addHaar_image_le_mul_of_det_lt`), and
sum over a measurable hull of `s`.

For maps with Lusin's property (N) that are differentiable almost everywhere on `s`, the
integral bound holds even for arbitrary `s`
(`TauCeti.HasLusinN.addHaar_image_le_lintegral_abs_det_fderiv`).
On the line the integrand is the absolute derivative
(`TauCeti.HasLusinN.volume_image_le_lintegral_enorm_deriv`).

A function continuous on an order-connected set, with property (N) there and with nonnegative
derivative almost everywhere, is monotone (`TauCeti.HasLusinN.monotoneOn_of_ae_deriv_nonneg`).
Almost every value is taken only at points with positive derivative; but if `f d < f c` and
`c < d`, a value between them is taken for the last time in `[c, d]` at a point where the
derivative cannot be positive. If the derivative is `0` almost everywhere on `[a, b]`, the function
is constant (`TauCeti.HasLusinN.eq_of_ae_hasDerivAt_zero`).
-/

public section

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal Pointwise

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {f : E → E} {s : Set E} {f' : E → E →L[ℝ] E}

/-- **Image bound for arbitrary sets**: if `f` has derivative `f' x` within `s` at every point of
an arbitrary set `s`, with `|det f' x| ≤ K`, then `μ (f '' s) ≤ K μ s` for the outer measure `μ`.
For measurable `s`, Mathlib's `MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv` is
sharper. -/
theorem addHaar_image_le_mul_of_forall_abs_det_le
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) {K : ℝ≥0}
    (hK : ∀ x ∈ s, |(f' x).det| ≤ K) : μ (f '' s) ≤ K * μ s := by
  -- The bound `(K + ε) μ s` for `ε > 0`.
  have key (ε : ℝ≥0) (hε : 0 < ε) : μ (f '' s) ≤ (K + ε : ℝ≥0) * μ s := by
    rcases eq_empty_or_nonempty s with rfl | hs
    · simp
    have : ∀ A : E →L[ℝ] E, ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : Set E, ApproximatesLinearOn f A t δ →
        μ (f '' t) ≤ (Real.toNNReal |A.det| + ε : ℝ≥0) * μ t := by
      intro A
      have I : ENNReal.ofReal |A.det| < (Real.toNNReal |A.det| + ε : ℝ≥0) := by
        simp only [ENNReal.ofReal, lt_add_iff_pos_right, hε, ENNReal.coe_lt_coe]
      obtain ⟨δ, h, hδ⟩ := ((addHaar_image_le_mul_of_det_lt μ A I).and self_mem_nhdsWithin).exists
      exact ⟨δ, hδ, fun t ht ↦ h t f ht⟩
    choose δ hδ using this
    obtain ⟨t, A, t_disj, t_meas, t_cover, ht, Af'⟩ :=
      exists_partition_approximatesLinearOn_of_hasFDerivWithinAt f s f' hf' δ fun A ↦ (hδ A).1.ne'
    -- Sum over the traces of the pieces on a measurable hull `u` of `s`.
    set u := toMeasurable μ s
    calc μ (f '' s) ≤ μ (⋃ n, f '' (s ∩ t n)) := by
          rw [← image_iUnion, ← inter_iUnion]
          exact measure_mono (image_mono (subset_inter Subset.rfl t_cover))
      _ ≤ ∑' n, μ (f '' (s ∩ t n)) := measure_iUnion_le _
      _ ≤ ∑' n, (K + ε : ℝ≥0) * μ (u ∩ t n) := by
          refine tsum_le_tsum fun n ↦ ((hδ (A n)).2 _ (ht n)).trans ?_
          obtain ⟨y, ys, hy⟩ := Af' hs n
          rw [hy]
          gcongr
          · exact Real.toNNReal_le_iff_le_coe.2 (hK y ys)
          · exact subset_toMeasurable μ s
      _ = (K + ε : ℝ≥0) * μ (⋃ n, u ∩ t n) := by
          rw [ENNReal.tsum_mul_left, measure_iUnion
            (pairwise_disjoint_mono t_disj fun n ↦ inter_subset_right)
            fun n ↦ (measurableSet_toMeasurable μ s).inter (t_meas n)]
      _ ≤ (K + ε : ℝ≥0) * μ s := by
          rw [← measure_toMeasurable s]
          gcongr
          exact iUnion_subset fun n ↦ inter_subset_left
  rcases eq_or_ne (μ s) ∞ with hs | hs
  · rcases eq_or_ne K 0 with rfl | hK0
    · rw [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero]
      exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ hf'
        fun x hx ↦ abs_nonpos_iff.1 (by simpa using hK x hx)
    · rw [hs, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hK0)]
      exact le_top
  have hlim : Tendsto (fun ε : ℝ≥0 ↦ ((K + ε : ℝ≥0) : ℝ≥0∞) * μ s) (𝓝[>] 0) (𝓝 (K * μ s)) := by
    refine ENNReal.Tendsto.mul_const ?_ (.inr hs)
    have h : Tendsto (fun ε : ℝ≥0 ↦ K + ε) (𝓝 0) (𝓝 (K + 0)) := tendsto_const_nhds.add tendsto_id
    rw [add_zero] at h
    exact ENNReal.tendsto_coe.2 (h.mono_left nhdsWithin_le_nhds)
  exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono key)

/-- **Null images**: if `f` has derivative `f' x` within `s` at every point of an arbitrary set
`s`, and `det f' x = 0` for almost every `x ∈ s`, then `f '' s` is null. -/
theorem addHaar_image_eq_zero_of_ae_det_eq_zero
    (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (h : ∀ᵐ x ∂μ, x ∈ s → (f' x).det = 0) :
    μ (f '' s) = 0 := by
  have h₁ : μ {x | x ∈ s ∧ (f' x).det ≠ 0} = 0 := by
    rw [ae_iff] at h
    simpa only [not_imp] using h
  have h₀ : μ (f '' {x | x ∈ s ∧ (f' x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun x hx ↦ (hf' x hx.1).mono (sep_subset _ _)) fun _ hx ↦ hx.2
  have h₁' : μ (f '' {x | x ∈ s ∧ (f' x).det ≠ 0}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (fun x hx ↦ ((hf' x hx.1).mono (sep_subset _ _)).differentiableWithinAt) h₁
  refine measure_mono_null (fun _ ⟨x, hx, hfx⟩ ↦ ?_) (measure_union_null h₀ h₁')
  by_cases hd : (f' x).det = 0
  · exact .inl ⟨x, ⟨hx, hd⟩, hfx⟩
  · exact .inr ⟨x, ⟨hx, hd⟩, hfx⟩

end MeasureTheory

namespace TauCeti

open MeasureTheory

/-- For a map with property (N) differentiable almost everywhere on an arbitrary set `s`,
the outer measure of its image is bounded by the integral of the absolute Jacobian. -/
theorem HasLusinN.addHaar_image_le_lintegral_abs_det_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → E} {s : Set E} (hn : HasLusinN f s μ μ)
    (hd : ∀ᵐ x ∂μ.restrict s, DifferentiableAt ℝ f x) :
    μ (f '' s) ≤ ∫⁻ x in s, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ := by
  let D := {x | DifferentiableAt ℝ f x}
  have hD : MeasurableSet D := measurableSet_of_differentiableAt ℝ f
  have he : s ∩ D =ᵐ[μ] s :=
    Filter.inter_eventuallyEqSet_left.mpr (ae_imp_of_ae_restrict hd)
  -- Discard the exceptional set before enlarging to the differentiability points in the hull.
  rw [← measure_congr (hn.image_ae_eq_image_of_subset inter_subset_left he),
    ← Measure.restrict_toMeasurable_of_sfinite s]
  calc
    _ ≤ μ (f '' (toMeasurable μ s ∩ D)) :=
      measure_mono (image_mono (inter_subset_inter_left D (subset_toMeasurable μ s)))
    _ ≤ ∫⁻ x in toMeasurable μ s ∩ D, ENNReal.ofReal |(fderiv ℝ f x).det| ∂μ :=
      MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv μ
        ((measurableSet_toMeasurable μ s).inter hD) fun x hx ↦ hx.2.hasFDerivAt.hasFDerivWithinAt
    _ ≤ _ := lintegral_mono_set inter_subset_left

variable {f f' : ℝ → ℝ} {A : Set ℝ}

/-- For a function with property (N) differentiable almost everywhere on an arbitrary set
`s`, the outer measure of its image is at most the integral of `|f'|` over `s`. -/
theorem HasLusinN.volume_image_le_lintegral_enorm_deriv {s : Set ℝ} (hn : HasLusinN f s)
    (hd : ∀ᵐ x ∂volume.restrict s, DifferentiableAt ℝ f x) :
    volume (f '' s) ≤ ∫⁻ x in s, ‖deriv f x‖ₑ := by
  simpa only [← toSpanSingleton_deriv, ContinuousLinearMap.det_toSpanSingleton,
    Real.eNorm_eq_ofReal_abs] using hn.addHaar_image_le_lintegral_abs_det_fderiv hd

/-- **Image estimate** (Benedetto–Czaja, Lemma 4.6.1, p. 195): if `f` has a derivative `f' x`
within `A` at every point of an arbitrary set `A`, with `|f' x| ≤ K`, then
`λ(f(A)) ≤ K λ(A)` for Lebesgue outer measure. -/
theorem volume_image_le_of_abs_deriv_le (hf : ∀ x ∈ A, HasDerivWithinAt f (f' x) A x) {K : ℝ≥0}
    (hK : ∀ x ∈ A, |f' x| ≤ K) : volume (f '' A) ≤ K * volume A :=
  addHaar_image_le_mul_of_forall_abs_det_le volume (fun x hx ↦ (hf x hx).hasFDerivWithinAt)
    fun x hx ↦ by simpa only [ContinuousLinearMap.det_toSpanSingleton] using hK x hx

/-- **Null images** (the backward direction of Benedetto–Czaja, Theorem 4.6.4, p. 198): if `f`
has a derivative `f' x` within `A` at every point of an arbitrary set `A`, and `f' = 0` almost
everywhere on `A`, then `f(A)` is null. -/
theorem volume_image_eq_zero_of_ae_deriv_eq_zero (hf : ∀ x ∈ A, HasDerivWithinAt f (f' x) A x)
    (h : ∀ᵐ x, x ∈ A → f' x = 0) : volume (f '' A) = 0 :=
  addHaar_image_eq_zero_of_ae_det_eq_zero volume (fun x hx ↦ (hf x hx).hasFDerivWithinAt) <| by
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using h

/-- **Monotonicity from Lusin's property (N).** A function continuous on an order-connected set
`s`, with property (N) on `s`, which at almost every interior point of `s` is differentiable with
nonnegative derivative, is monotone on `s`. -/
theorem HasLusinN.monotoneOn_of_ae_deriv_nonneg {s : Set ℝ} (hn : HasLusinN f s)
    (hs : s.OrdConnected) (hc : ContinuousOn f s)
    (hd : ∀ᵐ x, x ∈ interior s → DifferentiableAt ℝ f x)
    (h0 : ∀ᵐ x, x ∈ interior s → 0 ≤ deriv f x) : MonotoneOn f s := by
  intro c hcs d hds hcd
  by_contra! hlt
  have hsub : Icc c d ⊆ s := hs.out hcs hds
  have hint : Ioo c d ⊆ interior s := interior_Icc.symm.subset.trans (interior_mono hsub)
  -- Almost every value is taken in `(c, d)` only at points with positive derivative.
  have hbad : volume (f '' {x ∈ Ioo c d | ¬ (DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x)}) = 0 := by
    refine hasLusinN_def.1 hn _ (fun x hx ↦ interior_subset (hint hx.1))
      (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hd, h0] with x h₁ h₂ hx using hx.2 ⟨h₁ (hint hx.1), h₂ (hint hx.1)⟩
  have hcrit : volume (f '' {x | DifferentiableAt ℝ f x ∧ deriv f x = 0}) = 0 :=
    volume_image_eq_zero_of_ae_deriv_eq_zero (fun x hx ↦ hx.1.hasDerivAt.hasDerivWithinAt)
      (ae_of_all _ fun x hx ↦ hx.2)
  obtain ⟨y, hy, hyn⟩ : ∃ y ∈ Ioo (f d) (f c), y ∉
      f '' {x ∈ Ioo c d | ¬ (DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x)} ∪
        f '' {x | DifferentiableAt ℝ f x ∧ deriv f x = 0} := by
    by_contra h
    have := measure_mono_null (fun y hy ↦ by_contra fun hyn ↦ h ⟨y, hy, hyn⟩)
      (measure_union_null hbad hcrit)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  -- The last point `x` of `[c, d]` at which `f` is at least `y`.
  have hK : IsCompact (Icc c d ∩ f ⁻¹' Ici y) :=
    isCompact_Icc.of_isClosed_subset
      ((hc.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨x, ⟨hx, hyx : y ≤ f x⟩, hmax⟩ :=
    hK.exists_isGreatest ⟨c, left_mem_Icc.2 hcd, hy.2.le⟩
  have hxd : x < d := hx.2.lt_of_ne (by rintro rfl; exact hyx.not_gt hy.1)
  have hright : ∀ᶠ t in 𝓝[>] x, f t < y := by
    filter_upwards [Ioc_mem_nhdsGT hxd] with t ht
    by_contra! h
    exact (hmax ⟨⟨hx.1.trans ht.1.le, ht.2⟩, h⟩).not_gt ht.1
  have hfx : f x = y := by
    refine (le_of_tendsto ?_ (hright.mono fun _ ↦ le_of_lt)).antisymm hyx
    exact (hc x (hsub hx)).mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioc_mem_nhdsGT hxd) fun t ht ↦ hsub ⟨hx.1.trans ht.1.le, ht.2⟩))
  have hcx : c < x := hx.1.lt_of_ne (by rintro rfl; exact hy.2.ne' hfx)
  have hgood : DifferentiableAt ℝ f x ∧ 0 ≤ deriv f x := by
    by_contra h
    exact hyn (.inl ⟨x, ⟨⟨hcx, hxd⟩, h⟩, hfx⟩)
  refine hyn (.inr ⟨x, ⟨hgood.1, le_antisymm ?_ hgood.2⟩, hfx⟩)
  refine le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1
    hgood.1.hasDerivAt.hasDerivWithinAt) ?_
  filter_upwards [hright, self_mem_nhdsWithin] with t ht hxt
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 (mem_Ioi.1 hxt).le)

/-- A function continuous on `[a, b]`, with Lusin's property (N) on `[a, b]` and with derivative
`0` at almost every point of `[a, b]`, is constant on `[a, b]`. -/
theorem HasLusinN.eq_of_ae_hasDerivAt_zero {a b : ℝ} (hn : HasLusinN f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) (h0 : ∀ᵐ x, x ∈ Icc a b → HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  have ha : a ∈ Icc a b := left_mem_Icc.2 (hx.1.trans hx.2)
  have hneg : HasLusinN (-f) (Icc a b) := hasLusinN_def.2 fun t ht h ↦ by
    rw [show (-f) '' t = -(f '' t) by simp only [← image_neg_eq_neg, image_image, Pi.neg_def],
      Measure.measure_neg]
    exact hasLusinN_def.1 hn t ht h
  -- Both `f` and `-f` are monotone.
  refine le_antisymm (neg_le_neg_iff.1 (hneg.monotoneOn_of_ae_deriv_nonneg ordConnected_Icc hc.neg
    ?_ ?_ ha hx hx.1)) (hn.monotoneOn_of_ae_deriv_nonneg ordConnected_Icc hc ?_ ?_ ha hx hx.1)
  all_goals filter_upwards [h0] with z hz hzI
  · exact (hz (interior_subset hzI)).neg.differentiableAt
  · simp [(hz (interior_subset hzI)).neg.deriv]
  · exact (hz (interior_subset hzI)).differentiableAt
  · exact (hz (interior_subset hzI)).deriv.ge

end TauCeti
