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
import Mathlib.Topology.Order.IntermediateValue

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
(`TauCeti.HasLusinN.volume_image_le_lintegral_enorm_deriv`). With the intermediate value theorem
it follows that a function continuous on `[a, b]`, with property (N) there and with derivative `0`
almost everywhere, is constant on `[a, b]` (`TauCeti.HasLusinN.eq_of_ae_hasDerivAt_zero`).
-/

public section

noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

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

/-- A function continuous on `[a, b]`, with Lusin's property (N) on `[a, b]` and with derivative
`0` at almost every point of `[a, b]`, is constant on `[a, b]`. -/
theorem HasLusinN.eq_of_ae_hasDerivAt_zero {a b : ℝ} (hn : HasLusinN f (Icc a b))
    (hc : ContinuousOn f (Icc a b)) (h0 : ∀ᵐ x, x ∈ Icc a b → HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, f x = f a := by
  intro x hx
  have h0' : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt f 0 x :=
    (ae_restrict_iff' measurableSet_Icc).2 h0
  -- the image of `[a, b]` is null, and it contains the interval between `f a` and `f x`
  have himage : volume (f '' Icc a b) = 0 := by
    refine le_antisymm ((hn.volume_image_le_lintegral_enorm_deriv
      (h0'.mono fun _ hd ↦ hd.differentiableAt)).trans_eq ?_) bot_le
    rw [lintegral_congr_ae (h0'.mono fun _ hd ↦ by rw [hd.deriv, eNorm_zero]), lintegral_zero]
  have hax : uIcc a x ⊆ Icc a b := uIcc_subset_Icc (left_mem_Icc.2 (hx.1.trans hx.2)) hx
  have hvol := measure_mono_null ((intermediate_value_uIcc (hc.mono hax)).trans (image_mono hax))
    himage
  rw [Real.volume_interval, ENNReal.ofReal_eq_zero] at hvol
  exact sub_eq_zero.1 (abs_nonpos_iff.1 hvol)

end TauCeti
