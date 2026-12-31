/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integrals over small sets, uniformly in the translation

The integral of an integrable function over a set tends to zero with the measure of the set. On a
group with a measure invariant under left translations and inversion this is uniform over the
functions `t ↦ f (x / t)`, `x ∈ G`, since `t ↦ x / t` preserves the measure. Hence the part over a
small set of a convolution integral of an integrable function with a bounded kernel is small
uniformly on the group.

## Main results

* `MeasureTheory.tendsto_setLIntegral_div_left_zero`, additive form
  `MeasureTheory.tendsto_setLIntegral_sub_left_zero`: if `μ (s i) → 0` and `∫⁻ f ∂μ` is finite,
  then `∫⁻ t in s i, f (x / t) ∂μ` tends to zero uniformly in `x`.
* `MeasureTheory.Integrable.tendstoUniformly_setIntegral_smul_div_left`, additive form
  `MeasureTheory.Integrable.tendstoUniformly_setIntegral_smul_sub_left`: the integrals
  `∫ t in s i, k t • g (x / t) ∂μ`, with `g` integrable and `k` bounded, tend to zero uniformly
  in `x`.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

variable {ι G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableInv G]
  {μ : Measure G} [μ.IsMulLeftInvariant] [μ.IsInvInvariant] {l : Filter ι} {s : ι → Set G}

/-- **Lower integrals over small sets, uniformly in the translation.** If `μ (s i) → 0` and
`∫⁻ f ∂μ` is finite, then `∫⁻ t in s i, f (x / t) ∂μ` tends to zero uniformly in `x`. The limit is
taken along `l ×ˢ ⊤`, which expresses uniformity in the second variable. Neither `f` nor the
sets `s i` need be measurable. -/
@[to_additive /-- **Lower integrals over small sets, uniformly in the translation.** If
`μ (s i) → 0` and `∫⁻ f ∂μ` is finite, then `∫⁻ t in s i, f (x - t) ∂μ` tends to zero uniformly in
`x`. The limit is taken along `l ×ˢ ⊤`, which expresses uniformity in the second variable. Neither
`f` nor the sets `s i` need be measurable. -/]
theorem tendsto_setLIntegral_div_left_zero {f : G → ℝ≥0∞} (hf : ∫⁻ x, f x ∂μ ≠ ∞)
    (hs : Tendsto (μ ∘ s) l (𝓝 0)) :
    Tendsto (fun q : ι × G ↦ ∫⁻ t in s q.1, f (q.2 / t) ∂μ) (l ×ˢ ⊤) (𝓝 0) := by
  -- The reflected translate `x / s i` has the measure of `s i`.
  have hmeas (q : ι × G) : μ ((q.2 / ·) '' s q.1) = μ (s q.1) := by
    rw [← (Measure.measurePreserving_div_left μ q.2).measure_preimage_emb
      (MeasurableEquiv.divLeft q.2).measurableEmbedding, preimage_image_eq _ div_right_injective]
  refine (tendsto_setLIntegral_zero hf (s := fun q : ι × G ↦ (q.2 / ·) '' s q.1)
    ((hs.comp tendsto_fst).congr fun q ↦ (hmeas q).symm)).congr fun q ↦ ?_
  exact ((Measure.measurePreserving_div_left μ q.2).setLIntegral_comp_emb
    (MeasurableEquiv.divLeft q.2).measurableEmbedding _ _).symm

variable {𝕜 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedRing 𝕜] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E]

/-- **Convolution integrals over small sets.** If `g` is integrable, `k` is almost everywhere
bounded and `μ (s i) → 0`, then `∫ t in s i, k t • g (x / t) ∂μ` tends to zero uniformly in `x`. -/
@[to_additive (dont_translate := 𝕜 E) tendstoUniformly_setIntegral_smul_sub_left
/-- **Convolution integrals over small sets.** If `g` is integrable, `k` is almost everywhere
bounded and `μ (s i) → 0`, then `∫ t in s i, k t • g (x - t) ∂μ` tends to zero uniformly in `x`. -/]
theorem Integrable.tendstoUniformly_setIntegral_smul_div_left {g : G → E} (hg : Integrable g μ)
    {k : G → 𝕜} {C : ℝ} (hk : ∀ᵐ t ∂μ, ‖k t‖ ≤ C) (hs : Tendsto (μ ∘ s) l (𝓝 0)) :
    TendstoUniformly (fun i x ↦ ∫ t in s i, k t • g (x / t) ∂μ) (fun _ ↦ 0) l := by
  have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
    (tendsto_setLIntegral_div_left_zero hg.2.ne hs) (.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h
  rw [← tendsto_prod_top_iff, tendsto_zero_iff_eNorm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) fun q ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_of_ae hk] with t ht
  refine eNorm_smul_le.trans ?_
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ht

end MeasureTheory
