/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Lebesgue
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Riesz–Thorin interpolation into a common normed space

Compatible bounded complex-linear maps `T₀ : L^{p₀}(μ; E) → F` and
`T₁ : L^{p₁}(μ; E) → F` induce a bounded map `Lᵖ(μ; E) → F`, with norm at most
`‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ`, where `1 / p = (1 - θ) / p₀ + θ / p₁`.
All three exponents may be infinite. Neither the source measure nor the target normed space
needs a finiteness assumption; in particular, `F` need not be complete.

Taking `F = Lp Y ∞ ν` gives the infinite-output endpoint of Riesz–Thorin on an arbitrary
measure `ν`. The theorem `ContinuousLinearMap.ae_norm_add_le_rpow_mul_rpow_mul_norm`
expresses this as an almost everywhere bound, without a σ-finiteness assumption on `ν`.

The operator `ContinuousLinearMap.rieszThorinToNormed` agrees with `T₀ + T₁` on every
decomposition `f = f₀ + f₁` and is uniquely characterized by that property. This also covers
the infinite source exponent, where finite-measure simple functions need not be dense.

The argument uses the contractive inclusion of `Lᵖ` into the complex interpolation space
of its endpoint Lebesgue couple, followed by functoriality into the constant couple `(F, F)`.
The central formal ingredients are `TauCeti.CompatibleCouple.ComplexMethodSpace.map` and
`TauCeti.CompatibleCouple.exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le_of_mem_Ioo`.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976,
  Theorems 4.1.2 and 5.1.1 (exact interpolation and interpolation of Lebesgue spaces).
-/

public noncomputable section

open MeasureTheory Set TauCeti TauCeti.CompatibleCouple
open scoped ENNReal

namespace ContinuousLinearMap

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)]
  (T₀ : Lp E p₀ μ →L[ℂ] F) (T₁ : Lp E p₁ μ →L[ℂ] F)
  (h : ∀ (f₀ : Lp E p₀ μ) (f₁ : Lp E p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → T₀ f₀ = T₁ f₁)
  {θ : ℝ}

omit [Fact (1 ≤ p)] in
include h in
/-- **Riesz–Thorin for a common target.** The sum of the compatible endpoint operators obeys
the interpolated norm bound on every decomposition of an `Lᵖ` function, for `0 ≤ θ ≤ 1`,
`1 ≤ p₀, p₁ ≤ ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. The target is any complex normed space,
and the measure is arbitrary. -/
theorem norm_add_le_rpow_mul_rpow_mul_norm (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {M₀ M₁ : ℝ}
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖)
    {f : Lp E p μ} {f₀ : Lp E p₀ μ} {f₁ : Lp E p₁ μ}
    (hf : ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑f) :
    ‖T₀ f₀ + T₁ f₁‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hθ with rfl | rfl | hθ
  · -- at `θ = 0` the function `f₁ = f - f₀` lies in both spaces
    obtain rfl : p = p₀ := inv_injective (by simpa using hp)
    have h₁' : T₀ (f - f₀) = T₁ f₁ := h _ _ <| by
      filter_upwards [Lp.coeFn_sub f f₀, hf] with x hx hx'
      rw [hx, Pi.sub_apply, ← hx', Pi.add_apply, add_sub_cancel_left]
    simpa [← h₁'] using h₀ f
  · obtain rfl : p = p₁ := inv_injective (by simpa using hp)
    have h₀' : T₀ f₀ = T₁ (f - f₁) := h _ _ <| by
      filter_upwards [Lp.coeFn_sub f f₁, hf] with x hx hx'
      rw [hx, Pi.sub_apply, ← hx', Pi.add_apply, add_sub_cancel_right]
    simpa [h₀'] using h₁ f
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq Fact.out Fact.out (Ioo_subset_Icc_self hθ) hp⟩
  let C := lebesgue ℂ E μ p₀ p₁
  let D := refl ℂ F
  have hD (x : C.inter) : D.fstToSum (T₀ (C.interFst x)) =
      D.sndToSum (T₁ (C.interSnd x)) := by
    apply D.sumSpaceEmbed_injective
    simpa [D] using h _ _ (by
      simpa only [interFst_apply, interSnd_apply] using
        (mem_lebesgue_inter_iff.1 x.property))
  obtain ⟨u, hu, hnorm⟩ :=
    exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le_of_mem_Ioo hθ hp f
  have hsum : ComplexMethodSpace.toSum u = C.fstToSum f₀ + C.sndToSum f₁ := by
    apply C.sumSpaceEmbed_injective
    exact hu.trans (lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff.2 hf).symm
  have hout : D.sumSpaceEmbed
      (ComplexMethodSpace.toSum (ComplexMethodSpace.map θ T₀ T₁ hD u)) =
        T₀ f₀ + T₁ f₁ := by
    rw [ComplexMethodSpace.toSum_map, hsum, map_add,
      C.sumLift_fstToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) hD,
      C.sumLift_sndToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) hD]
    simp [D]
  have hmap : ‖T₀ f₀ + T₁ f₁‖ = ‖ComplexMethodSpace.map θ T₀ T₁ hD u‖ := by
    rw [← hout, norm_refl_sumSpaceEmbed, ComplexMethodSpace.norm_refl]
  have hle := ComplexMethodSpace.norm_map_le T₀ T₁ hD h₀ h₁ u
  rw [hmap]
  obtain hu0 | hu0 := eq_or_ne u 0
  · -- then `f = 0`, so the right-hand side vanishes whatever the signs of `M₀`, `M₁`
    have hf0 : f = 0 := by
      apply L1AddLinfty.ofLp_injective (𝕜 := ℂ)
      rw [← hu, hu0]
      simp
    simp [hu0, hf0]
  -- as `u ≠ 0`, the endpoint bounds force the geometric factor to be nonnegative
  exact hle.trans (mul_le_mul_of_nonneg_left hnorm
    (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hle) (norm_pos_iff.2 hu0)))

variable (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)

/-- The Riesz–Thorin interpolant of compatible maps into one normed space. It sends every
decomposition `f = f₀ + f₁` to `T₀ f₀ + T₁ f₁`, including when `p = ∞`. -/
def rieszThorinToNormed : Lp E p μ →L[ℂ] F :=
  let C := lebesgue ℂ E μ p₀ p₁
  (C.sumLift T₀ T₁ (fun x ↦ h _ _ (by
    simpa only [interFst_apply, interSnd_apply] using
      (mem_lebesgue_inter_iff.1 x.property)))).comp
    (C.toSum (L1AddLinfty.ofLp : Lp E p μ →L[ℂ] L1AddLinfty ℂ E μ) 1 fun f ↦ by
      obtain ⟨u, hu, hun⟩ :=
        exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le_of_mem_Ioo hθ hp f
      exact ⟨ComplexMethodSpace.toSum u, hu,
        (ComplexMethodSpace.norm_toSum_le u).trans (by simpa using hun)⟩)

/-- The interpolant is the restriction of the sum of the endpoint maps. -/
theorem rieszThorinToNormed_apply_of_ae_eq_add {f : Lp E p μ} {f₀ : Lp E p₀ μ}
    {f₁ : Lp E p₁ μ} (hf : ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑f) :
    T₀.rieszThorinToNormed T₁ h hθ hp f = T₀ f₀ + T₁ f₁ := by
  let C := lebesgue ℂ E μ p₀ p₁
  have hsum (hT : ∀ g : Lp E p μ, ∃ u : C.SumSpace,
      C.sumSpaceEmbed u = L1AddLinfty.ofLp g ∧ ‖u‖ ≤ 1 * ‖g‖) :
      C.toSum (L1AddLinfty.ofLp : Lp E p μ →L[ℂ] L1AddLinfty ℂ E μ) 1 hT f =
      C.fstToSum f₀ + C.sndToSum f₁ := by
    apply C.sumSpaceEmbed_injective
    rw [sumSpaceEmbed_toSum]
    exact (lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff.2 hf).symm
  simp only [rieszThorinToNormed, comp_apply]
  rw [hsum]
  simp [C]

/-- The operator norm of the common-target interpolant is bounded by the geometric mean
of any two nonnegative endpoint bounds. -/
theorem norm_rieszThorinToNormed_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖) :
    ‖T₀.rieszThorinToNormed T₁ h hθ hp‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ := by
  apply opNorm_le_bound _ (by positivity)
  intro f
  obtain ⟨u, hu, -⟩ := exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le_of_mem_Ioo hθ hp f
  obtain ⟨f₀, f₁, hsum⟩ := (lebesgue ℂ E μ p₀ p₁).exists_fstToSum_add_sndToSum_eq
    (ComplexMethodSpace.toSum u)
  have hf : ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑f :=
    lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff.1 (hsum ▸ hu)
  rw [rieszThorinToNormed_apply_of_ae_eq_add T₀ T₁ h hθ hp hf]
  exact norm_add_le_rpow_mul_rpow_mul_norm T₀ T₁ h (Ioo_subset_Icc_self hθ) hp h₀ h₁ hf

/-- The norm of the interpolant is at most the geometric mean of the endpoint norms. -/
theorem norm_rieszThorinToNormed_le_opNorm :
    ‖T₀.rieszThorinToNormed T₁ h hθ hp‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  norm_rieszThorinToNormed_le T₀ T₁ h hθ hp (norm_nonneg _) (norm_nonneg _)
    T₀.le_opNorm T₁.le_opNorm

/-- Agreement with the sum of the endpoint maps on every decomposition uniquely determines
the interpolant, even at the infinite source exponent. -/
theorem eq_rieszThorinToNormed (T : Lp E p μ →L[ℂ] F)
    (hT : ∀ (f : Lp E p μ) (f₀ : Lp E p₀ μ) (f₁ : Lp E p₁ μ),
      ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑f → T f = T₀ f₀ + T₁ f₁) :
    T = T₀.rieszThorinToNormed T₁ h hθ hp := by
  ext f
  obtain ⟨u, hu, -⟩ := exists_sumSpaceEmbed_toSum_eq_ofLp_and_norm_le_of_mem_Ioo hθ hp f
  obtain ⟨f₀, f₁, hsum⟩ := (lebesgue ℂ E μ p₀ p₁).exists_fstToSum_add_sndToSum_eq
    (ComplexMethodSpace.toSum u)
  have hf : ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑f :=
    lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff.1 (hsum ▸ hu)
  rw [hT f f₀ f₁ hf, rieszThorinToNormed_apply_of_ae_eq_add T₀ T₁ h hθ hp hf]

variable {β Y : Type*} [MeasurableSpace β] {ν : Measure β}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

omit [Fact (1 ≤ p)] in
/-- **The infinite-output Riesz–Thorin bound on arbitrary measures.** If the two endpoint
maps take values in `L∞(ν; Y)` and agree on common inputs, their sum on any decomposition of
an `Lᵖ` input is almost everywhere bounded by the interpolated endpoint bound, for `0 ≤ θ ≤ 1`.
No σ-finiteness
or semifiniteness of `ν` is required. -/
theorem ae_norm_add_le_rpow_mul_rpow_mul_norm
    (S₀ : Lp E p₀ μ →L[ℂ] Lp Y ∞ ν) (S₁ : Lp E p₁ μ →L[ℂ] Lp Y ∞ ν)
    (hS : ∀ (f₀ : Lp E p₀ μ) (f₁ : Lp E p₁ μ),
      ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(S₀ f₀) =ᵐ[ν] ⇑(S₁ f₁))
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {M₀ M₁ : ℝ}
    (h₀ : ∀ f, ‖S₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖S₁ f‖ ≤ M₁ * ‖f‖)
    {f : Lp E p μ} {f₀ : Lp E p₀ μ} {f₁ : Lp E p₁ μ}
    (hf : ⇑f₀ + ⇑f₁ =ᵐ[μ] ⇑f) :
    ∀ᵐ y ∂ν, ‖S₀ f₀ y + S₁ f₁ y‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  have hb := norm_add_le_rpow_mul_rpow_mul_norm S₀ S₁
    (fun f₀ f₁ he ↦ Lp.ext (hS f₀ f₁ he)) hθ hp h₀ h₁ hf
  filter_upwards [Lp.ae_norm_le_norm_top (S₀ f₀ + S₁ f₁),
    Lp.coeFn_add (S₀ f₀) (S₁ f₁)] with y hy hadd
  exact (hadd ▸ hy).trans hb

end ContinuousLinearMap
