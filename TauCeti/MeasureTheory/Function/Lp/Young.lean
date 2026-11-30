/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Young's inequality as a continuous bilinear map

Let `μ` be an s-finite measure, invariant under translation and negation, on a measurable
commutative additive group `G`, such as an additive Haar measure on a finite-dimensional real
normed space. Let `1 ≤ r, p ≤ ∞` and `1/r + 1/p = 1 + 1/q`. For a continuous bilinear map
`L : X →L[𝕜] Y →L[𝕜] Z`, a kernel `k ∈ Lʳ(μ; X)` and `f ∈ Lᵖ(μ; Y)`, the integrand
`t ↦ L (k t) (f (x - t))` of the convolution is integrable for almost every `x`, and the
convolution lies in `L^q(μ; Z)`. This file bundles `(k, f) ↦ k ⋆[L] f` as a continuous bilinear
map `Lʳ × Lᵖ → L^q` with norm at most `‖L‖`.

For `r = 1` and scalar multiplication this is `MeasureTheory.Lp.addConvolutionL`, which needs less
invariance. Exponents `r > 1` give the off-diagonal smoothing operators `Lᵖ → L^q`, `p < q`, and
bilinearity makes such an operator depend continuously on its kernel in `Lʳ`.

## Main declarations

* `MeasureTheory.MemLp.ae_convolutionExistsAt`: the convolution of an `Lʳ` and an `Lᵖ` function
  exists almost everywhere.
* `ContinuousLinearMap.convolutionLpL`: convolution as a continuous bilinear map `Lʳ × Lᵖ → L^q`.
* `ContinuousLinearMap.coeFn_convolutionLpL`: it is represented by the pointwise convolution.
* `ContinuousLinearMap.norm_convolutionLpL_apply_apply_le`: Young's inequality
  `‖k ⋆[L] f‖_q ≤ ‖L‖ ‖k‖_r ‖f‖_p`.
* `MeasureTheory.MemLp.convolutionLpL`: convolution with a fixed operator-valued kernel in `Lʳ`,
  as an operator `Lᵖ → L^q`. Its norm, and the distance between two such operators, are bounded by
  `Lʳ` norms (`MeasureTheory.MemLp.norm_convolutionLpL_le`,
  `MeasureTheory.MemLp.norm_convolutionLpL_sub_le`).
-/

public section

open MeasureTheory
open scoped Convolution ENNReal

variable {𝕜 G X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (L : X →L[𝕜] Y →L[𝕜] Z)
  [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {p q r : ℝ≥0∞}

/-- For `k ∈ Lʳ` and `f ∈ Lᵖ` with `1 ≤ r, p ≤ ∞` and `1/r + 1/p = 1 + 1/q`, the integrand
`t ↦ L (k t) (f (x - t))` of the convolution is integrable at almost every `x`. -/
theorem MeasureTheory.MemLp.ae_convolutionExistsAt {k : G → X} {f : G → Y} (hk : MemLp k r μ)
    (hf : MemLp f p μ) (hr : 1 ≤ r) (hp : 1 ≤ p) (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) :
    ∀ᵐ x ∂μ, ConvolutionExistsAt k f x L μ := by
  have hq : q ≠ 0 := by
    rintro rfl
    have : r⁻¹ + p⁻¹ ≤ 1 + 1 := add_le_add (ENNReal.inv_le_one.2 hr) (ENNReal.inv_le_one.2 hp)
    simp [h, one_add_one_eq_two] at this
  have hfin : eLpNorm ((fun t ↦ ‖k t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖f t‖ₑ) q μ ≠ ∞ := by
    refine ((eLpNorm_lconvolution_le hr hp h hk.aestronglyMeasurable.eNorm
      hf.aestronglyMeasurable.eNorm).trans_lt ?_).ne
    rw [eLpNorm_eNorm k hk.aestronglyMeasurable, eLpNorm_eNorm f hf.aestronglyMeasurable]
    exact ENNReal.mul_lt_top hk.eLpNorm_lt_top hf.eLpNorm_lt_top
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top hq hfin] with x hx
  refine convolutionExistsAt_of_lintegral_lt_top L hk.aestronglyMeasurable
    hf.aestronglyMeasurable ?_
  simpa only [lconvolution_def, neg_add_eq_sub] using hx

namespace ContinuousLinearMap

variable [NormedSpace ℝ Z]

private theorem memLp_convolution (hr : 1 ≤ r) (hp : 1 ≤ p) (h : r⁻¹ + p⁻¹ = 1 + q⁻¹)
    (k : Lp X r μ) (f : Lp Y p μ) : MemLp (k ⋆[L, μ] f) q μ :=
  (eLpNorm_convolution_le_of_inv_add_inv_eq L hr hp h (Lp.aestronglyMeasurable k)
    (Lp.aestronglyMeasurable f)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top (Lp.eLpNorm_lt_top k))
      (Lp.eLpNorm_lt_top f))

variable [Fact (1 ≤ r)] [Fact (1 ≤ p)]

private theorem toLp_convolution_add_left (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k₁ k₂ : Lp X r μ)
    (f : Lp Y p μ) :
    (memLp_convolution L Fact.out Fact.out h (k₁ + k₂) f).toLp _ =
      (memLp_convolution L Fact.out Fact.out h k₁ f).toLp _ +
        (memLp_convolution L Fact.out Fact.out h k₂ f).toLp _ := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ ?_
  rw [convolution_congr _ (Lp.coeFn_add k₁ k₂) .rfl]
  filter_upwards [(Lp.memLp k₁).ae_convolutionExistsAt L (Lp.memLp f) Fact.out Fact.out h,
    (Lp.memLp k₂).ae_convolutionExistsAt L (Lp.memLp f) Fact.out Fact.out h] with x h₁ h₂
  exact h₁.add_distrib h₂

private theorem toLp_convolution_add_right (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp X r μ)
    (f₁ f₂ : Lp Y p μ) :
    (memLp_convolution L Fact.out Fact.out h k (f₁ + f₂)).toLp _ =
      (memLp_convolution L Fact.out Fact.out h k f₁).toLp _ +
        (memLp_convolution L Fact.out Fact.out h k f₂).toLp _ := by
  rw [← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ ?_
  rw [convolution_congr _ .rfl (Lp.coeFn_add f₁ f₂)]
  filter_upwards [(Lp.memLp k).ae_convolutionExistsAt L (Lp.memLp f₁) Fact.out Fact.out h,
    (Lp.memLp k).ae_convolutionExistsAt L (Lp.memLp f₂) Fact.out Fact.out h] with x h₁ h₂
  exact h₁.distrib_add h₂

private theorem norm_toLp_convolution_le (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp X r μ)
    (f : Lp Y p μ) :
    ‖(memLp_convolution L Fact.out Fact.out h k f).toLp _‖ ≤ ‖L‖ * ‖k‖ * ‖f‖ := by
  rw [Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← toReal_eNorm L, ← ENNReal.toReal_mul,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top k))
      (Lp.eLpNorm_ne_top f))
    (eLpNorm_convolution_le_of_inv_add_inv_eq L Fact.out Fact.out h
      (Lp.aestronglyMeasurable k) (Lp.aestronglyMeasurable f))

variable [SMulCommClass ℝ 𝕜 Z]

private theorem toLp_convolution_smul_left (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (c : 𝕜) (k : Lp X r μ)
    (f : Lp Y p μ) :
    (memLp_convolution L Fact.out Fact.out h (c • k) f).toLp _ =
      c • (memLp_convolution L Fact.out Fact.out h k f).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (.of_eq ?_)
  rw [convolution_congr _ (Lp.coeFn_smul c k) .rfl, smul_convolution]

private theorem toLp_convolution_smul_right (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (c : 𝕜) (k : Lp X r μ)
    (f : Lp Y p μ) :
    (memLp_convolution L Fact.out Fact.out h k (c • f)).toLp _ =
      c • (memLp_convolution L Fact.out Fact.out h k f).toLp _ := by
  rw [← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (.of_eq ?_)
  rw [convolution_congr _ .rfl (Lp.coeFn_smul c f), convolution_smul]

variable [Fact (1 ≤ q)]

variable (μ) in
/-- **Convolution along a bilinear map as a continuous bilinear map `Lʳ × Lᵖ → L^q`**, for
`1/r + 1/p = 1 + 1/q`. It sends the classes of `k` and `f` to the class of
`x ↦ ∫ t, L (k t) (f (x - t)) ∂μ` (`ContinuousLinearMap.coeFn_convolutionLpL`). As for the Bochner
integral, the convolution vanishes unless `Z` is complete. -/
noncomputable def convolutionLpL (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) :
    Lp X r μ →L[𝕜] Lp Y p μ →L[𝕜] Lp Z q μ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ 𝕜 (fun k f ↦ (memLp_convolution L Fact.out Fact.out h k f).toLp _)
      (toLp_convolution_add_left L h) (toLp_convolution_smul_left L h)
      (toLp_convolution_add_right L h) (toLp_convolution_smul_right L h))
    ‖L‖ (norm_toLp_convolution_le L h)

/-- The convolution of the classes `k` and `f` is represented almost everywhere by
`x ↦ ∫ t, L (k t) (f (x - t)) ∂μ`. -/
theorem coeFn_convolutionLpL (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp X r μ) (f : Lp Y p μ) :
    L.convolutionLpL μ h k f =ᵐ[μ] (k : G → X) ⋆[L, μ] (f : G → Y) :=
  MemLp.coeFn_toLp (memLp_convolution L Fact.out Fact.out h k f)

/-- **Young's inequality**: `‖k ⋆[L] f‖_q ≤ ‖L‖ ‖k‖_r ‖f‖_p` for `1/r + 1/p = 1 + 1/q`. -/
theorem norm_convolutionLpL_apply_apply_le (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp X r μ)
    (f : Lp Y p μ) : ‖L.convolutionLpL μ h k f‖ ≤ ‖L‖ * ‖k‖ * ‖f‖ :=
  norm_toLp_convolution_le L h k f

end ContinuousLinearMap

namespace MeasureTheory.MemLp

variable [NormedSpace ℝ Z] [SMulCommClass ℝ 𝕜 Z] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {k k' : G → Y →L[𝕜] Z}

/-- **Convolution with an operator-valued kernel.** For `k ∈ Lʳ` with values in `Y →L[𝕜] Z` and
`1/r + 1/p = 1 + 1/q`, this is the operator `Lᵖ → L^q` that sends the class of `f` to the class of
`x ↦ ∫ t, k t (f (x - t)) ∂μ` (`MeasureTheory.MemLp.coeFn_convolutionLpL`). -/
noncomputable def convolutionLpL (hk : MemLp k r μ) (hr : 1 ≤ r) (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) :
    Lp Y p μ →L[𝕜] Lp Z q μ :=
  have : Fact (1 ≤ r) := ⟨hr⟩
  (ContinuousLinearMap.id 𝕜 (Y →L[𝕜] Z)).convolutionLpL μ h (hk.toLp k)

/-- Convolution with an operator-valued kernel is represented almost everywhere by the pointwise
convolution. -/
theorem coeFn_convolutionLpL (hk : MemLp k r μ) (hr : 1 ≤ r) (h : r⁻¹ + p⁻¹ = 1 + q⁻¹)
    (f : Lp Y p μ) :
    hk.convolutionLpL hr h f =ᵐ[μ] k ⋆[.id 𝕜 (Y →L[𝕜] Z), μ] (f : G → Y) := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  rw [← convolution_congr _ hk.coeFn_toLp .rfl]
  exact ContinuousLinearMap.coeFn_convolutionLpL _ h _ f

/-- **Young's inequality for the difference of two operators.** The distance between the
convolution operators of two kernels is at most the `Lʳ` distance of the kernels. -/
theorem norm_convolutionLpL_sub_le (hk : MemLp k r μ) (hk' : MemLp k' r μ) (hr : 1 ≤ r)
    (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) :
    ‖hk.convolutionLpL hr h - hk'.convolutionLpL hr h‖ ≤ (eLpNorm (k - k') r μ).toReal := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  rw [convolutionLpL, convolutionLpL, ← map_sub, ← toLp_sub]
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦
    (ContinuousLinearMap.norm_convolutionLpL_apply_apply_le _ h _ f).trans ?_
  rw [Lp.norm_toLp]
  gcongr
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg ContinuousLinearMap.norm_id_le

/-- **Young's inequality.** The norm of convolution with an operator-valued kernel, as an operator
`Lᵖ → L^q`, is at most the `Lʳ` norm of the kernel. -/
theorem norm_convolutionLpL_le (hk : MemLp k r μ) (hr : 1 ≤ r) (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) :
    ‖hk.convolutionLpL hr h‖ ≤ (eLpNorm k r μ).toReal := by
  have : Fact (1 ≤ r) := ⟨hr⟩
  refine ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg fun f ↦
    (ContinuousLinearMap.norm_convolutionLpL_apply_apply_le _ h _ f).trans ?_
  rw [Lp.norm_toLp]
  gcongr
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg ContinuousLinearMap.norm_id_le

end MeasureTheory.MemLp
