/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Convolution.Young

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

* `ContinuousLinearMap.convolutionLpL`: convolution as a continuous bilinear map `Lʳ × Lᵖ → L^q`.
* `ContinuousLinearMap.coeFn_convolutionLpL`: it is represented by the pointwise convolution.
* `ContinuousLinearMap.norm_convolutionLpL_apply_apply_le`: Young's inequality
  `‖k ⋆[L] f‖_q ≤ ‖L‖ ‖k‖_r ‖f‖_p`.
* `MeasureTheory.MemLp.convolutionLpL`: convolution with a fixed operator-valued kernel in `Lʳ`,
  as an operator `Lᵖ → L^q`. Its norm, and the distance between two such operators, are bounded by
  `Lʳ` norms (`MeasureTheory.MemLp.norm_convolutionLpL_le`,
  `MeasureTheory.MemLp.norm_convolutionLpL_sub_le`).
* `MeasureTheory.Lp.convolutionL1Top`: convolution with an essentially bounded scalar kernel, as
  an operator `L¹ → L^∞` of norm at most the `L^∞` norm of the kernel
  (`MeasureTheory.Lp.norm_convolutionL1Top_le`).
-/

public section

open MeasureTheory
open scoped Convolution ENNReal

variable {𝕜 G X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (L : X →L[𝕜] Y →L[𝕜] Z)
  [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {p q r : ℝ≥0∞}

namespace ContinuousLinearMap

variable [NormedSpace ℝ Z] [Fact (1 ≤ r)] [Fact (1 ≤ p)]

/-- The class in `L^q` of the convolution of `k ∈ Lʳ` and `f ∈ Lᵖ`. -/
private noncomputable def convolutionToLp (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp X r μ)
    (f : Lp Y p μ) : Lp Z q μ :=
  ((Lp.memLp k).memLp_convolution L (Lp.memLp f) Fact.out Fact.out h).toLp _

private theorem convolutionToLp_add_left (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k₁ k₂ : Lp X r μ)
    (f : Lp Y p μ) :
    convolutionToLp L h (k₁ + k₂) f = convolutionToLp L h k₁ f + convolutionToLp L h k₂ f := by
  rw [convolutionToLp, convolutionToLp, convolutionToLp, ← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ ?_
  rw [convolution_congr _ (Lp.coeFn_add k₁ k₂) .rfl]
  filter_upwards [(Lp.memLp k₁).ae_convolutionExistsAt L (Lp.memLp f) Fact.out Fact.out h,
    (Lp.memLp k₂).ae_convolutionExistsAt L (Lp.memLp f) Fact.out Fact.out h] with x h₁ h₂
  exact h₁.add_distrib h₂

private theorem convolutionToLp_add_right (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp X r μ)
    (f₁ f₂ : Lp Y p μ) :
    convolutionToLp L h k (f₁ + f₂) = convolutionToLp L h k f₁ + convolutionToLp L h k f₂ := by
  rw [convolutionToLp, convolutionToLp, convolutionToLp, ← MemLp.toLp_add]
  refine MemLp.toLp_congr _ _ ?_
  rw [convolution_congr _ .rfl (Lp.coeFn_add f₁ f₂)]
  filter_upwards [(Lp.memLp k).ae_convolutionExistsAt L (Lp.memLp f₁) Fact.out Fact.out h,
    (Lp.memLp k).ae_convolutionExistsAt L (Lp.memLp f₂) Fact.out Fact.out h] with x h₁ h₂
  exact h₁.distrib_add h₂

private theorem norm_convolutionToLp_le (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp X r μ)
    (f : Lp Y p μ) : ‖convolutionToLp L h k f‖ ≤ ‖L‖ * ‖k‖ * ‖f‖ := by
  rw [convolutionToLp, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← toReal_eNorm L,
    ← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top (Lp.eLpNorm_ne_top k))
      (Lp.eLpNorm_ne_top f))
    (eLpNorm_convolution_le_of_inv_add_inv_eq L Fact.out Fact.out h
      (Lp.aestronglyMeasurable k) (Lp.aestronglyMeasurable f))

variable [SMulCommClass ℝ 𝕜 Z]

private theorem convolutionToLp_smul_left (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (c : 𝕜) (k : Lp X r μ)
    (f : Lp Y p μ) : convolutionToLp L h (c • k) f = c • convolutionToLp L h k f := by
  rw [convolutionToLp, convolutionToLp, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (.of_eq ?_)
  rw [convolution_congr _ (Lp.coeFn_smul c k) .rfl, smul_convolution]

private theorem convolutionToLp_smul_right (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (c : 𝕜) (k : Lp X r μ)
    (f : Lp Y p μ) : convolutionToLp L h k (c • f) = c • convolutionToLp L h k f := by
  rw [convolutionToLp, convolutionToLp, ← MemLp.toLp_const_smul]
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
    (LinearMap.mk₂ 𝕜 (convolutionToLp L h) (convolutionToLp_add_left L h)
      (convolutionToLp_smul_left L h) (convolutionToLp_add_right L h)
      (convolutionToLp_smul_right L h))
    ‖L‖ (norm_convolutionToLp_le L h)

/-- The convolution of the classes `k` and `f` is represented almost everywhere by
`x ↦ ∫ t, L (k t) (f (x - t)) ∂μ`. -/
theorem coeFn_convolutionLpL (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp X r μ) (f : Lp Y p μ) :
    L.convolutionLpL μ h k f =ᵐ[μ] (k : G → X) ⋆[L, μ] (f : G → Y) :=
  MemLp.coeFn_toLp ((Lp.memLp k).memLp_convolution L (Lp.memLp f) Fact.out Fact.out h)

/-- **Young's inequality**: `‖k ⋆[L] f‖_q ≤ ‖L‖ ‖k‖_r ‖f‖_p` for `1/r + 1/p = 1 + 1/q`. -/
theorem norm_convolutionLpL_apply_apply_le (h : r⁻¹ + p⁻¹ = 1 + q⁻¹) (k : Lp X r μ)
    (f : Lp Y p μ) : ‖L.convolutionLpL μ h k f‖ ≤ ‖L‖ * ‖k‖ * ‖f‖ :=
  norm_convolutionToLp_le L h k f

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

namespace MeasureTheory.Lp

variable [NormedSpace ℝ Y] [SMulCommClass ℝ 𝕜 Y]

variable (Y) in
/-- **Convolution with an essentially bounded scalar kernel** as an operator `L¹ → L^∞`. For
`k ∈ L^∞(μ; 𝕜)` it sends the class of `f` to the class of `x ↦ ∫ y, k (x - y) • f y ∂μ`
(`MeasureTheory.Lp.coeFn_convolutionL1Top`), and its norm is at most `‖k‖_∞`
(`MeasureTheory.Lp.norm_convolutionL1Top_le`). It is `ContinuousLinearMap.convolutionLpL` for
scalar multiplication and the exponents `r = ∞`, `p = 1`, `q = ∞`. -/
noncomputable def convolutionL1Top (k : Lp 𝕜 ∞ μ) : Lp Y 1 μ →L[𝕜] Lp Y ∞ μ :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜 (E := Y)).convolutionLpL μ
    (by simp : (∞⁻¹ + 1⁻¹ : ℝ≥0∞) = 1 + ∞⁻¹) k

/-- Convolution with an essentially bounded kernel `k`, represented by `g`, sends `f` to
`x ↦ ∫ y, g (x - y) • f y ∂μ` almost everywhere. -/
theorem coeFn_convolutionL1Top {k : Lp 𝕜 ∞ μ} {g : G → 𝕜} (hkg : k =ᵐ[μ] g) (f : Lp Y 1 μ) :
    convolutionL1Top Y k f =ᵐ[μ] fun x ↦ ∫ y, g (x - y) • f y ∂μ := by
  refine (ContinuousLinearMap.coeFn_convolutionLpL _ _ _ f).trans (.of_forall fun x ↦ ?_)
  rw [convolution_congr _ hkg .rfl, convolution_eq_swap]
  simp only [ContinuousLinearMap.lsmul_apply]

/-- **Young's inequality for `L¹ → L^∞`.** Convolution with an essentially bounded kernel `k` has
norm at most `‖k‖_∞`. -/
theorem norm_convolutionL1Top_le (k : Lp 𝕜 ∞ μ) : ‖convolutionL1Top Y k‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦
    (ContinuousLinearMap.norm_convolutionLpL_apply_apply_le _ _ _ f).trans <|
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (norm_nonneg _) ContinuousLinearMap.opNorm_lsmul_le) (norm_nonneg _)

end MeasureTheory.Lp
