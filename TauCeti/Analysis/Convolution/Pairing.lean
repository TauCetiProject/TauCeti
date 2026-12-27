/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Measure.Haar.Unimodular

/-!
# Pairing a convolution with a function in the dual Lebesgue space

For an integrable kernel `k`, a function `f ∈ Lᵖ` and a function `ψ` in the conjugate space `L^q`,
Fubini's theorem moves a bilinear pairing of `ψ` with the convolution `k ⋆ f` inside the
convolution:

`∫ B (ψ x) ((k ⋆[L] f) x) dx = ∫ (∫ B (ψ x) (L (k (x - y)) (f y)) dx) dy`.

The inner integral pairs `ψ` with the translate `x ↦ k (x - y)` of the kernel applied to the fixed
vector `f y`. So an identity that holds in the sense of distributions for every such translate, for
instance vanishing divergence, is inherited by `k ⋆ f`.

The exponents `p` and `q` may be `1` and `∞`. For scalar functions,
`MeasureTheory.integral_mul_convolution_eq_integral_mul_integral_left_comp_sub` is the version in
which compact supports replace the Lebesgue conditions.

## Main declarations

* `MeasureTheory.Integrable.integral_bilin_convolution_eq_integral_integral`: the Fubini identity.
* `MeasureTheory.Integrable.integral_bilin_convolution_eq_integral_integral_comp_sub`: the same
  identity with the kernel at the outer variable, pairing `ψ` with the translates of `f`.
-/

public section

open MeasureTheory Measure ContinuousLinearMap
open scoped Convolution ENNReal

variable {𝕜 G E E' F H K : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup G]
  [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
  [μ.IsAddLeftInvariant] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup H]
  [NormedSpace 𝕜 H] [NormedAddCommGroup K] [NormedSpace 𝕜 K]

namespace MeasureTheory.Integrable

variable {p q : ℝ≥0∞} [q.HolderConjugate p] {k : G → E} {f : G → E'} {ψ : G → H}

/-- The integrand of the pairing is integrable on the product. -/
private theorem integrable_bilin_convolution_integrand (hk : Integrable k μ) (hf : MemLp f p μ)
    (hψ : MemLp ψ q μ) (B : H →L[𝕜] F →L[𝕜] K) (L : E →L[𝕜] E' →L[𝕜] F) :
    Integrable (fun z : G × G ↦ B (ψ z.1) (L (k (z.1 - z.2)) (f z.2))) (μ.prod μ) := by
  have : μ.IsNegInvariant := isNegInvariant_of_isAddRightInvariant μ
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hm : AEStronglyMeasurable (fun z : G × G ↦ B (ψ z.1) (L (k (z.1 - z.2)) (f z.2)))
      (μ.prod μ) :=
    B.aestronglyMeasurable_comp₂ hψ.aestronglyMeasurable.comp_fst
      (hf.aestronglyMeasurable.convolution_integrand L.flip hk.aestronglyMeasurable)
  have hbound (x y : G) : ‖B (ψ x) (L (k (x - y)) (f y))‖ ≤
      ‖B‖ * ‖L‖ * ‖ψ x‖ * (‖k (x - y)‖ * ‖f y‖) :=
    calc ‖B (ψ x) (L (k (x - y)) (f y))‖
        ≤ ‖B‖ * ‖ψ x‖ * (‖L‖ * ‖k (x - y)‖ * ‖f y‖) :=
          B.le_of_opNorm₂_le_of_le le_rfl le_rfl (L.le_opNorm₂ _ _)
      _ = _ := by ring
  -- The convolution of `‖k‖` and `‖f‖` is in `Lᵖ`, so its product with `‖ψ‖` is integrable.
  have hN : MemLp ((fun x ↦ ‖k x‖) ⋆[mul ℝ ℝ, μ] fun x ↦ ‖f x‖) p μ :=
    hk.norm.memLp_convolution (mul ℝ ℝ) hf.norm hp
  have hψN := (hψ.norm.integrable_mul hN).const_mul (‖B‖ * ‖L‖)
  have hex := hk.norm.ae_convolution_exists_of_memLp (mul ℝ ℝ) hf.norm hp
  refine (integrable_prod_iff hm).2 ⟨?_, hψN.mono' hm.norm.integral_prod_right' ?_⟩
  · filter_upwards [hex, hm.prodMk_left] with x hx hmx
    exact (hx.integrable_swap.const_mul (‖B‖ * ‖L‖ * ‖ψ x‖)).mono' hmx (.of_forall (hbound x))
  · filter_upwards [hex] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Pi.mul_apply, ← mul_assoc,
      convolution_eq_swap, ← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (hx.integrable_swap.const_mul _) (.of_forall (hbound x))

/-- **Pairing a convolution with a function in the dual space.** For an integrable kernel `k`,
`f ∈ Lᵖ` and `ψ ∈ L^q` with conjugate exponents `1 ≤ p, q ≤ ∞`, Fubini's theorem gives
`∫ B (ψ x) ((k ⋆[L] f) x) dx = ∫ (∫ B (ψ x) (L (k (x - y)) (f y)) dx) dy`. -/
theorem integral_bilin_convolution_eq_integral_integral [NormedSpace ℝ F] [NormedSpace ℝ K]
    [CompleteSpace F] (hk : Integrable k μ) (hf : MemLp f p μ) (hψ : MemLp ψ q μ)
    (B : H →L[𝕜] F →L[𝕜] K) (L : E →L[𝕜] E' →L[𝕜] F) :
    ∫ x, B (ψ x) ((k ⋆[L, μ] f) x) ∂μ =
      ∫ y, ∫ x, B (ψ x) (L (k (x - y)) (f y)) ∂μ ∂μ := by
  by_cases hK : CompleteSpace K
  swap
  · simp [integral_of_not_completeSpace hK]
  have : μ.IsNegInvariant := isNegInvariant_of_isAddRightInvariant μ
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  rw [← integral_integral_swap (hk.integrable_bilin_convolution_integrand hf hψ B L)]
  refine integral_congr_ae ?_
  filter_upwards [hk.ae_convolution_exists_of_memLp L hf hp] with x hx
  -- The integral commutes with `B (ψ x)` viewed as a continuous real-linear map.
  rw [convolution_eq_swap]
  exact (((B (ψ x) : F →+ K).toRealLinearMap (B (ψ x)).continuous).integral_comp_comm
    hx.integrable_swap).symm

/-- The integrand of the pairing with the kernel at the outer variable is integrable on the
product. -/
private theorem integrable_bilin_convolution_integrand_comp_sub (hk : Integrable k μ)
    (hf : MemLp f p μ) (hψ : MemLp ψ q μ) (B : H →L[𝕜] F →L[𝕜] K) (L : E →L[𝕜] E' →L[𝕜] F) :
    Integrable (fun z : G × G ↦ B (ψ z.1) (L (k z.2) (f (z.1 - z.2)))) (μ.prod μ) := by
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  have hm : AEStronglyMeasurable (fun z : G × G ↦ B (ψ z.1) (L (k z.2) (f (z.1 - z.2))))
      (μ.prod μ) :=
    B.aestronglyMeasurable_comp₂ hψ.aestronglyMeasurable.comp_fst
      (hk.aestronglyMeasurable.convolution_integrand L hf.aestronglyMeasurable)
  have hbound (x y : G) : ‖B (ψ x) (L (k y) (f (x - y)))‖ ≤
      ‖B‖ * ‖L‖ * ‖ψ x‖ * (‖k y‖ * ‖f (x - y)‖) :=
    calc ‖B (ψ x) (L (k y) (f (x - y)))‖
        ≤ ‖B‖ * ‖ψ x‖ * (‖L‖ * ‖k y‖ * ‖f (x - y)‖) :=
          B.le_of_opNorm₂_le_of_le le_rfl le_rfl (L.le_opNorm₂ _ _)
      _ = _ := by ring
  -- The convolution of `‖k‖` and `‖f‖` is in `Lᵖ`, so its product with `‖ψ‖` is integrable.
  have hN : MemLp ((fun x ↦ ‖k x‖) ⋆[mul ℝ ℝ, μ] fun x ↦ ‖f x‖) p μ :=
    hk.norm.memLp_convolution (mul ℝ ℝ) hf.norm hp
  have hψN := (hψ.norm.integrable_mul hN).const_mul (‖B‖ * ‖L‖)
  have hex := hk.norm.ae_convolution_exists_of_memLp (mul ℝ ℝ) hf.norm hp
  refine (integrable_prod_iff hm).2 ⟨?_, hψN.mono' hm.norm.integral_prod_right' ?_⟩
  · filter_upwards [hex, hm.prodMk_left] with x hx hmx
    exact (hx.integrable.const_mul (‖B‖ * ‖L‖ * ‖ψ x‖)).mono' hmx (.of_forall (hbound x))
  · filter_upwards [hex] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), Pi.mul_apply, ← mul_assoc,
      convolution_def, ← integral_const_mul]
    exact integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
      (hx.integrable.const_mul _) (.of_forall (hbound x))

/-- **Pairing a convolution with a function in the dual space, by translates.** For an integrable
kernel `k`, `f ∈ Lᵖ` and `ψ ∈ L^q` with conjugate exponents `1 ≤ p, q ≤ ∞`, Fubini's theorem gives
`∫ B (ψ x) ((k ⋆[L] f) x) dx = ∫ (∫ B (ψ x) (L (k y) (f (x - y))) dx) dy`: the pairing with the
convolution averages, against `k`, the pairings of `ψ` with the translates of `f`. -/
theorem integral_bilin_convolution_eq_integral_integral_comp_sub [NormedSpace ℝ F]
    [NormedSpace ℝ K] [CompleteSpace F] (hk : Integrable k μ) (hf : MemLp f p μ)
    (hψ : MemLp ψ q μ) (B : H →L[𝕜] F →L[𝕜] K) (L : E →L[𝕜] E' →L[𝕜] F) :
    ∫ x, B (ψ x) ((k ⋆[L, μ] f) x) ∂μ =
      ∫ y, ∫ x, B (ψ x) (L (k y) (f (x - y))) ∂μ ∂μ := by
  by_cases hK : CompleteSpace K
  swap
  · simp [integral_of_not_completeSpace hK]
  have hp : 1 ≤ p := ENNReal.HolderConjugate.one_le p q
  rw [← integral_integral_swap (hk.integrable_bilin_convolution_integrand_comp_sub hf hψ B L)]
  refine integral_congr_ae ?_
  filter_upwards [hk.ae_convolution_exists_of_memLp L hf hp] with x hx
  -- The integral commutes with `B (ψ x)` viewed as a continuous real-linear map.
  rw [convolution_def]
  exact (((B (ψ x) : F →+ K).toRealLinearMap (B (ψ x)).continuous).integral_comp_comm
    hx.integrable).symm

end MeasureTheory.Integrable
