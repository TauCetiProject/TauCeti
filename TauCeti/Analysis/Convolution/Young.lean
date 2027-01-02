/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.MeasureTheory.Group.Convolution.Basic
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Young's inequality for convolution and averages of translates

This file proves five forms of Young's inequality, covering convolution on a group and averages of
translates along a map into a group.

## `L¹ ⋆ L² ⊆ L²` for the Lebesgue-integral convolution

Let `μ` be an s-finite left-invariant measure on a measurable additive group and let
`(f ⋆ₗ[μ] g) x = ∫⁻ y, f y * g (-y + x) ∂μ` be the convolution of extended nonnegative functions
(`MeasureTheory.lconvolution`). Young's inequality in the case `L¹ ⋆ L² ⊆ L²` reads

`∫⁻ (f ⋆ₗ[μ] g) ^ 2 ≤ (∫⁻ f) ^ 2 * ∫⁻ g ^ 2`

(`MeasureTheory.lintegral_lconvolution_sq_le`), the case `p = 2` of the next form. Pointwise, the
Cauchy–Schwarz inequality for the measure with density `f` gives

`(f ⋆ₗ[μ] g) x ^ 2 ≤ (∫⁻ f) * ∫⁻ y, f y * g (-y + x) ^ 2`

(`MeasureTheory.lconvolution_sq_le`). Being stated for extended nonnegative functions, neither
inequality needs any integrability hypothesis; both need `f` and `g` to be almost everywhere
measurable.

## `L¹ ⋆ Lᵖ ⊆ Lᵖ` for the Lebesgue-integral convolution on a group

Let `μ` be an s-finite left-invariant measure on a measurable group, not necessarily commutative,
let `ν` be an s-finite measure, and let `(f ⋆ₘₗ[ν] g) x = ∫⁻ y, f y * g (y⁻¹ * x) ∂ν`
(`MeasureTheory.mlconvolution`). For `1 ≤ p ≤ ∞` and almost everywhere measurable `f` and `g`,

`‖f ⋆ₘₗ[ν] g‖_{p, μ} ≤ (∫⁻ f ∂ν) ‖g‖_{p, μ}`

(`MeasureTheory.eLpNorm_mlconvolution_le_lintegral_mul`, with additive form
`MeasureTheory.eLpNorm_lconvolution_le_lintegral_mul`). It is the weighted form
`TauCeti.eLpNorm_lintegral_mul_le_of_eLpNorm_le` of Minkowski's integral inequality together with
the invariance `‖g (y⁻¹ * ·)‖_p = ‖g‖_p` of the `Lᵖ` norm under left translation. The same
argument gives the translate-average bound `AEMeasurable.eLpNorm_lintegral_mul_eNorm_comp_sub_le`
of the next section.

For the convolution `(f ⋆ₘ[ν] g) x = ∫ y, f y * g (y⁻¹ * x) ∂ν` of scalar functions
(`MeasureTheory.mconvolution`), with `f` and `g` almost everywhere strongly measurable, this
gives `‖f ⋆ₘ[ν] g‖_{p, μ} ≤ ‖f‖_{1, ν} ‖g‖_{p, μ}` (`MeasureTheory.eLpNorm_mconvolution_le`)
and `L¹ ⋆ Lᵖ ⊆ Lᵖ` (`MeasureTheory.Integrable.memLp_mconvolution`), as for the Bochner
convolution below. If `μ` is moreover invariant under inversion, Hölder's inequality gives the
pointwise bound `‖(f ⋆ₘ[μ] g) x‖ ≤ ‖f‖_p ‖g‖_q` for Hölder conjugate `p` and `q`
(`MeasureTheory.eNorm_mconvolution_le_eLpNorm_mul_eLpNorm`).

## Averages of translates along a map into a group

Let `μ` be an s-finite right-invariant measure on a measurable additive group `G`, let `ν` be an
s-finite measure on a measurable space `E`, and let `π : E → G` be almost everywhere measurable.
For `1 ≤ p ≤ ∞`, an almost everywhere measurable weight `w : E → ℝ≥0∞`, and an almost everywhere
strongly measurable `g : G → F`, the weighted form
`TauCeti.eLpNorm_lintegral_mul_le_of_eLpNorm_le` of Minkowski's integral inequality together with
right-translation invariance `‖g (· - π y)‖_p = ‖g‖_p` yields the lower-integral bound

`‖x ↦ ∫⁻ y, w y * ‖g (x - π y)‖ₑ ∂ν‖_p ≤ (∫⁻ y, w y ∂ν) ‖g‖_p`

(`AEMeasurable.eLpNorm_lintegral_mul_eNorm_comp_sub_le`). For an almost everywhere strongly
measurable kernel `k : E → 𝕜` acting on a real normed space `F` via a bounded scalar
multiplication, the Bochner average `x ↦ ∫ y, k y • g (x - π y) ∂ν` is almost everywhere strongly
measurable when `g` is (`MeasureTheory.AEStronglyMeasurable.integral_smul_comp_sub_comp`) and
satisfies

`‖x ↦ ∫ y, k y • g (x - π y) ∂ν‖_p ≤ (∫⁻ y, ‖k y‖ₑ ∂ν) ‖g‖_p`

(`MeasureTheory.AEStronglyMeasurable.eLpNorm_integral_smul_comp_sub_comp_le`). Taking `E = G`
and `π = id` recovers the `L¹ ⋆ Lᵖ` lower-integral bound
`MeasureTheory.eLpNorm_lintegral_convolution_le` below, while taking the covering map
`ℝ → AddCircle 1` applies to kernels on `ℝ` acting on periodic functions.

## `L¹ ⋆ Lᵖ ⊆ Lᵖ` for the Bochner convolution

Let `μ` be an s-finite right-invariant measure on a measurable additive group `G`, and let
`L : E →L[𝕜] E' →L[𝕜] F` be a continuous bilinear map. For `1 ≤ p ≤ ∞`, an integrable `f` and
`g ∈ Lᵖ(μ)`, the convolution `(f ⋆[L] g)(x) = ∫ L (f t) (g (x - t)) dμ(t)` satisfies

`‖f ⋆[L] g‖_p ≤ ‖L‖ ‖f‖₁ ‖g‖_p`.

The statement is in `ℝ≥0∞` (`MeasureTheory.eLpNorm_convolution_le`), so it needs no
integrability hypotheses: it is informative exactly when the right side is finite, and then
`f ⋆[L] g ∈ Lᵖ` (`MeasureTheory.Integrable.memLp_convolution`). It follows
from the pointwise bound `‖(f ⋆[L] g)(x)‖ₑ ≤ ‖L‖ₑ ∫⁻ t, ‖f t‖ₑ ‖g (x - t)‖ₑ ∂μ` and the bound
`‖x ↦ ∫⁻ t, ‖f t‖ₑ ‖g (x - t)‖ₑ ∂μ‖_p ≤ ‖f‖₁ ‖g‖_p` on this lower integral, which after
multiplication by `‖L‖ₑ` dominates `‖f ⋆[L] g‖ₑ`
(`MeasureTheory.eLpNorm_lintegral_convolution_le`). The latter is the case `E = G`, `π = id`,
`ν = μ` of `AEMeasurable.eLpNorm_lintegral_mul_eNorm_comp_sub_le` above.
When `f` is integrable and `g ∈ Lᵖ`, the unscaled lower integral therefore has finite `Lᵖ` norm, so
it is finite almost everywhere. At each such `x` the integrand `t ↦ L (f t) (g (x - t))` is
integrable, that is, almost everywhere strongly measurable with finite lower integral of its norm
(`MeasureTheory.Integrable.ae_convolution_exists_of_memLp`).

The kernel `f` and the bilinear map `L` are arbitrary, so the inequality applies to complex
kernels acting on vector-valued functions through `ContinuousLinearMap.lsmul`, as for the
kernel `𝓕⁻ σ` of a Fourier multiplier with Schwartz symbol `σ`.

## `Lᵖ ⋆ Lʳ ⊆ Lᵠ` on commutative groups

On a commutative group whose measure is also invariant under negation, the general form of
**Young's convolution inequality** holds: for `1 ≤ p, r ≤ ∞` and `1/p + 1/r = 1 + 1/q`,

`‖f ⋆ₗ[μ] g‖_q ≤ ‖f‖_p ‖g‖_r`

(`MeasureTheory.eLpNorm_lconvolution_le`). For `q < ∞` this is Young's inequality for the
integral operator with kernel `(x, y) ↦ g (x - y)`, whose rows and columns all have the same
`Lʳ` norm as `g` (`TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq`); for `q = ∞` it is
Hölder's inequality at each point.

The norm of a convolution of Bochner-integrable functions is bounded pointwise by the convolution
of their norms, so this inequality also bounds the `Lᵠ` norm of `f ⋆[L] g`
(`MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq`). For `f ∈ Lᵖ` and `g ∈ Lʳ` the integral
defining `f ⋆[L] g` therefore converges almost everywhere
(`MeasureTheory.MemLp.ae_convolutionExistsAt`), and `f ⋆[L] g ∈ Lᵠ`
(`MeasureTheory.MemLp.memLp_convolution`).

## Main declarations

* `MeasureTheory.lconvolution_sq_le`: pointwise Cauchy–Schwarz for `f ⋆ₗ[μ] g`.
* `MeasureTheory.lintegral_lconvolution_sq_le`: Young's inequality `L¹ ⋆ L² ⊆ L²`.
* `MeasureTheory.eLpNorm_mlconvolution_le_lintegral_mul`: Young's inequality `L¹ ⋆ Lᵖ ⊆ Lᵖ` for
  `f ⋆ₘₗ[ν] g` on a group, not necessarily commutative.
* `MeasureTheory.eLpNorm_mconvolution_le`, `MeasureTheory.Integrable.memLp_mconvolution`: the same
  for the convolution `f ⋆ₘ[ν] g` of scalar functions.
* `MeasureTheory.eNorm_mconvolution_le_eLpNorm_mul_eLpNorm`: the pointwise Young inequality
  `‖(f ⋆ₘ[μ] g) x‖ ≤ ‖f‖_p ‖g‖_q` for Hölder conjugate exponents.
* `MeasureTheory.lintegral_eNorm_comp_sub_smul_le`: `∫ ‖K (x - y) • f y‖ dy ≤ ‖K‖_p ‖f‖_q`, with
  the `Lᵖ` norm of `K` taken off a ball when `f` vanishes near `x`.
* `AEMeasurable.eLpNorm_lintegral_mul_eNorm_comp_sub_le`: weighted lower-integral Young inequality
  for averages of translates along an a.e. measurable map `π : E → G`.
* `MeasureTheory.AEStronglyMeasurable.integral_smul_comp_sub_comp`: averages of translates are a.e.
  strongly measurable.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_integral_smul_comp_sub_comp_le`: Young's `Lᵖ` bound
  for averages of translates, `1 ≤ p ≤ ∞`.
* `MeasureTheory.enorm_convolution_le_lintegral`: the pointwise bound for `f ⋆[L, μ] g`.
* `MeasureTheory.convolutionExistsAt_of_lintegral_lt_top`: the integrand of the convolution at
  `x` is integrable when `∫⁻ t, ‖f t‖ₑ ‖g (x - t)‖ₑ ∂μ` is finite.
* `MeasureTheory.eLpNorm_lintegral_convolution_le`: `‖x ↦ ∫⁻ t, ‖f t‖ₑ ‖g (x - t)‖ₑ ∂μ‖_p` is at
  most `‖f‖₁ ‖g‖_p`.
* `MeasureTheory.eLpNorm_convolution_le`: Young's inequality `‖f ⋆[L] g‖_p ≤ ‖L‖ ‖f‖₁ ‖g‖_p`.
* `MeasureTheory.Integrable.memLp_convolution`: `L¹ ⋆ Lᵖ ⊆ Lᵖ` along a continuous bilinear map.
* `MeasureTheory.Integrable.ae_convolution_exists_of_memLp`: for an integrable `f` and `g ∈ Lᵖ`,
  the integrand of the convolution is integrable at almost every point.
* `MeasureTheory.eLpNorm_lconvolution_le`: Young's inequality `Lᵖ ⋆ Lʳ ⊆ Lᵠ`.
* `MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq`: the same bound for the convolution
  `f ⋆[L, μ] g` of vector-valued functions along a continuous bilinear map `L`.
* `MeasureTheory.MemLp.memLp_convolution`: `Lᵖ ⋆ Lʳ ⊆ Lᵠ` along a continuous bilinear map.
* `MeasureTheory.MemLp.ae_convolutionExistsAt`: for `f ∈ Lᵖ` and `g ∈ Lʳ`, the integrand of the
  convolution is integrable at almost every point.
* `ENNReal.inv_one_add_inv_sub_inv_ne_top`: for `1 ≤ p` and `q < ∞`, the exponent of the next item
  is finite.
* `ENNReal.inv_one_add_inv_sub_inv_spec`: for `1 ≤ p ≤ q ≤ ∞`, the exponent
  `r = (1 + 1/q - 1/p)⁻¹` satisfies `1 ≤ r` and `1/r + 1/p = 1 + 1/q`, so Young's inequality maps
  `Lᵖ` to `Lᵠ`.

## References

* E. H. Lieb and M. Loss, *Analysis*, 2nd ed., Graduate Studies in Mathematics 14, AMS, 2001,
  Theorem 4.2.
* G. B. Folland, *Real Analysis: Modern Techniques and Their Applications*, 2nd ed.,
  Propositions 8.7 and 8.9.
-/

public section

open scoped ENNReal

namespace MeasureTheory

section MLConvolution

variable {G : Type*} {mG : MeasurableSpace G} [Group G] [MeasurableMul₂ G] [MeasurableInv G]
  {μ ν : Measure G} [SFinite μ] [SFinite ν] [μ.IsMulLeftInvariant] {f g : G → ℝ≥0∞}

/-- **Young's inequality `L¹ ⋆ Lᵖ ⊆ Lᵖ`** for the convolution of extended nonnegative functions
on a group: for `1 ≤ p ≤ ∞`, an s-finite measure `ν` and an s-finite left-invariant measure `μ`,
and almost everywhere measurable `f` and `g`, `‖f ⋆ₘₗ[ν] g‖_{p, μ} ≤ (∫⁻ f ∂ν) ‖g‖_{p, μ}`. The
group need not be commutative, and `μ` need not be right invariant. The argument is the one of
`MeasureTheory.eLpNorm_lintegral_convolution_le`. -/
@[to_additive eLpNorm_lconvolution_le_lintegral_mul /-- **Young's inequality `L¹ ⋆ Lᵖ ⊆ Lᵖ`**
for the convolution of extended nonnegative functions on an additive group: for `1 ≤ p ≤ ∞`, an
s-finite measure `ν` and an s-finite left-invariant measure `μ`, and almost everywhere measurable
`f` and `g`, `‖f ⋆ₗ[ν] g‖_{p, μ} ≤ (∫⁻ f ∂ν) ‖g‖_{p, μ}`. The group need not be commutative, and
`μ` need not be right invariant. -/]
theorem eLpNorm_mlconvolution_le_lintegral_mul (hf : AEMeasurable f ν) (hg : AEMeasurable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ⋆ₘₗ[ν] g) p μ ≤ (∫⁻ y, f y ∂ν) * eLpNorm g p μ := by
  have hconv : f ⋆ₘₗ[ν] g = fun x ↦ ∫⁻ y, f y * g (y⁻¹ * x) ∂ν := funext fun _ ↦ mlconvolution_def
  have htr (y : G) : MeasurePreserving (y⁻¹ * ·) μ μ := measurePreserving_mul_left μ y⁻¹
  rw [hconv]
  exact TauCeti.eLpNorm_lintegral_mul_le_of_eLpNorm_le (K := fun x y ↦ g (y⁻¹ * x)) hf
    (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_inv_mul_swap μ ν)) hp
    (.of_forall fun y ↦ (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable (htr y)).le)

end MLConvolution

section LConvolution

variable {G : Type*} {mG : MeasurableSpace G} [AddGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] {f g : G → ℝ≥0∞}

/-- **Pointwise Cauchy–Schwarz for a convolution.** Cauchy–Schwarz for the measure with density
`f` gives `(f ⋆ₗ[μ] g) x ^ 2 ≤ (∫⁻ f) * ∫⁻ y, f y * g (-y + x) ^ 2`. -/
theorem lconvolution_sq_le (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (x : G) :
    (f ⋆ₗ[μ] g) x ^ 2 ≤ (∫⁻ y, f y ∂μ) * ∫⁻ y, f y * g (-y + x) ^ 2 ∂μ := by
  rw [lconvolution_def]
  refine sq_lintegral_le hf (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  exact le_of_eq (by ring)

/-- **Young's inequality `L¹ ⋆ L² ⊆ L²`.** For extended nonnegative functions on a group with a
left-invariant measure, `∫⁻ (f ⋆ₗ[μ] g) ^ 2 ≤ (∫⁻ f) ^ 2 * ∫⁻ g ^ 2`. This is the case `p = 2`
of `MeasureTheory.eLpNorm_lconvolution_le_lintegral_mul`. -/
theorem lintegral_lconvolution_sq_le (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ x, (f ⋆ₗ[μ] g) x ^ 2 ∂μ ≤ (∫⁻ y, f y ∂μ) ^ 2 * ∫⁻ x, g x ^ 2 ∂μ := by
  have hsq {u : G → ℝ≥0∞} (hu : AEMeasurable u μ) : ∫⁻ x, u x ^ 2 ∂μ = eLpNorm u 2 μ ^ 2 := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hu.aestronglyMeasurable
    simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two, eNorm_eq_self] at h
    exact h.symm
  rw [hsq (aemeasurable_lconvolution hf hg), hsq hg, ← mul_pow]
  gcongr
  exact eLpNorm_lconvolution_le_lintegral_mul hf hg one_le_two

end LConvolution

section TranslateAverage

/-- **Weighted lower-integral Young inequality for averages of translates.** For s-finite measures
`μ` on `G` (right-invariant) and `ν` on `E`, an a.e. measurable weight `w : E → ℝ≥0∞`, an a.e.
measurable map `π : E → G`, an a.e. strongly measurable `g : G → F`, and `1 ≤ p ≤ ∞`,
`‖x ↦ ∫⁻ y, w y * ‖g (x - π y)‖ₑ ∂ν‖_p ≤ (∫⁻ y, w y ∂ν) * ‖g‖_p`. -/
theorem _root_.AEMeasurable.eLpNorm_lintegral_mul_eNorm_comp_sub_le {G E F : Type*}
    [AddGroup G] [MeasurableSpace G] [MeasurableSub₂ G] [MeasurableSpace E]
    [TopologicalSpace F] [ContinuousENorm F] {μ : Measure G} {ν : Measure E}
    [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant]
    {w : E → ℝ≥0∞} {π : E → G} {g : G → F}
    (hw : AEMeasurable w ν) (hπ : AEMeasurable π ν)
    (hg : AEStronglyMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ y, w y * ‖g (x - π y)‖ₑ ∂ν) p μ ≤
      (∫⁻ y, w y ∂ν) * eLpNorm g p μ := by
  have : MeasurableAdd G := TauCeti.measurableAdd_of_measurableSub
  have hg' : AEStronglyMeasurable (fun z : G × E ↦ g (z.1 - π z.2)) (μ.prod ν) :=
    (hg.comp_prod_sub hπ).prod_swap
  refine TauCeti.eLpNorm_lintegral_mul_le_of_eLpNorm_le hw hg'.eNorm hp (.of_forall fun y ↦ ?_)
  rw [eLpNorm_comp_sub_right (fun x ↦ ‖g x‖ₑ) (π y), eLpNorm_eNorm _ hg]

/-- For s-finite measures `μ` on `G` (right-invariant) and `ν` on `E`, a.e. strongly measurable
`k` on `(E, ν)` and `g` on `(G, μ)`, and an a.e. measurable `π : E → G`, the average of translates
`x ↦ ∫ y, k y • g (x - π y) ∂ν` is a.e. strongly measurable. -/
theorem AEStronglyMeasurable.integral_smul_comp_sub_comp {𝕜 G E F : Type*}
    [TopologicalSpace 𝕜] [AddGroup G] [MeasurableSpace G] [MeasurableSub₂ G]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [SMul 𝕜 F] [ContinuousSMul 𝕜 F]
    {μ : Measure G} {ν : Measure E} [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant]
    {k : E → 𝕜} {π : E → G} {g : G → F}
    (hk : AEStronglyMeasurable k ν) (hπ : AEMeasurable π ν)
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun x ↦ ∫ y, k y • g (x - π y) ∂ν) μ := by
  have : MeasurableAdd G := TauCeti.measurableAdd_of_measurableSub
  exact (hk.comp_snd.smul (hg.comp_prod_sub hπ).prod_swap).integral_prod_right'

/-- **Young's inequality for averages of translates.** For s-finite measures `μ` on `G`
(right-invariant) and `ν` on `E`, an a.e. strongly measurable kernel `k` on `(E, ν)` acting with a
bounded scalar multiplication, an a.e. measurable map `π : E → G`, and `1 ≤ p ≤ ∞`,
`‖x ↦ ∫ y, k y • g (x - π y) ∂ν‖_p ≤ (∫⁻ y, ‖k y‖ₑ ∂ν) * ‖g‖_p`. -/
theorem AEStronglyMeasurable.eLpNorm_integral_smul_comp_sub_comp_le {𝕜 G E F : Type*}
    [SeminormedAddGroup 𝕜] [AddGroup G] [MeasurableSpace G] [MeasurableSub₂ G]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [SMulZeroClass 𝕜 F]
    [IsBoundedSMul 𝕜 F] {μ : Measure G} {ν : Measure E} [SFinite μ] [SFinite ν]
    [μ.IsAddRightInvariant] {k : E → 𝕜} {π : E → G} {g : G → F}
    (hk : AEStronglyMeasurable k ν) (hπ : AEMeasurable π ν) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, k y • g (x - π y) ∂ν) p μ ≤
      (∫⁻ y, ‖k y‖ₑ ∂ν) * eLpNorm g p μ := by
  by_cases hg : AEStronglyMeasurable g μ
  · calc eLpNorm (fun x ↦ ∫ y, k y • g (x - π y) ∂ν) p μ
        ≤ eLpNorm (fun x ↦ ∫⁻ y, ‖k y‖ₑ * ‖g (x - π y)‖ₑ ∂ν) p μ :=
          eLpNorm_mono_eNorm (hk.integral_smul_comp_sub_comp hπ hg) fun x ↦ by
            simpa only [eNorm_eq_self] using
              (eNorm_integral_le_lintegral_eNorm (fun y ↦ k y • g (x - π y))).trans
                (lintegral_mono fun y ↦ eNorm_smul_le)
      _ ≤ (∫⁻ y, ‖k y‖ₑ ∂ν) * eLpNorm g p μ :=
          hk.eNorm.eLpNorm_lintegral_mul_eNorm_comp_sub_le hπ hg hp
  · rw [eLpNorm_of_not_aestronglyMeasurable hg]
    by_cases hk0 : ∫⁻ y, ‖k y‖ₑ ∂ν = 0
    · have hk_zero : ∀ᵐ y ∂ν, ‖k y‖ₑ = 0 := (lintegral_eq_zero_iff' hk.eNorm).1 hk0
      have hzero : (fun x ↦ ∫ y, k y • g (x - π y) ∂ν) = 0 := funext fun x ↦ by
        have hae : ∀ᵐ y ∂ν, k y • g (x - π y) = 0 := hk_zero.mono fun y hy ↦
          eNorm_eq_zero.1 <| le_antisymm
            (eNorm_smul_le.trans_eq (by rw [hy, zero_mul])) zero_le
        simp [integral_congr_ae hae]
      simp [hzero]
    · rw [ENNReal.mul_top hk0]
      exact le_top

end TranslateAverage

section Convolution

open Measure
open scoped Convolution

variable {𝕜 G E E' F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'}

omit [NormedSpace ℝ F] in
/-- The integrand `t ↦ L (f t) (g (x - t))` of the convolution at `x` has lower Lebesgue integral
of its norm at most `‖L‖ ∫ ‖f t‖ ‖g (x - t)‖ dμ(t)`. -/
theorem lintegral_enorm_convolution_integrand_le [Sub G] [MeasurableSpace G] (μ : Measure G)
    (x : G) :
    ∫⁻ t, ‖L (f t) (g (x - t))‖ₑ ∂μ ≤ ‖L‖ₑ * ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ := by
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  exact lintegral_mono fun _ ↦ (L.le_opENorm₂ _ _).trans_eq (mul_assoc _ _ _)

/-- The pointwise bound behind Young's inequality:
`‖(f ⋆[L] g)(x)‖ ≤ ‖L‖ ∫ ‖f t‖ ‖g (x - t)‖ dμ(t)`, in extended nonnegative form. -/
theorem enorm_convolution_le_lintegral [Sub G] [MeasurableSpace G] (μ : Measure G) (x : G) :
    ‖(f ⋆[L, μ] g) x‖ₑ ≤ ‖L‖ₑ * ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ :=
  (eNorm_integral_le_lintegral_eNorm _).trans <| lintegral_enorm_convolution_integrand_le L μ x

variable [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [IsAddRightInvariant μ]

omit [NormedSpace ℝ F] in
/-- The integrand `t ↦ L (f t) (g (x - t))` of the convolution at `x` is integrable, that is,
almost everywhere strongly measurable with finite lower integral of its norm, as soon as
`∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ` is finite. -/
theorem convolutionExistsAt_of_lintegral_lt_top (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {x : G} (h : ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ < ∞) :
    ConvolutionExistsAt f g x L μ :=
  ⟨hf.convolution_integrand_snd L hg x, (lintegral_enorm_convolution_integrand_le L μ x).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top h)⟩

/-- The `Lᵖ` bound behind Young's inequality for an integrable kernel: for `1 ≤ p ≤ ∞`, the
function `x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ`, which after multiplication by `‖L‖ₑ` dominates
the norm of the convolution `f ⋆[L, μ] g`, has `Lᵖ` norm at most `‖f‖₁ ‖g‖_p`. -/
theorem eLpNorm_lintegral_convolution_le (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ) p μ ≤ eLpNorm f 1 μ * eLpNorm g p μ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf]
  exact hf.eNorm.eLpNorm_lintegral_mul_eNorm_comp_sub_le aemeasurable_id hg hp

/-- **Young's inequality** for convolution with an integrable function: for `1 ≤ p ≤ ∞`,
`‖f ⋆[L] g‖_p ≤ ‖L‖ ‖f‖₁ ‖g‖_p`. -/
theorem eLpNorm_convolution_le (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ⋆[L, μ] g) p μ ≤ ‖L‖ₑ * eLpNorm f 1 μ * eLpNorm g p μ := by
  have hpt : ∀ x, ‖(f ⋆[L, μ] g) x‖ₑ ≤ ‖L‖ₑ * ‖∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ‖ₑ := fun x ↦ by
    rw [eNorm_eq_self]
    exact enorm_convolution_le_lintegral L μ x
  calc eLpNorm (f ⋆[L, μ] g) p μ
      ≤ ‖L‖ₑ * eLpNorm (fun x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ) p μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (hf.convolution L hg)
          (Filter.Eventually.of_forall hpt)
    _ ≤ ‖L‖ₑ * (eLpNorm f 1 μ * eLpNorm g p μ) := by
        gcongr
        exact eLpNorm_lintegral_convolution_le hf hg hp
    _ = ‖L‖ₑ * eLpNorm f 1 μ * eLpNorm g p μ := (mul_assoc _ _ _).symm

/-- **Young's inequality**, membership form: for `1 ≤ p ≤ ∞`, the convolution along a continuous
bilinear map `L` of an integrable `f` and `g ∈ Lᵖ` lies in `Lᵖ`. -/
theorem Integrable.memLp_convolution {p : ℝ≥0∞} (hf : Integrable f μ) (hg : MemLp g p μ)
    (hp : 1 ≤ p) : MemLp (f ⋆[L, μ] g) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 <|
    (eLpNorm_convolution_le L hf.aestronglyMeasurable hg.aestronglyMeasurable hp).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
        (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top) hg.eLpNorm_lt_top)

omit [NormedSpace ℝ F] in
/-- For an integrable `f` and `g ∈ Lᵖ` with `1 ≤ p ≤ ∞`, the integrand `t ↦ L (f t) (g (x - t))`
of the convolution is integrable at almost every `x`. -/
theorem Integrable.ae_convolution_exists_of_memLp {p : ℝ≥0∞} (hf : Integrable f μ)
    (hg : MemLp g p μ) (hp : 1 ≤ p) : ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L μ := by
  -- The lower integral `x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ` has finite `Lᵖ` norm, so it is finite
  -- almost everywhere.
  have hfin : eLpNorm (fun x ↦ ∫⁻ t, ‖f t‖ₑ * ‖g (x - t)‖ₑ ∂μ) p μ ≠ ∞ :=
    ((eLpNorm_lintegral_convolution_le hf.aestronglyMeasurable hg.aestronglyMeasurable
      hp).trans_lt (ENNReal.mul_lt_top (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top
        hg.eLpNorm_lt_top)).ne
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top (zero_lt_one.trans_le hp).ne' hfin]
    with x hx
  exact convolutionExistsAt_of_lintegral_lt_top L hf.aestronglyMeasurable
    hg.aestronglyMeasurable hx

end Convolution

section MConvolution

variable {G 𝕜 : Type*} {mG : MeasurableSpace G} [RCLike 𝕜] {f g : G → 𝕜}

/-- The norm of a convolution is bounded pointwise by the convolution
`MeasureTheory.mlconvolution` of the extended norms. -/
theorem eNorm_mconvolution_le_mlconvolution [Mul G] [Inv G] {μ : Measure G} (x : G) :
    ‖(f ⋆ₘ[μ] g) x‖ₑ ≤ ((fun y ↦ ‖f y‖ₑ) ⋆ₘₗ[μ] fun y ↦ ‖g y‖ₑ) x := by
  rw [mconvolution_def, mlconvolution_def]
  exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp)

variable [Group G] [MeasurableInv G] {μ ν : Measure G}

/-- **The pointwise Young inequality.** For a measure invariant under left translation and
inversion, Hölder conjugate exponents `p` and `q`, and almost everywhere strongly measurable `f`
and `g`, every value of a convolution satisfies `‖(f ⋆ₘ[μ] g) x‖ ≤ ‖f‖_p ‖g‖_q`. This is
Hölder's inequality, after observing that `y ↦ y⁻¹ * x` preserves `μ`, as in
`MeasureTheory.eNorm_convolution_le`. -/
theorem eNorm_mconvolution_le_eLpNorm_mul_eLpNorm [MeasurableMul G] [μ.IsMulLeftInvariant]
    [μ.IsInvInvariant] {p q : ℝ≥0∞} [p.HolderConjugate q] (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (x : G) :
    ‖(f ⋆ₘ[μ] g) x‖ₑ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  have hmp : MeasurePreserving (fun y : G ↦ y⁻¹ * x) μ μ :=
    Measure.measurePreserving_inv_mul_right μ x
  rw [mconvolution_def]
  calc ‖∫ y, f y * g (y⁻¹ * x) ∂μ‖ₑ ≤ ∫⁻ y, ‖f y * g (y⁻¹ * x)‖ₑ ∂μ :=
        eNorm_integral_le_lintegral_eNorm _
    _ ≤ eLpNorm (fun y ↦ f y * g (y⁻¹ * x)) 1 μ := lintegral_eNorm_le_eLpNorm_one
    _ ≤ ‖ContinuousLinearMap.mul 𝕜 𝕜‖ₑ * eLpNorm f p μ * eLpNorm (fun y ↦ g (y⁻¹ * x)) q μ :=
        eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm (ContinuousLinearMap.mul 𝕜 𝕜) hf
          (hg.comp_measurePreserving hmp)
    _ = eLpNorm f p μ * eLpNorm g q μ := by
        rw [ContinuousLinearMap.opENorm_mul, one_mul]
        exact congrArg _ (eLpNorm_comp_measurePreserving hg hmp)

variable [MeasurableMul₂ G] [SFinite μ] [SFinite ν] [μ.IsMulLeftInvariant]

/-- **Young's inequality `L¹ ⋆ Lᵖ ⊆ Lᵖ`**: for `1 ≤ p ≤ ∞`, an s-finite measure `ν`, an s-finite
left-invariant measure `μ`, and almost everywhere strongly measurable `f` and `g`,
`‖f ⋆ₘ[ν] g‖_{p, μ} ≤ ‖f‖_{1, ν} ‖g‖_{p, μ}`. The statement is in `ℝ≥0∞`, so it needs no
integrability hypotheses. It reduces to `MeasureTheory.eLpNorm_mlconvolution_le_lintegral_mul`,
as `MeasureTheory.eLpNorm_convolution_le` reduces to
`MeasureTheory.eLpNorm_lintegral_convolution_le`. -/
theorem eLpNorm_mconvolution_le (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (f ⋆ₘ[ν] g) p μ ≤ eLpNorm f 1 ν * eLpNorm g p μ := by
  calc eLpNorm (f ⋆ₘ[ν] g) p μ
      ≤ eLpNorm ((fun y ↦ ‖f y‖ₑ) ⋆ₘₗ[ν] fun y ↦ ‖g y‖ₑ) p μ :=
        eLpNorm_mono_eNorm (hf.mconvolution hg) fun x ↦
          (eNorm_mconvolution_le_mlconvolution x).trans_eq (eNorm_eq_self _).symm
    _ ≤ (∫⁻ y, ‖f y‖ₑ ∂ν) * eLpNorm (fun y ↦ ‖g y‖ₑ) p μ :=
        eLpNorm_mlconvolution_le_lintegral_mul hf.aemeasurable.eNorm hg.aemeasurable.eNorm hp
    _ = eLpNorm f 1 ν * eLpNorm g p μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm hf, eLpNorm_eNorm _ hg]

/-- **Young's inequality**, membership form: for `1 ≤ p ≤ ∞`, an s-finite measure `ν` and an
s-finite left-invariant measure `μ`, the convolution `f ⋆ₘ[ν] g` of a `ν`-integrable `f` with
`g ∈ Lᵖ(μ)` lies in `Lᵖ(μ)`. This is `MeasureTheory.Integrable.memLp_convolution` for this
convolution. -/
theorem Integrable.memLp_mconvolution {p : ℝ≥0∞} (hf : Integrable f ν) (hg : MemLp g p μ)
    (hp : 1 ≤ p) : MemLp (f ⋆ₘ[ν] g) p μ :=
  (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2 <|
    (eLpNorm_mconvolution_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp).trans_lt
      (ENNReal.mul_lt_top (memLp_one_iff_integrable.2 hf).eLpNorm_lt_top hg.eLpNorm_lt_top)

end MConvolution

section Localized

variable {G 𝕜 F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddLeftInvariant] [μ.IsNegInvariant] [NormedRing 𝕜] [NormedAddCommGroup F]
  [MulActionWithZero 𝕜 F] [IsBoundedSMul 𝕜 F]

/-- **Hölder's inequality away from the singularity of a kernel.** If `f` vanishes almost
everywhere off a set `s` whose points have distance more than `r` from `x`, then for Hölder
conjugate exponents `p` and `q`, `∫ ‖K (x - y) • f y‖ dy` is at most the `Lᵖ` norm of `K` off the
closed ball of radius `r` about the origin times the `L^q` norm of `f`. -/
theorem lintegral_eNorm_comp_sub_smul_le {K : G → 𝕜} (hK : AEStronglyMeasurable K μ) {f : G → F}
    {s : Set G} (hf : ∀ᵐ y ∂μ, y ∉ s → f y = 0) {x : G} {r : ℝ} (hr : ∀ y ∈ s, r < ‖x - y‖)
    {p q : ℝ≥0∞} [p.HolderConjugate q] :
    ∫⁻ y, ‖K (x - y) • f y‖ₑ ∂μ ≤ eLpNorm K p (μ.restrict {z | r < ‖z‖}) * eLpNorm f q μ := by
  have hS : MeasurableSet {z : G | r < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  have hx := Measure.measurePreserving_sub_left μ x
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
    ← eLpNorm_comp_measurePreserving (hK.indicator hS) hx]
  refine le_trans ?_ (eLpNorm_smul_le_mul_eLpNorm_of_pos (r := 1) one_pos)
  refine (lintegral_mono_ae ?_).trans lintegral_eNorm_le_eLpNorm_one
  filter_upwards [hf] with y hy
  by_cases h : y ∈ s
  · rw [Pi.smul_apply', Function.comp_apply, Set.indicator_of_mem (hr y h)]
  · simp [hy h]

end Localized

end MeasureTheory

namespace MeasureTheory

variable {G : Type*} {mG : MeasurableSpace G} [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f g : G → ℝ≥0∞}

/-- Young's inequality with `q = ∞`, which is Hölder's inequality at each point. -/
private theorem eLpNorm_lconvolution_top_le {p r : ℝ≥0∞} (hpr : p⁻¹ + r⁻¹ = 1)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    eLpNorm (f ⋆ₗ[μ] g) ∞ μ ≤ eLpNorm f p μ * eLpNorm g r μ := by
  have : ENNReal.HolderTriple p r 1 := ⟨by rw [hpr, inv_one]⟩
  rw [eLpNorm_exponent_top (aemeasurable_lconvolution hf hg).aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x ↦ ?_)
  have hgx : AEMeasurable (fun y ↦ g (-y + x)) μ := by
    simp_rw [neg_add_eq_sub]
    exact hg.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  calc ‖(f ⋆ₗ[μ] g) x‖ₑ = eLpNorm (fun y ↦ f y * g (-y + x)) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm (f := fun y ↦ f y * g (-y + x))
          (hf.mul hgx).aestronglyMeasurable]
        simp [lconvolution_def]
    _ ≤ 1 * eLpNorm f p μ * eLpNorm (fun y ↦ g (-y + x)) r μ :=
        eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm (· * ·) 1
          (fun hf hg ↦ (hf.aemeasurable.mul hg.aemeasurable).aestronglyMeasurable)
          hf.aestronglyMeasurable hgx.aestronglyMeasurable (Filter.Eventually.of_forall
            fun _ ↦ by simp)
    _ = eLpNorm f p μ * eLpNorm g r μ := by
        simp_rw [one_mul, neg_add_eq_sub]
        exact congrArg _ (eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
          (Measure.measurePreserving_sub_left μ x))

/-- Young's inequality with finite exponents, in terms of lower Lebesgue integrals: it is Young's
inequality for the integral operator with kernel `(x, y) ↦ g (x - y)`, whose rows and columns
are translates of `g` and of its reflection, so that all have the `Lʳ` norm of `g`. -/
private theorem lintegral_rpow_lconvolution_le {p q r : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, (f ⋆ₗ[μ] g) x ^ q ∂μ) ^ (1 / q) ≤
      (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * (∫⁻ x, g x ^ r ∂μ) ^ (1 / r) := by
  have hq0 : 0 < q := by linarith
  set N := ∫⁻ x, g x ^ r ∂μ
  have hk : AEMeasurable (Function.uncurry fun x y ↦ g (-y + x)) (μ.prod μ) := by
    have : (Function.uncurry fun x y ↦ g (-y + x)) = g ∘ fun z : G × G ↦ z.1 - z.2 := by
      ext z
      simp [Function.uncurry, neg_add_eq_sub]
    rw [this]
    exact hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)
  have hrow : ∀ x, ∫⁻ y, g (-y + x) ^ r ∂μ = N := fun x ↦ by
    simp_rw [neg_add_eq_sub]
    exact lintegral_sub_left_eq_self (fun z ↦ g z ^ r) x
  have hcol : ∀ y, ∫⁻ x, g (-y + x) ^ r ∂μ = N := fun y ↦
    lintegral_add_left_eq_self (fun z ↦ g z ^ r) (-y)
  have hyoung := TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq hk hf hp hpq hpqr
    (Filter.Eventually.of_forall fun x ↦ (hrow x).le)
    (Filter.Eventually.of_forall fun y ↦ (hcol y).le)
  calc (∫⁻ x, (f ⋆ₗ[μ] g) x ^ q ∂μ) ^ (1 / q)
      ≤ (N ^ (q * (1 - p⁻¹)) * N * (∫⁻ y, f y ^ p ∂μ) ^ (q / p)) ^ (1 / q) := by
        gcongr
        simpa only [lconvolution_def, mul_comm (f _)] using hyoung
    _ = (∫⁻ y, f y ^ p ∂μ) ^ (1 / p) * N ^ (1 / r) := by
        have ha : 0 ≤ q * (1 - p⁻¹) :=
          mul_nonneg hq0.le (sub_nonneg.2 (inv_le_one_of_one_le₀ hp))
        have hN : N ^ (q * (1 - p⁻¹)) * N = N ^ (q * (1 - p⁻¹) + 1) := by
          rw [ENNReal.rpow_add_of_nonneg _ _ ha zero_le_one, ENNReal.rpow_one]
        rw [hN, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_comm]
        have hr : r⁻¹ = 1 + q⁻¹ - p⁻¹ := by linarith
        congr 2
        · field_simp
        · rw [one_div r, hr]
          field_simp
          ring

/-- **Young's convolution inequality.** On a commutative group whose measure is invariant under
translation and negation, for `1 ≤ p, r ≤ ∞` and `1/p + 1/r = 1 + 1/q`, the convolution of
extended nonnegative functions satisfies `‖f ⋆ₗ[μ] g‖_q ≤ ‖f‖_p ‖g‖_r`. -/
theorem eLpNorm_lconvolution_le {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    eLpNorm (f ⋆ₗ[μ] g) q μ ≤ eLpNorm f p μ * eLpNorm g r μ := by
  have hp1 : p⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hp
  have hr1 : r⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hr
  rcases eq_or_ne q ∞ with rfl | hq
  · exact eLpNorm_lconvolution_top_le (by simpa using hpqr) hf hg
  have hq0 : q ≠ 0 := by
    rintro rfl
    have : p⁻¹ + r⁻¹ ≤ 2 := by simpa [one_add_one_eq_two] using add_le_add hp1 hr1
    simp [hpqr] at this
  -- All three exponents are finite: `q < ∞` forces `p⁻¹, r⁻¹ ≥ q⁻¹ > 0`.
  have hq1 : ¬ 1 + q⁻¹ ≤ 1 :=
    not_le.2 (ENNReal.lt_add_right ENNReal.one_ne_top (ENNReal.inv_ne_zero.2 hq))
  have hp_top : p ≠ ∞ := by
    rintro rfl
    exact hq1 (by simpa [← hpqr] using hr1)
  have hr_top : r ≠ ∞ := by
    rintro rfl
    exact hq1 (by simpa [← hpqr] using hp1)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp
  have hr' : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr
  have hpqr' : p.toReal⁻¹ + r.toReal⁻¹ = 1 + q.toReal⁻¹ := by
    have := congrArg ENNReal.toReal hpqr
    rwa [ENNReal.toReal_add (by simpa using hp0) (by simpa using hr0),
      ENNReal.toReal_add ENNReal.one_ne_top (by simpa using hq0), ENNReal.toReal_inv,
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one] at this
  have hpq' : p.toReal ≤ q.toReal := by
    have : q.toReal⁻¹ ≤ p.toReal⁻¹ := by linarith [inv_le_one_of_one_le₀ hr']
    exact (inv_le_inv₀ (ENNReal.toReal_pos hq0 hq) (by linarith)).1 this
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq
      (aemeasurable_lconvolution hf hg).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hg.aestronglyMeasurable]
  simp only [eNorm_eq_self]
  exact lintegral_rpow_lconvolution_le hp' hpq' hpqr' hf hg

open scoped Convolution in
/-- **Young's convolution inequality** for the convolution `f ⋆[L, μ] g` along a continuous
bilinear map `L`: for `1 ≤ p, r ≤ ∞` and `1/p + 1/r = 1 + 1/q`,
`‖f ⋆[L, μ] g‖_q ≤ ‖L‖ ‖f‖_p ‖g‖_r`. Where the integral defining the convolution does not
converge, its value is `0`, so no integrability hypothesis is needed. -/
theorem eLpNorm_convolution_le_of_inv_add_inv_eq {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] (L : E →L[𝕜] E' →L[𝕜] F)
    {f : G → E} {g : G → E'} {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f ⋆[L, μ] g) q μ ≤ ‖L‖ₑ * eLpNorm f p μ * eLpNorm g r μ := by
  have hpt : ∀ x, ‖(f ⋆[L, μ] g) x‖ₑ ≤
      ‖L‖ₑ * ‖((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) x‖ₑ := fun x ↦ by
    rw [eNorm_eq_self, lconvolution_def]
    simpa only [neg_add_eq_sub] using enorm_convolution_le_lintegral L μ x
  calc eLpNorm (f ⋆[L, μ] g) q μ
      ≤ ‖L‖ₑ * eLpNorm ((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) q μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' q (hf.convolution L hg)
          (Filter.Eventually.of_forall hpt)
    _ ≤ ‖L‖ₑ * (eLpNorm (fun t ↦ ‖f t‖ₑ) p μ * eLpNorm (fun t ↦ ‖g t‖ₑ) r μ) := by
        gcongr
        exact eLpNorm_lconvolution_le hp hr hpqr hf.eNorm hg.eNorm
    _ = ‖L‖ₑ * eLpNorm f p μ * eLpNorm g r μ := by
        rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg, mul_assoc]

section MemLp

open scoped Convolution

variable {𝕜 E E' F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (L : E →L[𝕜] E' →L[𝕜] F) {f : G → E} {g : G → E'} {p q r : ℝ≥0∞}

/-- **Young's convolution inequality**, membership form: for `1 ≤ p, r ≤ ∞` and
`1/p + 1/r = 1 + 1/q`, the convolution along a continuous bilinear map `L` of `f ∈ Lᵖ` and
`g ∈ Lʳ` lies in `Lᵠ`. -/
theorem MemLp.memLp_convolution [NormedSpace ℝ F] (hf : MemLp f p μ) (hg : MemLp g r μ)
    (hp : 1 ≤ p) (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) : MemLp (f ⋆[L, μ] g) q μ := by
  -- `q = 0` would force `p⁻¹ + r⁻¹ = ∞`, that is `p = 0` or `r = 0`.
  have hq : q ≠ 0 := by
    rintro rfl
    simp only [ENNReal.inv_zero, add_top, ENNReal.add_eq_top, ENNReal.inv_eq_top] at hpqr
    rcases hpqr with rfl | rfl <;> simp_all
  exact (memLp_iff_eLpNorm_of_ne_zero hq).2 <|
    (eLpNorm_convolution_le_of_inv_add_inv_eq L hp hr hpqr hf.aestronglyMeasurable
      hg.aestronglyMeasurable).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hf.eLpNorm_lt_top) hg.eLpNorm_lt_top)

/-- For `f ∈ Lᵖ` and `g ∈ Lʳ` with `1 ≤ p, r ≤ ∞` and `1/p + 1/r = 1 + 1/q`, the integrand
`t ↦ L (f t) (g (x - t))` of the convolution is integrable at almost every `x`. -/
theorem MemLp.ae_convolutionExistsAt (hf : MemLp f p μ) (hg : MemLp g r μ) (hp : 1 ≤ p)
    (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) : ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L μ := by
  have hq : q ≠ 0 := by
    rintro rfl
    have : p⁻¹ + r⁻¹ ≤ 1 + 1 := add_le_add (ENNReal.inv_le_one.2 hp) (ENNReal.inv_le_one.2 hr)
    simp [hpqr, one_add_one_eq_two] at this
  have hfin : eLpNorm ((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) q μ ≠ ∞ := by
    refine ((eLpNorm_lconvolution_le hp hr hpqr hf.aestronglyMeasurable.eNorm
      hg.aestronglyMeasurable.eNorm).trans_lt ?_).ne
    rw [eLpNorm_eNorm f hf.aestronglyMeasurable, eLpNorm_eNorm g hg.aestronglyMeasurable]
    exact ENNReal.mul_lt_top hf.eLpNorm_lt_top hg.eLpNorm_lt_top
  filter_upwards [TauCeti.ae_lt_top_of_eLpNorm_ne_top hq hfin] with x hx
  refine convolutionExistsAt_of_lintegral_lt_top L hf.aestronglyMeasurable
    hg.aestronglyMeasurable ?_
  simpa only [lconvolution_def, neg_add_eq_sub] using hx

end MemLp

end MeasureTheory

namespace ENNReal

/-- **The exponent of Young's inequality from `Lᵖ` to `Lᵠ`.** For `1 ≤ p ≤ q ≤ ∞`, the exponent
`r = (1 + 1/q - 1/p)⁻¹` satisfies `1 ≤ r` and `1/r + 1/p = 1 + 1/q`, so that convolution with an
`Lʳ` kernel maps `Lᵖ` to `Lᵠ`; in real terms, `1 - 1/r = 1/p - 1/q`. -/
theorem inv_one_add_inv_sub_inv_spec {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    1 ≤ (1 + q⁻¹ - p⁻¹)⁻¹ ∧ (1 + q⁻¹ - p⁻¹)⁻¹⁻¹ + p⁻¹ = 1 + q⁻¹ ∧
      1 - 1 / (1 + q⁻¹ - p⁻¹)⁻¹.toReal = 1 / p.toReal - 1 / q.toReal := by
  have hp1 : p⁻¹ ≤ 1 + q⁻¹ := (ENNReal.inv_le_one.2 hp).trans le_self_add
  have hq1 : q⁻¹ ≠ ∞ := inv_ne_top.2 (zero_lt_one.trans_le (hp.trans hpq)).ne'
  refine ⟨ENNReal.one_le_inv.2 (tsub_le_iff_right.2 ?_), ?_, ?_⟩
  · simpa [add_comm] using add_le_add_left (ENNReal.inv_le_inv.2 hpq) 1
  · rw [inv_inv, tsub_add_cancel_of_le hp1]
  · rw [one_div, ← toReal_inv, inv_inv, toReal_sub_of_le hp1 (add_ne_top.2 ⟨one_ne_top, hq1⟩),
      toReal_add one_ne_top hq1, toReal_inv, toReal_inv, toReal_one]
    ring

/-- For `1 ≤ p` and `q < ∞`, the exponent `r` of `ENNReal.inv_one_add_inv_sub_inv_spec`, given by
`1/r = 1 + 1/q - 1/p`, is finite. -/
theorem inv_one_add_inv_sub_inv_ne_top {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : q ≠ ∞) :
    (1 + q⁻¹ - p⁻¹)⁻¹ ≠ ∞ := by
  rw [inv_ne_top, ne_eq, tsub_eq_zero_iff_le, not_le]
  exact (ENNReal.inv_le_one.2 hp).trans_lt (lt_add_right one_ne_top (ENNReal.inv_ne_zero.2 hq))

end ENNReal
