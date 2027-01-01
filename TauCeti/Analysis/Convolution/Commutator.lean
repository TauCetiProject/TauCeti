/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.MeasureTheory.Function.AEStronglyMeasurable
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Commutators of convolution operators with Lipschitz functions

Let `κ` be a scalar kernel on a seminormed additive group `G` and let `f` be a Lipschitz function
with constant `K`. The commutator of the convolution operator `g ↦ κ ⋆ g` with multiplication by
`f` is

`[κ ⋆ ·, f] g x = (κ ⋆ (f • g)) x - f x • (κ ⋆ g) x = ∫ (f (x - t) - f x) • κ t • g (x - t) dt`

(`MeasureTheory.convolution_smul_sub_smul_convolution`, at every point where both convolutions
exist). In the integrand on the right the factor `f (x - t) - f x` has size at most `K ‖t‖`, so the
commutator is dominated by `K` times the convolution of `‖g‖` with the first moment `‖t‖ ‖κ t‖` of
the kernel. Minkowski's integral inequality then gives, for `1 ≤ p ≤ ∞`,

`‖[κ ⋆ ·, f] g‖_p ≤ K (∫ ‖t‖ ‖κ t‖ dt) ‖g‖_p`

(`MeasureTheory.eLpNorm_integral_sub_smul_smul_le`). When `κ` is concentrated at scale `ε`, its
first moment is of order `ε` times its `L¹` norm, which bounds `κ ⋆ ·` on `Lᵖ`. So the
commutator gains a factor `ε` over that bound: a derivative, for a frequency localization at
frequencies of size `ε⁻¹`. The estimate involves only the Lipschitz constant `K` of `f`, not the
size of `f`. This is the basic commutator estimate of Littlewood–Paley theory, used for paraproducts
and for transport equations.

The estimate is stated for the integral on the right, which is defined for every `x` and needs no
integrability or boundedness hypothesis on `f` or `g`: a Lipschitz function need not be bounded,
and then `f • g` need not be in any `Lᵖ`.

The same estimates hold, with the same constant, when `f` is replaced by a `K`-Lipschitz field
`a : G → (F →L[𝕜] F')` of operators acting on `g`
(`MeasureTheory.eNorm_integral_sub_apply_smul_le`,
`MeasureTheory.eLpNorm_integral_sub_apply_smul_le`); the scalar statements are the case
`a = f • 1`. This is the form needed for Friedrichs' lemma on mollifiers and first-order systems
`a ∂ᵥ`.

The kernel need not live on the group `G` on which the functions live. For a kernel `κ` on a measure
space `(E, ν)` and an almost everywhere measurable map `π : E → G`, the operator
`g ↦ ∫ κ y • g (· - π y) dν(y)` averages translates of `g`, and its commutator with `a` is bounded
on `Lᵖ(G)` by `∫ ω y ‖κ y‖ dν(y)` as soon as `‖a (x - π y) - a x‖ ≤ ω y` for all `x` and `y`
(`MeasureTheory.eLpNorm_integral_sub_comp_apply_smul_le`). The estimates above are the case `π = id`
and `ω t = K ‖t‖`. The projection `π` of `ℝᵈ` onto the torus gives the estimate for periodic Fourier
multipliers with symbols on `ℝᵈ`.

## Main declarations

* `MeasureTheory.convolution_smul_sub_smul_convolution`: the commutator as a single integral.
* `MeasureTheory.eNorm_integral_sub_smul_smul_le`: the pointwise bound by the convolution of `‖g‖`
  with the first moment of the kernel.
* `MeasureTheory.eLpNorm_integral_sub_smul_smul_le`: the `Lᵖ` bound.
* `MeasureTheory.eNorm_integral_sub_apply_smul_le`,
  `MeasureTheory.eLpNorm_integral_sub_apply_smul_le`: the same bounds for a Lipschitz field of
  operators.
* `MeasureTheory.Integrable.smul_comp_sub_comp`: averages of translates `∫ κ y • g (x - π y) dν(y)`
  have an integrable integrand on `G × E`.
* `MeasureTheory.AEStronglyMeasurable.integral_smul_comp_sub_comp`: averages of translates are a.e.
  strongly measurable.
* `MeasureTheory.AEStronglyMeasurable.eLpNorm_integral_smul_comp_sub_comp_le`: Young's `Lᵖ` bound
  for averages of translates, `1 ≤ p ≤ ∞`.
* `MeasureTheory.eNorm_integral_sub_comp_apply_smul_le`,
  `MeasureTheory.eLpNorm_integral_sub_comp_apply_smul_le`: the bounds for a kernel on `E` acting on
  functions on `G` through a map `π : E → G`.

## References

* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Grundlehren der mathematischen Wissenschaften 343, Springer, 2011, Lemma 2.97.
-/

public section

open ContinuousLinearMap TauCeti
open scoped ENNReal NNReal Convolution

namespace MeasureTheory

section TranslateAverage

private theorem eLpNorm_lintegral_mul_eNorm_comp_sub_le {G E F : Type*}
    [AddGroup G] [MeasurableSpace G] [MeasurableSub₂ G] [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure G} {ν : Measure E}
    [SFinite μ] [SFinite ν] [μ.IsAddRightInvariant]
    {w : E → ℝ≥0∞} {π : E → G} {g : G → F}
    (hw : AEMeasurable w ν) (hπ : AEMeasurable π ν)
    (hg : AEStronglyMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫⁻ y, w y * ‖g (x - π y)‖ₑ ∂ν) p μ ≤
      (∫⁻ y, w y ∂ν) * eLpNorm g p μ := by
  have : MeasurableAdd G := TauCeti.measurableAdd_of_measurableSub
  have hg' : AEStronglyMeasurable (fun z : G × E ↦ g (z.1 - π z.2)) (μ.prod ν) :=
    (hg.comp_prod_sub hπ).prod_swap
  refine eLpNorm_lintegral_mul_le_of_eLpNorm_le hw hg'.eNorm hp (.of_forall fun y ↦ ?_)
  rw [eLpNorm_comp_sub_right (fun x ↦ ‖g x‖ₑ) (π y), eLpNorm_eNorm _ hg]

/-- For a.e. strongly measurable `k` on `(E, ν)` and `g` on `(G, μ)`, an a.e. measurable
`π : E → G`, and a right-invariant measure `μ`, the average of translates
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

/-- **Young's inequality for averages of translates.** For a kernel `k` on `(E, ν)` acting with a
bounded scalar multiplication, an a.e. measurable map `π : E → G`, a right-invariant measure `μ` on
`G`, and `1 ≤ p ≤ ∞`, `‖x ↦ ∫ y, k y • g (x - π y) ∂ν‖_p ≤ (∫⁻ y, ‖k y‖ₑ ∂ν) * ‖g‖_p`. -/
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
          eLpNorm_lintegral_mul_eNorm_comp_sub_le hk.eNorm hπ hg hp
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

variable {𝕜 G F : Type*} [NontriviallyNormedField 𝕜] [MeasurableSpace G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  {μ : Measure G} {κ f : G → 𝕜} {g : G → F} {K : ℝ≥0}

/-- **The commutator of a convolution with a multiplication is a single integral.** At a point
where both convolutions exist,
`(κ ⋆ (f • g)) x - f x • (κ ⋆ g) x = ∫ (f (x - t) - f x) • κ t • g (x - t) dt`. -/
theorem convolution_smul_sub_smul_convolution [Sub G] [SMulCommClass ℝ 𝕜 F] {x : G}
    (hfg : ConvolutionExistsAt κ (fun y ↦ f y • g y) x (lsmul 𝕜 𝕜) μ)
    (hg : ConvolutionExistsAt κ g x (lsmul 𝕜 𝕜) μ) :
    (κ ⋆[lsmul 𝕜 𝕜, μ] fun y ↦ f y • g y) x - f x • (κ ⋆[lsmul 𝕜 𝕜, μ] g) x =
      ∫ t, (f (x - t) - f x) • κ t • g (x - t) ∂μ := by
  have hg' : Integrable (fun t ↦ f x • lsmul 𝕜 𝕜 (κ t) (g (x - t))) μ := hg.integrable.smul (f x)
  rw [convolution_def, convolution_def, ← integral_smul, ← integral_sub hfg.integrable hg']
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [lsmul_apply, sub_smul, smul_comm (κ t) (f _)]

/-! ### Kernels acting through a map into the group -/

section Map

variable {E F' : Type*} [MeasurableSpace E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [NormedSpace 𝕜 F'] {ν : Measure E} {k : E → 𝕜} {π : E → G} {ω : E → ℝ≥0∞} {a : G → F →L[𝕜] F'}

omit [NormedSpace ℝ F] in
/-- For integrable `k` on `E` and `g` on `G`, and an a.e. measurable `π : E → G`, the integrand
`(x, y) ↦ k y • g (x - π y)` of the averages of translates of `g` is integrable on `G × E`. -/
theorem Integrable.smul_comp_sub_comp [AddGroup G] [MeasurableSub₂ G] [SFinite μ] [SFinite ν]
    [μ.IsAddRightInvariant] (hk : Integrable k ν) (hπ : AEMeasurable π ν) (hg : Integrable g μ) :
    Integrable (fun z : G × E ↦ k z.2 • g (z.1 - π z.2)) (μ.prod ν) := by
  have : MeasurableAdd G := TauCeti.measurableAdd_of_measurableSub
  have hm : AEStronglyMeasurable (fun z : G × E ↦ k z.2 • g (z.1 - π z.2)) (μ.prod ν) :=
    hk.aestronglyMeasurable.comp_snd.smul (hg.aestronglyMeasurable.comp_prod_sub hπ).prod_swap
  refine (integrable_prod_iff' hm).2 ⟨.of_forall fun y ↦ (hg.comp_sub_right (π y)).smul (k y), ?_⟩
  simp only [norm_smul, integral_const_mul, integral_sub_right_eq_self (fun x ↦ ‖g x‖)]
  exact hk.norm.mul_const _

omit [MeasurableSpace G] [NormedSpace ℝ F] in
/-- **Pointwise bound for the commutator integral of a kernel acting through a map.** If
translating the operator field `a` by `π y` changes its value at `x` by at most `ω y`, then
`‖∫ (a (x - π y) - a x) (k y • g (x - π y)) dν(y)‖ ≤ ∫ ω y ‖k y‖ ‖g (x - π y)‖ dν(y)`. -/
theorem eNorm_integral_sub_comp_apply_smul_le [Sub G] {x : G}
    (ha : ∀ y, ‖a (x - π y) - a x‖ₑ ≤ ω y) :
    ‖∫ y, (a (x - π y) - a x) (k y • g (x - π y)) ∂ν‖ₑ ≤
      ∫⁻ y, ω y * ‖k y‖ₑ * ‖g (x - π y)‖ₑ ∂ν := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ ?_)
  calc ‖(a (x - π y) - a x) (k y • g (x - π y))‖ₑ
      ≤ ‖a (x - π y) - a x‖ₑ * (‖k y‖ₑ * ‖g (x - π y)‖ₑ) := by
        rw [← eNorm_smul]; exact (a (x - π y) - a x).le_opENorm _
    _ ≤ ω y * (‖k y‖ₑ * ‖g (x - π y)‖ₑ) := by gcongr; exact ha y
    _ = ω y * ‖k y‖ₑ * ‖g (x - π y)‖ₑ := (mul_assoc _ _ _).symm

omit [NormedSpace ℝ F] in
/-- **The commutator integral of a kernel acting through a map, on `Lᵖ`.** Let `k` be a kernel on
`(E, ν)`, let `π : E → G` be a.e. measurable, and let `μ` be a right invariant measure on `G`. If
translating the operator field `a` by `π y` changes it by at most `ω y`, then for `1 ≤ p ≤ ∞`,
`‖∫ (a (· - π y) - a ·) (k y • g (· - π y)) dν(y)‖_p ≤ (∫ ω y ‖k y‖ dν(y)) ‖g‖_p`. -/
theorem eLpNorm_integral_sub_comp_apply_smul_le [AddGroup G] [MeasurableSub₂ G] [SFinite μ]
    [SFinite ν] [μ.IsAddRightInvariant] (ham : AEStronglyMeasurable a μ)
    (ha : ∀ x y, ‖a (x - π y) - a x‖ₑ ≤ ω y) (hω : AEMeasurable ω ν) (hπ : AEMeasurable π ν)
    (hk : AEStronglyMeasurable k ν) (hg : AEStronglyMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ y, (a (x - π y) - a x) (k y • g (x - π y)) ∂ν) p μ ≤
      (∫⁻ y, ω y * ‖k y‖ₑ ∂ν) * eLpNorm g p μ := by
  have : MeasurableAdd G := TauCeti.measurableAdd_of_measurableSub
  have hg' : AEStronglyMeasurable (fun z : G × E ↦ g (z.1 - π z.2)) (μ.prod ν) :=
    (hg.comp_prod_sub hπ).prod_swap
  -- The commutator is measurable as a parametric integral of a jointly measurable integrand.
  have hmeas : AEStronglyMeasurable
      (fun x ↦ ∫ y, (a (x - π y) - a x) (k y • g (x - π y)) ∂ν) μ :=
    AEStronglyMeasurable.integral_prod_right' (f := fun z : G × E ↦
        (a (z.1 - π z.2) - a z.1) (k z.2 • g (z.1 - π z.2))) <|
      (ContinuousLinearMap.id 𝕜 (F →L[𝕜] F')).aestronglyMeasurable_comp₂
        ((ham.comp_prod_sub hπ).prod_swap.sub ham.comp_fst) (hk.comp_snd.smul hg')
  calc eLpNorm (fun x ↦ ∫ y, (a (x - π y) - a x) (k y • g (x - π y)) ∂ν) p μ
      ≤ eLpNorm (fun x ↦ ∫⁻ y, ω y * ‖k y‖ₑ * ‖g (x - π y)‖ₑ ∂ν) p μ :=
        eLpNorm_mono_eNorm hmeas fun x ↦ by
          simpa only [eNorm_eq_self] using eNorm_integral_sub_comp_apply_smul_le (ha x)
    _ ≤ (∫⁻ y, ω y * ‖k y‖ₑ ∂ν) * eLpNorm g p μ :=
        eLpNorm_lintegral_mul_eNorm_comp_sub_le (hω.mul hk.eNorm) hπ hg hp

end Map

/-! ### Convolution operators and Lipschitz functions -/

variable [SeminormedAddCommGroup G]

section Operator

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  {a : G → F →L[𝕜] F'}

omit [NormedSpace ℝ F] in
/-- **Pointwise bound for the commutator with a Lipschitz operator field.** If
`a : G → F →L[𝕜] F'` is `K`-Lipschitz, then `‖∫ (a (x - t) - a x) (κ t • g (x - t)) dt‖` is at
most `K` times the convolution of `‖g‖` with the first moment `‖t‖ ‖κ t‖` of the kernel, at `x`. -/
theorem eNorm_integral_sub_apply_smul_le (ha : LipschitzWith K a) (x : G) :
    ‖∫ t, (a (x - t) - a x) (κ t • g (x - t)) ∂μ‖ₑ ≤
      K * ((fun t ↦ ‖t‖ₑ * ‖κ t‖ₑ) ⋆ₗ[μ] fun y ↦ ‖g y‖ₑ) x := by
  have hat (t : G) : ‖a (x - t) - a x‖ₑ ≤ K * ‖t‖ₑ := by
    simpa [eDist_eq_eNorm_sub] using ha.edist_le_mul (x - t) x
  refine (eNorm_integral_sub_comp_apply_smul_le (π := id) hat).trans_eq ?_
  simp only [lconvolution_def, id_eq, neg_add_eq_sub, mul_assoc]
  exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

variable [SecondCountableTopology G] [BorelSpace G] [SFinite μ] [μ.IsAddLeftInvariant]

omit [NormedSpace ℝ F] in
/-- **The commutator of a convolution with a Lipschitz operator field on `Lᵖ`.** If
`a : G → F →L[𝕜] F'` is `K`-Lipschitz, then for `1 ≤ p ≤ ∞`,
`‖∫ (a (· - t) - a ·) (κ t • g (· - t)) dt‖_p ≤ K (∫ ‖t‖ ‖κ t‖ dt) ‖g‖_p`. -/
theorem eLpNorm_integral_sub_apply_smul_le (ha : LipschitzWith K a)
    (hκ : AEStronglyMeasurable κ μ) (hg : AEStronglyMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ t, (a (x - t) - a x) (κ t • g (x - t)) ∂μ) p μ ≤
      K * (∫⁻ t, ‖t‖ₑ * ‖κ t‖ₑ ∂μ) * eLpNorm g p μ := by
  have hat (x t : G) : ‖a (x - t) - a x‖ₑ ≤ K * ‖t‖ₑ := by
    simpa [eDist_eq_eNorm_sub] using ha.edist_le_mul (x - t) x
  refine (eLpNorm_integral_sub_comp_apply_smul_le (π := id) ha.continuous.aestronglyMeasurable hat
    (measurable_eNorm.const_mul _).aemeasurable aemeasurable_id hκ hg hp).trans_eq ?_
  simp only [mul_assoc, lintegral_const_mul' _ _ ENNReal.coe_ne_top]

end Operator

/-- **Pointwise bound for the commutator with a Lipschitz function.** If `f` is `K`-Lipschitz,
then `‖∫ (f (x - t) - f x) • κ t • g (x - t) dt‖` is at most `K` times the convolution of `‖g‖`
with the first moment `‖t‖ ‖κ t‖` of the kernel, at `x`. -/
theorem eNorm_integral_sub_smul_smul_le (hf : LipschitzWith K f) (x : G) :
    ‖∫ t, (f (x - t) - f x) • κ t • g (x - t) ∂μ‖ₑ ≤
      K * ((fun t ↦ ‖t‖ₑ * ‖κ t‖ₑ) ⋆ₗ[μ] fun y ↦ ‖g y‖ₑ) x := by
  have h := eNorm_integral_sub_apply_smul_le (μ := μ) (κ := κ) (g := g)
    ((hf.smul_const (ContinuousLinearMap.id 𝕜 F)).weaken (mul_le_of_le_one_right' norm_id_le)) x
  simp only [smul_apply, id_apply, ← sub_smul] at h
  exact h

variable [SecondCountableTopology G] [BorelSpace G] [SFinite μ] [μ.IsAddLeftInvariant]

/-- **The commutator of a convolution with a Lipschitz function on `Lᵖ`.** If `f` is
`K`-Lipschitz, then for `1 ≤ p ≤ ∞`,
`‖∫ (f (· - t) - f ·) • κ t • g (· - t) dt‖_p ≤ K (∫ ‖t‖ ‖κ t‖ dt) ‖g‖_p`.
At points where both convolutions exist, the integral is the commutator
`(κ ⋆ (f • g)) x - f x • (κ ⋆ g) x` (`MeasureTheory.convolution_smul_sub_smul_convolution`). -/
theorem eLpNorm_integral_sub_smul_smul_le (hf : LipschitzWith K f)
    (hκ : AEStronglyMeasurable κ μ) (hg : AEStronglyMeasurable g μ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x ↦ ∫ t, (f (x - t) - f x) • κ t • g (x - t) ∂μ) p μ ≤
      K * (∫⁻ t, ‖t‖ₑ * ‖κ t‖ₑ ∂μ) * eLpNorm g p μ := by
  have h := eLpNorm_integral_sub_apply_smul_le
    ((hf.smul_const (ContinuousLinearMap.id 𝕜 F)).weaken (mul_le_of_le_one_right' norm_id_le))
    hκ hg hp
  simp only [smul_apply, id_apply, ← sub_smul] at h
  exact h

end MeasureTheory
