/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.ToLp
public import TauCeti.Analysis.InnerProductSpace.Complexification
import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.Lp.Exponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense

/-!
# The Riesz–Thorin theorem for maps of Lebesgue couples

Let `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, and let `T₀ : L^{p₀}(μ; E) → L^{q₀}(ν; F)` and
`T₁ : L^{p₁}(μ; E) → L^{q₁}(ν; F)` be bounded complex-linear operators, for a complex Banach space
`E` and a complex inner product space `F`, that agree on common elements: `T₀ f₀ = T₁ f₁` almost
everywhere whenever `f₀ = f₁` almost everywhere. Together they define one operator `T` on the sum
`L^{p₀} + L^{p₁}`, with values in `L^{q₀} + L^{q₁}`, by `T (f₀ + f₁) = T₀ f₀ + T₁ f₁`. For
`0 < θ < 1` put

`1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁`,

and suppose `p, q < ∞` and that `ν` is σ-finite. The **Riesz–Thorin theorem** says that `T` maps
`Lᵖ` into `L^q` with norm at most `‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ`. This file constructs that operator,
`TauCeti.CompatibleCouple.lebesgueMap`, as a continuous linear map `Lᵖ → L^q`, and proves:

* `TauCeti.CompatibleCouple.coeFn_lebesgueMap_of_ae_eq_add`: it is the restriction of `T`: if
  `f = f₀ + f₁` almost everywhere with `fⱼ ∈ L^{pⱼ}`, then `T f = T₀ f₀ + T₁ f₁` almost
  everywhere. In particular it agrees with `T₀` on `Lᵖ ∩ L^{p₀}` and with `T₁` on `Lᵖ ∩ L^{p₁}`
  (`coeFn_lebesgueMap_of_ae_eq_fst`, `coeFn_lebesgueMap_of_ae_eq_snd`).
* `TauCeti.CompatibleCouple.norm_lebesgueMap_le` and `opNorm_lebesgueMap_le_opNorm`: the bound
  `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` whenever `M₀` and `M₁` bound `T₀` and `T₁`.
* `TauCeti.CompatibleCouple.coeFn_lebesgueMap_ae_eq_lebesgueMap`: the operators obtained at two
  parameters `θ` and `θ'` agree on `L^{p_θ} ∩ L^{p_θ'}`, since both are restrictions of `T`.
* `TauCeti.CompatibleCouple.eq_lebesgueMap_of_fst`: it is the only bounded operator `Lᵖ → L^q`
  that agrees with `T₀` on `Lᵖ ∩ L^{p₀}`, because the simple functions of `Lᵖ` lie in `L^{p₀}` and
  are dense in `Lᵖ`. Likewise it is the only one that agrees with `T₁` on `Lᵖ ∩ L^{p₁}`
  (`eq_lebesgueMap_of_snd`).

The endpoint exponents may be infinite; only the interpolated exponents `p` and `q` must be
finite. The scalar form of the theorem for operators defined on simple functions, which allows
`q = ∞` as well, is `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm`.

## Real operators

For a real Hilbert space `X` and real operators `T₀ : L²(μ; X) → L²(ν; X)` and
`T₁ : L^{p₁}(μ; X) → L^{q₁}(ν; X)` that agree on common elements, the theorem applied to their
complexifications `T (re f) + i T (im f)`, with values in the `L²` complexification of `X`, gives
`‖T₀ f‖_q ≤ ‖T₀‖ ^ (1 - θ) (2 ‖T₁‖) ^ θ ‖f‖_p` for `f ∈ L² ∩ Lᵖ`
(`ContinuousLinearMap.memLp_and_eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm`). Complexification
costs nothing on `L²`, a Hilbert space, and at most a factor `2` elsewhere, so the constant tends
to `‖T₀‖` as `θ → 0`. On a finite measure space, an operator on `L²` that is bounded in the `Lˢ`
norm on `L² ∩ Lˢ`, `s ≥ 2`, needs no second operator
(`ContinuousLinearMap.memLp_and_eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_of_isFiniteMeasure`).

## The argument

The pair `(T₀, T₁)` is a map of the Lebesgue couples `(L^{p₀}, L^{p₁}) → (L^{q₀}, L^{q₁})`, so the
complex method gives a map `[L^{p₀}, L^{p₁}]_θ → [L^{q₀}, L^{q₁}]_θ` of norm at most
`‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` lying over `T` (`ComplexMethodSpace.map`; Bergh–Löfström,
Theorem 4.1.2). Calderón's identification of the complex interpolation spaces of the Lebesgue
couples, `[L^{p₀}, L^{p₁}]_θ = Lᵖ` and `[L^{q₀}, L^{q₁}]_θ = L^q` with equal norms
(`lpToLebesgueComplexMethod` and `ComplexMethodSpace.lebesgueToLp`; Bergh–Löfström,
Theorem 5.1.1), turns it into the operator `Lᵖ → L^q`. All of these maps lie over the embeddings
of the spaces into `L¹ + L^∞`, which is how the formula `T (f₀ + f₁) = T₀ f₀ + T₁ f₁` is read
off. That `(T₀, T₁)` is a map of couples is `lebesgue_fstToSum_eq_sndToSum`.

## References

* M. Riesz, *Sur les maxima des formes bilinéaires et sur les fonctionnelles linéaires*,
  Acta Math. 49 (1927).
* G. O. Thorin, *An extension of a convexity theorem due to M. Riesz*, Kungl. Fysiogr. Sällsk.
  i Lund Förh. 8 (1939).
* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Grundlehren 223,
  Springer, 1976, Theorem 1.1.1, and §4.1 and §5.1 for the proof by the complex method.
* L. Grafakos, *Classical Fourier Analysis*, Theorem 1.3.4.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}
  {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ p)] [Fact (1 ≤ q₀)]
  [Fact (1 ≤ q₁)] [Fact (1 ≤ q)]

variable [SigmaFinite ν] (T₀ : Lp E p₀ μ →L[ℂ] Lp F q₀ ν) (T₁ : Lp E p₁ μ →L[ℂ] Lp F q₁ ν)
  (h : ∀ (f₀ : Lp E p₀ μ) (f₁ : Lp E p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
  {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
  (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
  (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹) (hq_top : q ≠ ∞)

/-- **The Riesz–Thorin operator.** Let `T₀ : L^{p₀} → L^{q₀}` and `T₁ : L^{p₁} → L^{q₁}` be bounded
operators that agree almost everywhere on functions agreeing almost everywhere, and let
`0 < θ < 1`, `1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / q = (1 - θ) / q₀ + θ / q₁` with `p, q < ∞`.
This is the bounded operator `Lᵖ → L^q` that sends `f = f₀ + f₁`, `fⱼ ∈ L^{pⱼ}`, to
`T₀ f₀ + T₁ f₁` (`coeFn_lebesgueMap_of_ae_eq_add`). Its norm is at most
`‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ` (`opNorm_lebesgueMap_le_opNorm`). -/
def lebesgueMap : Lp E p μ →L[ℂ] Lp F q ν :=
  (ComplexMethodSpace.lebesgueToLp hθ hq hq_top).comp
    ((ComplexMethodSpace.map θ T₀ T₁ (lebesgue_fstToSum_eq_sndToSum T₀ T₁ h)).comp
      (lpToLebesgueComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top))

private theorem lebesgueMap_apply (f : Lp E p μ) :
    lebesgueMap T₀ T₁ h hθ hp hp_top hq hq_top f =
      ComplexMethodSpace.lebesgueToLp hθ hq hq_top
        (ComplexMethodSpace.map θ T₀ T₁ (lebesgue_fstToSum_eq_sndToSum T₀ T₁ h)
          (lpToLebesgueComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top f)) :=
  (rfl)

/-- **The Riesz–Thorin operator is the restriction of `T₀ + T₁`.** If `f ∈ Lᵖ` agrees almost
everywhere with `f₀ + f₁` for `f₀ ∈ L^{p₀}` and `f₁ ∈ L^{p₁}`, then
`T f = T₀ f₀ + T₁ f₁` almost everywhere. -/
theorem coeFn_lebesgueMap_of_ae_eq_add {f : Lp E p μ} {f₀ : Lp E p₀ μ} {f₁ : Lp E p₁ μ}
    (hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁) :
    ⇑(lebesgueMap T₀ T₁ h hθ hp hp_top hq hq_top f) =ᵐ[ν] ⇑(T₀ f₀) + ⇑(T₁ f₁) := by
  -- In `L^{p₀} + L^{p₁}`, the element of `[L^{p₀}, L^{p₁}]_θ` representing `f` is `f₀ + f₁`.
  have hu : ComplexMethodSpace.toSum
      (lpToLebesgueComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top f) =
        (lebesgue ℂ E μ p₀ p₁).fstToSum f₀ + (lebesgue ℂ E μ p₀ p₁).sndToSum f₁ := by
    refine sumSpace_ext _ ?_
    rw [sumSpaceEmbed_toSum_lpToLebesgueComplexMethod]
    exact (lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff.2 hf.symm).symm
  refine (lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff (𝕜 := ℂ)).1 ?_ |>.symm
  rw [lebesgueMap_apply, ComplexMethodSpace.ofLp_lebesgueToLp]
  congr 1
  rw [ComplexMethodSpace.toSum_map, hu, map_add]
  have hT := lebesgue_fstToSum_eq_sndToSum T₀ T₁ h
  exact congr_arg₂ (· + ·)
    ((lebesgue ℂ E μ p₀ p₁).sumLift_fstToSum ((lebesgue ℂ F ν q₀ q₁).fstToSum.comp T₀)
      ((lebesgue ℂ F ν q₀ q₁).sndToSum.comp T₁) hT f₀).symm
    ((lebesgue ℂ E μ p₀ p₁).sumLift_sndToSum ((lebesgue ℂ F ν q₀ q₁).fstToSum.comp T₀)
      ((lebesgue ℂ F ν q₀ q₁).sndToSum.comp T₁) hT f₁).symm

/-- The Riesz–Thorin operator agrees with `T₀` on `Lᵖ ∩ L^{p₀}`. -/
theorem coeFn_lebesgueMap_of_ae_eq_fst {f : Lp E p μ} {f₀ : Lp E p₀ μ} (hf : ⇑f =ᵐ[μ] ⇑f₀) :
    ⇑(lebesgueMap T₀ T₁ h hθ hp hp_top hq hq_top f) =ᵐ[ν] ⇑(T₀ f₀) := by
  have hf' : ⇑f =ᵐ[μ] ⇑f₀ + ⇑(0 : Lp E p₁ μ) := by
    filter_upwards [hf, Lp.coeFn_zero E p₁ μ] with x hx h0
    rw [Pi.add_apply, hx, h0, Pi.zero_apply, add_zero]
  filter_upwards [coeFn_lebesgueMap_of_ae_eq_add T₀ T₁ h hθ hp hp_top hq hq_top hf',
    Lp.coeFn_zero F q₁ ν] with x hx h0
  rw [hx, Pi.add_apply, map_zero, h0, Pi.zero_apply, add_zero]

/-- The Riesz–Thorin operator agrees with `T₁` on `Lᵖ ∩ L^{p₁}`. -/
theorem coeFn_lebesgueMap_of_ae_eq_snd {f : Lp E p μ} {f₁ : Lp E p₁ μ} (hf : ⇑f =ᵐ[μ] ⇑f₁) :
    ⇑(lebesgueMap T₀ T₁ h hθ hp hp_top hq hq_top f) =ᵐ[ν] ⇑(T₁ f₁) := by
  have hf' : ⇑f =ᵐ[μ] ⇑(0 : Lp E p₀ μ) + ⇑f₁ := by
    filter_upwards [hf, Lp.coeFn_zero E p₀ μ] with x hx h0
    rw [Pi.add_apply, hx, h0, Pi.zero_apply, zero_add]
  filter_upwards [coeFn_lebesgueMap_of_ae_eq_add T₀ T₁ h hθ hp hp_top hq hq_top hf',
    Lp.coeFn_zero F q₀ ν] with x hx h0
  rw [hx, Pi.add_apply, map_zero, h0, Pi.zero_apply, zero_add]

/-- **The Riesz–Thorin theorem.** If `‖T₀ f‖_{q₀} ≤ M₀ ‖f‖_{p₀}` and `‖T₁ f‖_{q₁} ≤ M₁ ‖f‖_{p₁}`,
then `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p` on `Lᵖ`. -/
theorem norm_lebesgueMap_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ f, ‖T₀ f‖ ≤ M₀ * ‖f‖) (h₁ : ∀ f, ‖T₁ f‖ ≤ M₁ * ‖f‖) (f : Lp E p μ) :
    ‖lebesgueMap T₀ T₁ h hθ hp hp_top hq hq_top f‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖f‖ := by
  rw [lebesgueMap_apply]
  refine (ComplexMethodSpace.norm_lebesgueToLp_le hθ hq hq_top _).trans <|
    (ComplexMethodSpace.norm_map_le T₀ T₁ _ (Ioo_subset_Icc_self hθ) hM₀ hM₁ h₀ h₁ _).trans ?_
  gcongr
  exact norm_lpToLebesgueComplexMethod_le _ hp hp_top f

/-- **The Riesz–Thorin theorem**, in terms of operator norms:
`‖T‖_{Lᵖ → L^q} ≤ ‖T₀‖ ^ (1 - θ) ‖T₁‖ ^ θ`. -/
theorem opNorm_lebesgueMap_le_opNorm :
    ‖lebesgueMap T₀ T₁ h hθ hp hp_top hq hq_top‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_lebesgueMap_le T₀ T₁ h hθ hp hp_top hq hq_top (norm_nonneg T₀) (norm_nonneg T₁)
      T₀.le_opNorm T₁.le_opNorm)

/-- **Consistency of the Riesz–Thorin operators.** The operators obtained at two parameters `θ`
and `θ'` agree on `L^{p_θ} ∩ L^{p_θ'}`: both send a function to `T₀ f₀ + T₁ f₁` for any
decomposition `f₀ + f₁` of it. -/
theorem coeFn_lebesgueMap_ae_eq_lebesgueMap {p' q' : ℝ≥0∞} [Fact (1 ≤ p')] [Fact (1 ≤ q')]
    {θ' : ℝ} (hθ' : θ' ∈ Ioo (0 : ℝ) 1)
    (hp' : p'⁻¹ = ENNReal.ofReal (1 - θ') * p₀⁻¹ + ENNReal.ofReal θ' * p₁⁻¹) (hp'_top : p' ≠ ∞)
    (hq' : q'⁻¹ = ENNReal.ofReal (1 - θ') * q₀⁻¹ + ENNReal.ofReal θ' * q₁⁻¹) (hq'_top : q' ≠ ∞)
    {f : Lp E p μ} {g : Lp E p' μ} (hfg : ⇑f =ᵐ[μ] ⇑g) :
    ⇑(lebesgueMap T₀ T₁ h hθ hp hp_top hq hq_top f) =ᵐ[ν]
      ⇑(lebesgueMap T₀ T₁ h hθ' hp' hp'_top hq' hq'_top g) := by
  -- Decompose `f` as `f₀ + f₁` through the element of `L^{p₀} + L^{p₁}` it represents.
  obtain ⟨f₀, f₁, hsum⟩ := (lebesgue ℂ E μ p₀ p₁).exists_fstToSum_add_sndToSum_eq
    (ComplexMethodSpace.toSum (lpToLebesgueComplexMethod (Ioo_subset_Icc_self hθ) hp hp_top f))
  have hf : ⇑f =ᵐ[μ] ⇑f₀ + ⇑f₁ := by
    refine (lebesgue_sumSpaceEmbed_fstToSum_add_sndToSum_eq_ofLp_iff (𝕜 := ℂ)).1 ?_ |>.symm
    rw [hsum, sumSpaceEmbed_toSum_lpToLebesgueComplexMethod]
  exact (coeFn_lebesgueMap_of_ae_eq_add T₀ T₁ h hθ hp hp_top hq hq_top hf).trans
    (coeFn_lebesgueMap_of_ae_eq_add T₀ T₁ h hθ' hp' hp'_top hq' hq'_top (hfg.symm.trans hf)).symm

/-- **Uniqueness of the Riesz–Thorin operator.** A bounded operator `S : Lᵖ → L^q` that agrees
with `T₀` on `Lᵖ ∩ L^{p₀}` is the Riesz–Thorin operator. -/
theorem eq_lebesgueMap_of_fst {S : Lp E p μ →L[ℂ] Lp F q ν}
    (hS : ∀ (f : Lp E p μ) (f₀ : Lp E p₀ μ), ⇑f =ᵐ[μ] ⇑f₀ → ⇑(S f) =ᵐ[ν] ⇑(T₀ f₀)) :
    S = lebesgueMap T₀ T₁ h hθ hp hp_top hq hq_top :=
  Lp.continuousLinearMap_ext_of_memLp hp_top fun _ hf =>
    Lp.ext ((hS _ _ hf.coeFn_toLp.symm).trans
      (coeFn_lebesgueMap_of_ae_eq_fst T₀ T₁ h hθ hp hp_top hq hq_top hf.coeFn_toLp.symm).symm)

/-- **Uniqueness of the Riesz–Thorin operator.** A bounded operator `S : Lᵖ → L^q` that agrees
with `T₁` on `Lᵖ ∩ L^{p₁}` is the Riesz–Thorin operator. -/
theorem eq_lebesgueMap_of_snd {S : Lp E p μ →L[ℂ] Lp F q ν}
    (hS : ∀ (f : Lp E p μ) (f₁ : Lp E p₁ μ), ⇑f =ᵐ[μ] ⇑f₁ → ⇑(S f) =ᵐ[ν] ⇑(T₁ f₁)) :
    S = lebesgueMap T₀ T₁ h hθ hp hp_top hq hq_top :=
  Lp.continuousLinearMap_ext_of_memLp hp_top fun _ hf =>
    Lp.ext ((hS _ _ hf.coeFn_toLp.symm).trans
      (coeFn_lebesgueMap_of_ae_eq_snd T₀ T₁ h hθ hp hp_top hq hq_top hf.coeFn_toLp.symm).symm)

end TauCeti.CompatibleCouple

/-! ### Real operators on Lebesgue spaces of Hilbert-space-valued functions

For a real Hilbert space `X`, a real operator between Lebesgue spaces of `X`-valued functions is
complexified to an operator between Lebesgue spaces with values in the `L²` complexification
`X_ℂ = WithLp 2 (Complexification X)`, by `T_ℂ f = T (re f) + i T (im f)`. On `L²` this loses no
constant, because `‖x + i y‖² = ‖x‖² + ‖y‖²`; on other exponents it costs at most a factor `2`.
The complex Riesz–Thorin theorem applied to the complexifications then bounds the real operators,
with the factor `2` only at the second endpoint. -/

namespace TauCeti

open WithLp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

section Lp

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The real part of `c • f` is `c.re • re f - c.im • im f`. -/
private theorem compLpL_complexificationReCLM_smul (c : ℂ)
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    (complexificationReCLM X).compLpL p μ (c • f) =
      c.re • (complexificationReCLM X).compLpL p μ f -
        c.im • (complexificationImCLM X).compLpL p μ f := by
  refine Lp.ext ?_
  filter_upwards [(complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p) (c • f),
    (complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p) f,
    (complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p) f, Lp.coeFn_smul c f,
    Lp.coeFn_sub (c.re • (complexificationReCLM X).compLpL p μ f)
      (c.im • (complexificationImCLM X).compLpL p μ f),
    Lp.coeFn_smul c.re ((complexificationReCLM X).compLpL p μ f),
    Lp.coeFn_smul c.im ((complexificationImCLM X).compLpL p μ f)] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h5, Pi.sub_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h2, h3, h4, Pi.smul_apply]
  simp [Complexification.smul_re]

/-- The imaginary part of `c • f` is `c.re • im f + c.im • re f`. -/
private theorem compLpL_complexificationImCLM_smul (c : ℂ)
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    (complexificationImCLM X).compLpL p μ (c • f) =
      c.re • (complexificationImCLM X).compLpL p μ f +
        c.im • (complexificationReCLM X).compLpL p μ f := by
  refine Lp.ext ?_
  filter_upwards [(complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p) (c • f),
    (complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p) f,
    (complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p) f, Lp.coeFn_smul c f,
    Lp.coeFn_add (c.re • (complexificationImCLM X).compLpL p μ f)
      (c.im • (complexificationReCLM X).compLpL p μ f),
    Lp.coeFn_smul c.re ((complexificationImCLM X).compLpL p μ f),
    Lp.coeFn_smul c.im ((complexificationReCLM X).compLpL p μ f)] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h5, Pi.add_apply, h6, h7, Pi.smul_apply, Pi.smul_apply, h2, h3, h4, Pi.smul_apply]
  simp [Complexification.smul_im, add_comm]

private theorem norm_compLpL_complexificationReCLM_le
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    ‖(complexificationReCLM X).compLpL p μ f‖ ≤ ‖f‖ :=
  (((complexificationReCLM X).compLpL p μ).le_opNorm f).trans (mul_le_of_le_one_left
    (norm_nonneg f) (((complexificationReCLM X).norm_compLpL_le).trans
      norm_complexificationReCLM_le))

private theorem norm_compLpL_complexificationImCLM_le
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    ‖(complexificationImCLM X).compLpL p μ f‖ ≤ ‖f‖ :=
  (((complexificationImCLM X).compLpL p μ).le_opNorm f).trans (mul_le_of_le_one_left
    (norm_nonneg f) (((complexificationImCLM X).norm_compLpL_le).trans
      norm_complexificationImCLM_le))

omit [Fact (1 ≤ p)] in
/-- The real embedding preserves `Lᵖ` norms. -/
private theorem eLpNorm_complexificationOfReal_comp {g : α → X}
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun x => (complexificationOfRealₗᵢ X).toContinuousLinearMap (g x)) p μ =
      eLpNorm g p μ :=
  eLpNorm_congr_norm_ae
    ((complexificationOfRealₗᵢ X).toContinuousLinearMap.continuous.comp_aestronglyMeasurable hg)
    hg (Filter.Eventually.of_forall fun x => (complexificationOfRealₗᵢ X).norm_map (g x))

private theorem norm_compLpL_complexificationOfReal (g : Lp X p μ) :
    ‖(complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae ((complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL g),
    eLpNorm_complexificationOfReal_comp (Lp.aestronglyMeasurable g)]

private theorem compLpL_complexificationReCLM_compLpL_complexificationOfReal (g : Lp X p μ) :
    (complexificationReCLM X).compLpL p μ
      ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g) = g := by
  refine Lp.ext ?_
  filter_upwards [(complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p)
      ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g),
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL (μ := μ) (p := p) g]
    with x h1 h2
  rw [h1, h2]
  simp

private theorem compLpL_complexificationImCLM_compLpL_complexificationOfReal (g : Lp X p μ) :
    (complexificationImCLM X).compLpL p μ
      ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g) = 0 := by
  refine Lp.ext ?_
  filter_upwards [(complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p)
      ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL p μ g),
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL (μ := μ) (p := p) g,
    Lp.coeFn_zero X p μ] with x h1 h2 h3
  rw [h1, h2, h3]
  simp

end Lp

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The bound `‖T (re f) + i T (im f)‖ ≤ 2 ‖T‖ ‖f‖` of the complexification. -/
private theorem norm_complexifyLp_aux_le (T : Lp X p μ →L[ℝ] Lp X q ν)
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    ‖(complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationReCLM X).compLpL p μ f)) +
      Complex.I • (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationImCLM X).compLpL p μ f))‖ ≤ 2 * ‖T‖ * ‖f‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, norm_compLpL_complexificationOfReal,
    norm_compLpL_complexificationOfReal, two_mul, add_mul]
  exact add_le_add ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_compLpL_complexificationReCLM_le f) (norm_nonneg T)))
    ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (norm_compLpL_complexificationImCLM_le f) (norm_nonneg T)))

/-- The complexification `T_ℂ f = T (re f) + i T (im f)` of a real operator between Lebesgue
spaces of `X`-valued functions, an operator between Lebesgue spaces of functions with values in
the `L²` complexification of `X`. -/
private def complexifyLp (T : Lp X p μ →L[ℝ] Lp X q ν) :
    Lp (WithLp 2 (Complexification X)) p μ →L[ℂ] Lp (WithLp 2 (Complexification X)) q ν :=
  LinearMap.mkContinuous
    { toFun := fun f => (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
          (T ((complexificationReCLM X).compLpL p μ f)) +
        Complex.I • (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
          (T ((complexificationImCLM X).compLpL p μ f))
      map_add' := fun f g => by simp only [map_add, smul_add]; abel
      map_smul' := fun c f => by
        simp only [compLpL_complexificationReCLM_smul, compLpL_complexificationImCLM_smul,
          map_sub, map_add, map_smul, RingHom.id_apply]
        simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
        set A := (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
          (T ((complexificationReCLM X).compLpL p μ f))
        set B := (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
          (T ((complexificationImCLM X).compLpL p μ f))
        conv_rhs => rw [← Complex.re_add_im c]
        linear_combination (norm := module) Complex.I_mul_I • (-(c.im : ℂ) • B) }
    (2 * ‖T‖) (norm_complexifyLp_aux_le T)

private theorem coeFn_complexifyLp (T : Lp X p μ →L[ℝ] Lp X q ν)
    (f : Lp (WithLp 2 (Complexification X)) p μ) :
    ⇑(complexifyLp T f) =ᵐ[ν] fun x =>
      complexificationOfRealₗᵢ X (T ((complexificationReCLM X).compLpL p μ f) x) +
        Complex.I • complexificationOfRealₗᵢ X (T ((complexificationImCLM X).compLpL p μ f) x) := by
  have h : complexifyLp T f = (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationReCLM X).compLpL p μ f)) +
      Complex.I • (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationImCLM X).compLpL p μ f)) := (rfl)
  rw [h]
  filter_upwards [Lp.coeFn_add ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
      (T ((complexificationReCLM X).compLpL p μ f)))
      (Complex.I • (complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
        (T ((complexificationImCLM X).compLpL p μ f))),
    Lp.coeFn_smul Complex.I ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL q ν
      (T ((complexificationImCLM X).compLpL p μ f))),
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL (μ := ν) (p := q)
      (T ((complexificationReCLM X).compLpL p μ f)),
    (complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL (μ := ν) (p := q)
      (T ((complexificationImCLM X).compLpL p μ f))] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]
  rfl

/-- On `L²` the complexification has the same norm bound as the real operator, because
`‖T_ℂ f‖² = ‖T (re f)‖² + ‖T (im f)‖²` and `‖f‖² = ‖re f‖² + ‖im f‖²`. -/
private theorem norm_complexifyLp_apply_le (T : Lp X 2 μ →L[ℝ] Lp X 2 ν)
    (f : Lp (WithLp 2 (Complexification X)) 2 μ) : ‖complexifyLp T f‖ ≤ ‖T‖ * ‖f‖ := by
  set a := T ((complexificationReCLM X).compLpL 2 μ f)
  set b := T ((complexificationImCLM X).compLpL 2 μ f)
  have hsq {m : Measure α} (g : Lp X 2 m) : Integrable (fun x => ‖g x‖ ^ 2) m :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hsq' (g : Lp X 2 ν) : Integrable (fun x => ‖g x‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).1 (Lp.memLp g)
  have hT : ‖complexifyLp T f‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [Lp.norm_sq_eq_integral_of_ae_eq (coeFn_complexifyLp T f)]
    simp_rw [norm_sq_complexificationOfRealₗᵢ_add_I_smul]
    rw [integral_add (hsq' a) (hsq' b), Lp.integral_norm_sq_eq_norm_sq,
      Lp.integral_norm_sq_eq_norm_sq]
  have hf : ‖f‖ ^ 2 = ‖(complexificationReCLM X).compLpL 2 μ f‖ ^ 2 +
      ‖(complexificationImCLM X).compLpL 2 μ f‖ ^ 2 := by
    have hae : ⇑f =ᵐ[μ] fun x =>
        complexificationOfRealₗᵢ X ((complexificationReCLM X).compLpL 2 μ f x) +
          Complex.I • complexificationOfRealₗᵢ X ((complexificationImCLM X).compLpL 2 μ f x) := by
      filter_upwards [(complexificationReCLM X).coeFn_compLpL (μ := μ) (p := 2) f,
        (complexificationImCLM X).coeFn_compLpL (μ := μ) (p := 2) f] with x h1 h2
      rw [h1, h2]
      exact (complexificationOfRealₗᵢ_re_add_I_smul_im (f x)).symm
    rw [Lp.norm_sq_eq_integral_of_ae_eq hae]
    simp_rw [norm_sq_complexificationOfRealₗᵢ_add_I_smul]
    rw [integral_add (hsq _) (hsq _), Lp.integral_norm_sq_eq_norm_sq,
      Lp.integral_norm_sq_eq_norm_sq]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hT, mul_pow, hf, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2)

private theorem norm_complexifyLp_apply_le_two_mul (T : Lp X p μ →L[ℝ] Lp X q ν)
    (f : Lp (WithLp 2 (Complexification X)) p μ) : ‖complexifyLp T f‖ ≤ 2 * ‖T‖ * ‖f‖ :=
  norm_complexifyLp_aux_le T f

/-- Complexification preserves the agreement of two operators on common elements. -/
private theorem coeFn_complexifyLp_ae_eq {p₁ q₁ : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ q₁)]
    (T₀ : Lp X p μ →L[ℝ] Lp X q ν) (T₁ : Lp X p₁ μ →L[ℝ] Lp X q₁ ν)
    (h : ∀ (f₀ : Lp X p μ) (f₁ : Lp X p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
    (f₀ : Lp (WithLp 2 (Complexification X)) p μ) (f₁ : Lp (WithLp 2 (Complexification X)) p₁ μ)
    (hf : ⇑f₀ =ᵐ[μ] ⇑f₁) : ⇑(complexifyLp T₀ f₀) =ᵐ[ν] ⇑(complexifyLp T₁ f₁) := by
  have hre : ⇑((complexificationReCLM X).compLpL p μ f₀) =ᵐ[μ]
      ⇑((complexificationReCLM X).compLpL p₁ μ f₁) := by
    filter_upwards [(complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p) f₀,
      (complexificationReCLM X).coeFn_compLpL (μ := μ) (p := p₁) f₁, hf] with x h1 h2 h3
    rw [h1, h2, h3]
  have him : ⇑((complexificationImCLM X).compLpL p μ f₀) =ᵐ[μ]
      ⇑((complexificationImCLM X).compLpL p₁ μ f₁) := by
    filter_upwards [(complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p) f₀,
      (complexificationImCLM X).coeFn_compLpL (μ := μ) (p := p₁) f₁, hf] with x h1 h2 h3
    rw [h1, h2, h3]
  filter_upwards [coeFn_complexifyLp T₀ f₀, coeFn_complexifyLp T₁ f₁, h _ _ hre, h _ _ him]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

end TauCeti

namespace ContinuousLinearMap

open TauCeti WithLp

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  {p₁ q₁ p q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ q₁)]

/-- **The Riesz–Thorin theorem for a real operator on `L²`.** Let `X` be a real Hilbert space, let
`T₀ : L²(μ; X) → L²(ν; X)` and `T₁ : L^{p₁}(μ; X) → L^{q₁}(ν; X)` be bounded real operators that
agree on common elements, and let `0 < θ < 1`, `1 / p = (1 - θ) / 2 + θ / p₁` and
`1 / q = (1 - θ) / 2 + θ / q₁`. Then `T₀` maps `L² ∩ Lᵖ` into `L^q`, with

`‖T₀ f‖_q ≤ ‖T₀‖ ^ (1 - θ) (2 ‖T₁‖) ^ θ ‖f‖_p`.

The factor `2` at the second endpoint is the cost of complexifying `T₁`; the first endpoint is a
Hilbert space, where complexification costs nothing. So the constant tends to `‖T₀‖` as `θ → 0`,
which is what perturbation arguments around an `L²` contraction need. -/
theorem memLp_and_eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm [CompleteSpace X] [SigmaFinite ν]
    (T₀ : Lp X 2 μ →L[ℝ] Lp X 2 ν) (T₁ : Lp X p₁ μ →L[ℝ] Lp X q₁ ν)
    (h : ∀ (f₀ : Lp X 2 μ) (f₁ : Lp X p₁ μ), ⇑f₀ =ᵐ[μ] ⇑f₁ → ⇑(T₀ f₀) =ᵐ[ν] ⇑(T₁ f₁))
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (f : Lp X 2 μ) (hf : MemLp f p μ) :
    MemLp (T₀ f) q ν ∧
      eLpNorm (T₀ f) q ν ≤ ENNReal.ofReal (‖T₀‖ ^ (1 - θ) * (2 * ‖T₁‖) ^ θ) * eLpNorm f p μ := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_of_inv_eq one_le_two Fact.out (Ioo_subset_Icc_self hθ) hp⟩
  have hq1 : Fact (1 ≤ q) := ⟨one_le_of_inv_eq one_le_two Fact.out (Ioo_subset_Icc_self hθ) hq⟩
  have hp_top : p ≠ ∞ := fun h => ENNReal.ofNat_ne_top ((eq_top_iff_of_inv_eq hθ hp).1 h).1
  have hq_top : q ≠ ∞ := fun h => ENNReal.ofNat_ne_top ((eq_top_iff_of_inv_eq hθ hq).1 h).1
  -- The Riesz–Thorin operator `R` of the complexifications `A` and `B` of `T₀` and `T₁`. The
  -- complexifications are named first, so that elaboration fixes the exponents `2, p₁, q₁`.
  let A := complexifyLp T₀
  let B := complexifyLp T₁
  have hc := coeFn_complexifyLp_ae_eq T₀ T₁ h
  let R := CompatibleCouple.lebesgueMap A B hc hθ hp hp_top hq hq_top
  have hfc : MemLp (fun x => (complexificationOfRealₗᵢ X).toContinuousLinearMap (f x)) p μ :=
    hf.of_le ((complexificationOfRealₗᵢ X).continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ((complexificationOfRealₗᵢ X).norm_map _).le)
  have hae : ⇑(hfc.toLp _) =ᵐ[μ]
      ⇑((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL 2 μ f) :=
    hfc.coeFn_toLp.trans ((complexificationOfRealₗᵢ X).toContinuousLinearMap.coeFn_compLpL f).symm
  -- On real data, `R` is the complexification of `T₀ f`.
  have hR : ⇑(R (hfc.toLp _)) =ᵐ[ν]
      fun x => (complexificationOfRealₗᵢ X).toContinuousLinearMap (T₀ f x) := by
    filter_upwards [CompatibleCouple.coeFn_lebesgueMap_of_ae_eq_fst A B hc hθ hp hp_top hq hq_top
      hae, coeFn_complexifyLp T₀ ((complexificationOfRealₗᵢ X).toContinuousLinearMap.compLpL 2 μ f),
      Lp.coeFn_zero X 2 ν] with x h1 h2 h3
    rw [h1, h2, compLpL_complexificationReCLM_compLpL_complexificationOfReal,
      compLpL_complexificationImCLM_compLpL_complexificationOfReal, map_zero, h3]
    simp
  have hmem : MemLp (T₀ f) q ν :=
    ((Lp.memLp (R (hfc.toLp _))).ae_eq hR).of_le (Lp.aestronglyMeasurable _)
      (Filter.Eventually.of_forall fun x => ((complexificationOfRealₗᵢ X).norm_map _).ge)
  refine ⟨hmem, ?_⟩
  have hnorm : ‖R (hfc.toLp _)‖ ≤ ‖T₀‖ ^ (1 - θ) * (2 * ‖T₁‖) ^ θ * ‖hfc.toLp _‖ :=
    CompatibleCouple.norm_lebesgueMap_le A B hc hθ hp hp_top hq hq_top (norm_nonneg T₀)
      (by positivity) (norm_complexifyLp_apply_le T₀) (norm_complexifyLp_apply_le_two_mul T₁)
      (hfc.toLp _)
  have h1 : eLpNorm (T₀ f) q ν = ‖R (hfc.toLp _)‖ₑ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hR,
      eLpNorm_complexificationOfReal_comp (Lp.aestronglyMeasurable (T₀ f))]
  have h2 : ‖hfc.toLp _‖ₑ = eLpNorm f p μ := by
    rw [Lp.eNorm_def, eLpNorm_congr_ae hfc.coeFn_toLp,
      eLpNorm_complexificationOfReal_comp hf.aestronglyMeasurable]
  rw [h1, ← h2, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hnorm

/-- **The Riesz–Thorin theorem for an `L²` operator on a finite measure space.** Let `μ` be a
finite measure, `X` a real Hilbert space and `T` a bounded real operator on `L²(μ; X)` that is
also bounded in the `Lˢ` norm on `L² ∩ Lˢ` for some `s ≥ 2`, with `‖T f‖_s ≤ K ‖f‖_s`. Then for
`0 < θ < 1` and `1 / q = (1 - θ) / 2 + θ / s`, the operator `T` maps `L² ∩ L^q` into `L^q`, with

`‖T f‖_q ≤ ‖T‖ ^ (1 - θ) (2 K) ^ θ ‖f‖_q`.

For an `L²` contraction the constant `(2 K) ^ θ` tends to `1` as `q → 2`. -/
theorem memLp_and_eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm_of_isFiniteMeasure
    [CompleteSpace X] [IsFiniteMeasure μ] (T : Lp X 2 μ →L[ℝ] Lp X 2 μ) {s : ℝ≥0∞} (hs : 2 ≤ s)
    {K : NNReal}
    (hT : ∀ f : Lp X 2 μ, MemLp f s μ → eLpNorm (T f) s μ ≤ K * eLpNorm f s μ)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * 2⁻¹ + ENNReal.ofReal θ * s⁻¹)
    (f : Lp X 2 μ) (hf : MemLp f q μ) :
    MemLp (T f) q μ ∧
      eLpNorm (T f) q μ ≤ ENNReal.ofReal (‖T‖ ^ (1 - θ) * (2 * K) ^ θ) * eLpNorm f q μ := by
  have hs1 : Fact (1 ≤ s) := ⟨one_le_two.trans hs⟩
  obtain ⟨hm, hle⟩ := memLp_and_eLpNorm_apply_le_rpow_mul_rpow_mul_eLpNorm T
    (T.restrictExponent hs hT) (T.coeFn_restrictExponent_ae_eq hs hT) hθ hq hq f hf
  refine ⟨hm, hle.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)⟩
  gcongr
  · exact hθ.1.le
  · exact T.norm_restrictExponent_le hs hT

end ContinuousLinearMap
