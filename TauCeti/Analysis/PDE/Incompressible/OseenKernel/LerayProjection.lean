/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Semigroup
public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Basic
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Convolution
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Analysis.InnerProductSpace.Trace.Free
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.TimeIntegral
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Analysis.PDE.Incompressible.HelmholtzWeyl
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.IntegrationByParts

/-!
# The Oseen kernel and the Leray projection

On a finite-dimensional real inner product space `E`, this file identifies convolution with the
Oseen kernel `O_t` (`TauCeti.oseenKernel`) as the operator `ℙ e^{tΔ} div` on `L²`, where `ℙ` is the
Leray projection and the divergence of a matrix field is taken in the second index. It also shows
that `O_t ⋆ F` is solenoidal for every matrix field `F ∈ Lᵖ`, `1 ≤ p ≤ ∞`, including the exponents
for which `ℙ` is not defined. So `O_t ⋆ F` can replace `ℙ e^{tΔ} div F` in Duhamel's formula for
the Stokes and Navier–Stokes equations, and the resulting velocity is divergence free.

## The argument

Moving the divergence onto the heat kernel writes `e^{tΔ} div F` as the convolution of `F` with the
kernel `A ↦ A (∇K_t(x))`. Let `G_t(x) A = O_t(x) A - A (∇K_t(x))`. By its explicit formula, `G_t(x)`
involves only the time integrals of the heat kernel, whose gradients are again time integrals
(`TauCeti.hasGradientAt_integral_heatKernel_div_pow`). This gives two pointwise facts for every
matrix `A`.

* The derivative of `x ↦ G_t(x) A` is symmetric, so this field is curl free.
* The divergence of `x ↦ O_t(x) A` is the sum of a multiple of `tr A` and a multiple of
  `⟪x, A x⟫`. Both coefficients vanish by the heat equation, in the form
  `TauCeti.integral_heatKernel_div_pow_succ_sub` for `n = 1` and `n = 2`.

Fubini's theorem passes both facts to the convolutions with `F`, and the uniqueness of the
Helmholtz–Weyl decomposition gives the Leray projection
(`TauCeti.coeFn_lerayProjection_of_ae_eq_integral`).

## Main declarations

* `TauCeti.trace_fderiv_oseenKernel_apply`: the field `x ↦ O_t(x) A` has zero divergence.
* `TauCeti.isSolenoidalOn_oseenKernel_convolution`: `O_t ⋆ F` is solenoidal for `F ∈ Lᵖ`,
  `1 ≤ p ≤ ∞`.
* `TauCeti.oseenConvolutionL_mem_solenoidalLp`: the same for the operator
  `TauCeti.oseenConvolutionL`, whose values lie in the solenoidal subspace of `L^q`.
* `TauCeti.coeFn_lerayProjection_eq_oseenKernel_convolution`: for `F ∈ L²`, the Leray projection of
  `x ↦ ∫ F(y) ∇K_t(x - y) dy` is `O_t ⋆ F`.
* `TauCeti.heatKernel_convolution_eq_integral_apply_gradient`: that field is `K_t ⋆ div F` when the
  weak divergence of `F` is in the same `Lᵖ` as `F`.
* `TauCeti.coeFn_lerayProjection_heatSemigroup_eq_oseenKernel_convolution`:
  `ℙ e^{tΔ} div F = O_t ⋆ F` when `F` and its weak divergence are in `L²`.

## References

* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787, §2.1.
* C. Wang, *Introduction of the Navier–Stokes equations*, lecture notes, Beijing Normal
  University, 2013, Lemma 6.10.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real Set Filter Topology TopologicalSpace ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal NNReal Gradient Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### The pointwise identities -/

/-- The kernel `A ↦ O_t(x) A - A (∇K_t(x))`, the gradient part of the Oseen kernel. -/
private def oseenGradientKernel (t : ℝ) (x : E) : (E →L[ℝ] E) →L[ℝ] E :=
  oseenKernel t x - ContinuousLinearMap.apply ℝ E (∇ (heatKernel t) x)

/-- The gradient part of the Oseen kernel involves only the time integrals of the heat kernel. -/
private theorem oseenGradientKernel_apply (t : ℝ) (x : E) (A : E →L[ℝ] E) :
    oseenGradientKernel t x A = ((∫ s in Ioi t, heatKernel s x / s ^ 2) / 4) •
        (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) • x + A x + adjoint A x) -
      ((∫ s in Ioi t, heatKernel s x / s ^ 3) / 8 * ⟪x, A x⟫) • x := by
  rw [oseenGradientKernel, sub_apply, oseenKernel_apply, ContinuousLinearMap.apply_apply,
    (hasGradientAt_heatKernel t x).gradient, map_smul, map_smul]
  match_scalars <;> field_simp
  ring

/-- At a fixed matrix `A`, the gradient part of the Oseen kernel is `C¹`. -/
private theorem contDiff_oseenGradientKernel_apply {t : ℝ} (ht : 0 < t) (A : E →L[ℝ] E) :
    ContDiff ℝ 1 fun x : E => oseenGradientKernel t x A := by
  simp only [oseenGradientKernel_apply]
  have h2 := contDiff_integral_heatKernel_div_pow (E := E) ht le_rfl (k := 1)
  have h3 := contDiff_integral_heatKernel_div_pow (E := E) ht (by norm_num : 2 ≤ 3) (k := 1)
  have hin : ContDiff ℝ 1 fun x => ⟪x, A x⟫ := contDiff_id.inner ℝ A.contDiff
  have hadj : ContDiff ℝ 1 (adjoint A) := ContinuousLinearMap.contDiff _
  fun_prop

/-- The derivative of the gradient part of the Oseen kernel, at a fixed matrix `A`. -/
private theorem hasFDerivAt_oseenGradientKernel_apply {t : ℝ} (ht : 0 < t) (x : E)
    (A : E →L[ℝ] E) : HasFDerivAt (fun y : E => oseenGradientKernel t y A)
      (((∫ s in Ioi t, heatKernel s x / s ^ 2) / 4) •
          (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) • ContinuousLinearMap.id ℝ E + A + adjoint A) -
        ((∫ s in Ioi t, heatKernel s x / s ^ 3) / 8) •
          ((innerSL ℝ x).smulRight
              (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) • x + A x + adjoint A x) +
            (innerSL ℝ (A x + adjoint A x)).smulRight x +
            ⟪x, A x⟫ • ContinuousLinearMap.id ℝ E) +
        ((∫ s in Ioi t, heatKernel s x / s ^ 4) / 16 * ⟪x, A x⟫) •
          (innerSL ℝ x).smulRight x) x := by
  have hI2 := (hasGradientAt_integral_heatKernel_div_pow ht le_rfl x).hasFDerivAt
  have hI3 := (hasGradientAt_integral_heatKernel_div_pow ht (by norm_num : 2 ≤ 3) x).hasFDerivAt
  have hq : HasFDerivAt (fun y : E => ⟪y, A y⟫) _ x := (hasFDerivAt_id x).inner ℝ A.hasFDerivAt
  let B : E →L[ℝ] E :=
    LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) • ContinuousLinearMap.id ℝ E + A + adjoint A
  have h := ((hI2.mul_const (4 : ℝ)⁻¹).smul (B.hasFDerivAt (x := x))).sub
    (((hI3.mul_const (8 : ℝ)⁻¹).mul hq).smul (hasFDerivAt_id x))
  simp only [oseenGradientKernel_apply, div_eq_mul_inv _ (4 : ℝ), div_eq_mul_inv _ (8 : ℝ)]
  refine h.congr_fderiv ?_
  ext v
  simp only [B, Nat.reduceAdd, neg_smul, map_neg, map_smul, smul_neg, Pi.mul_apply, id_eq,
    sub_apply, add_apply, smul_apply, smulRight_apply, neg_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, id_apply, comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, smul_add, map_add, coe_innerSL_apply,
    adjoint_inner_left, real_inner_comm v (A x)]
  match_scalars <;> ring

/-- The derivative of the gradient part of the Oseen kernel is symmetric. -/
private theorem inner_fderiv_oseenGradientKernel_apply_comm {t : ℝ} (ht : 0 < t)
    (A : E →L[ℝ] E) (x a b : E) :
    ⟪a, fderiv ℝ (fun y : E => oseenGradientKernel t y A) x b⟫ =
      ⟪b, fderiv ℝ (fun y : E => oseenGradientKernel t y A) x a⟫ := by
  rw [(hasFDerivAt_oseenGradientKernel_apply ht x A).fderiv]
  simp only [sub_apply, add_apply, smul_apply, smulRight_apply, id_apply, innerSL_apply_apply,
    inner_add_left, inner_add_right, inner_sub_right, real_inner_smul_right, adjoint_inner_left,
    adjoint_inner_right]
  rw [real_inner_comm a b, real_inner_comm (A a) b, real_inner_comm a (A b), real_inner_comm a x,
    real_inner_comm x b, real_inner_comm (A x) b, real_inner_comm x (A b),
    real_inner_comm a (A x), real_inner_comm (A a) x]
  ring

/-- **The columns of the Oseen kernel are divergence free**: for every matrix `A` the field
`x ↦ O_t(x) A` has vanishing divergence. -/
theorem trace_fderiv_oseenKernel_apply {t : ℝ} (ht : 0 < t) (A : E →L[ℝ] E) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y : E => oseenKernel t y A) x : E →ₗ[ℝ] E) = 0 := by
  have hO (y : E) : oseenKernel t y A =
      (-(2 * t)⁻¹ * heatKernel t y) • A y + oseenGradientKernel t y A := by
    rw [oseenGradientKernel, sub_apply, ContinuousLinearMap.apply_apply,
      (hasGradientAt_heatKernel t y).gradient, map_smul, map_smul, smul_smul,
      add_sub_cancel]
  have hK := ((hasGradientAt_heatKernel t x).hasFDerivAt.const_mul (-(2 * t)⁻¹)).smul
    (A.hasFDerivAt (x := x))
  have h1 := integral_heatKernel_div_pow_succ_sub ht le_rfl x
  have h2 := integral_heatKernel_div_pow_succ_sub ht one_le_two x
  rw [((hK.add (hasFDerivAt_oseenGradientKernel_apply ht x A)).congr_of_eventuallyEq
    (.of_forall hO)).fderiv]
  -- The trace and `⟪x, A x⟫` are multiplied by the heat equation for `n = 1` and `n = 2`.
  simp [LinearMap.trace_smulRight, inner_add_right, inner_smul_right, adjoint_inner_left,
    adjoint_inner_right, real_inner_comm x (A x)]
  linear_combination (LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) / 2) * h1 - (⟪x, A x⟫ / 4) * h2

/-! ### The identification with `ℙ e^{tΔ} div` -/

variable [MeasurableSpace E] [BorelSpace E]

/-- At a fixed matrix `A`, the field `x ↦ O_t(x) A` is solenoidal. -/
private theorem isSolenoidalOn_oseenKernel_apply {t : ℝ} (ht : 0 < t) (A : E →L[ℝ] E) :
    IsSolenoidalOn volume ⊤ fun x : E => oseenKernel t x A :=
  ((contDiff_clm_apply_iff.1 (contDiff_oseenKernel ht (n := 1)) A).contDiffOn.isSolenoidalOn_iff).2
    fun x _ => trace_fderiv_oseenKernel_apply ht A x

/-- **Convolution with the Oseen kernel is solenoidal.** For `t > 0` and a matrix field `F ∈ Lᵖ`,
`1 ≤ p ≤ ∞`, the convolution `O_t ⋆ F` with the Oseen kernel is solenoidal. -/
theorem isSolenoidalOn_oseenKernel_convolution {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : E → E →L[ℝ] E} (hF : MemLp F p volume) :
    IsSolenoidalOn volume ⊤ (convolution (𝕜 := ℝ) (oseenKernel t) F
      (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)) volume) := by
  obtain ⟨C, -, hC⟩ := exists_eLpNorm_oseenKernel_le (E := E)
  -- The spaces are named because unification does not find the nested operator space.
  exact isSolenoidalOn_convolution_of_forall_isSolenoidalOn (V := (E →L[ℝ] E) →L[ℝ] E)
    (W := E →L[ℝ] E) hp _
    (memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      ((hC ht le_rfl).trans_lt ENNReal.ofReal_lt_top))) hF
    (isSolenoidalOn_oseenKernel_apply ht)

/-- Convolution with the Oseen kernel takes values in the solenoidal fields. -/
theorem oseenConvolutionL_mem_solenoidalLp {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (t : ℝ) (F : Lp (E →L[ℝ] E) p (volume : Measure E)) :
    oseenConvolutionL hpq t F ∈ solenoidalLp E q volume := by
  rcases le_or_gt t 0 with ht | ht
  · rw [oseenConvolutionL_of_nonpos hpq ht, zero_apply]
    exact zero_mem _
  · exact mem_solenoidalLp_iff.2 ((isSolenoidalOn_oseenKernel_convolution ht Fact.out
      (Lp.memLp F)).congr_ae (ae_restrict_of_ae (coeFn_oseenConvolutionL hpq ht F).symm))

/-- **The Oseen kernel is the kernel of `ℙ e^{tΔ} div` on `L²`.** For `t > 0` and a matrix field
`F ∈ L²`, moving the divergence onto the heat kernel writes `e^{tΔ} div F` as the field
`x ↦ ∫ F(y) ∇K_t(x - y) dy`. Its Leray projection is `O_t ⋆ F`. -/
theorem coeFn_lerayProjection_eq_oseenKernel_convolution {t : ℝ} (ht : 0 < t)
    {F : E → E →L[ℝ] E} (hF : MemLp F 2 volume) {u : Lp E 2 (volume : Measure E)}
    (hu : u =ᵐ[volume] fun x => ∫ y, F y (∇ (heatKernel t) (x - y))) :
    lerayProjection volume u =ᵐ[volume] convolution (𝕜 := ℝ) (oseenKernel t) F
      (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)) volume := by
  obtain ⟨C, -, hC⟩ := exists_eLpNorm_oseenKernel_le (E := E)
  have hsub (A : E →L[ℝ] E) : (fun x => ContinuousLinearMap.apply ℝ E (∇ (heatKernel t) x) A -
      oseenKernel t x A) = -fun x => oseenGradientKernel t x A := by
    ext x
    simp [oseenGradientKernel]
  refine coeFn_lerayProjection_of_ae_eq_integral (W := E →L[ℝ] E) (ContinuousLinearMap.apply ℝ E)
    (memLp_one_iff_integrable.1 (memLp_gradient_heatKernel ht one_ne_zero))
    (memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2
      ((hC ht le_rfl).trans_lt ENNReal.ofReal_lt_top))) hF
    (isSolenoidalOn_oseenKernel_apply ht) (fun A => ?_) (fun A x a b => ?_) hu
  · rw [hsub]
    exact (contDiff_oseenGradientKernel_apply ht A).neg
  · rw [hsub, fderiv_neg]
    simp only [neg_apply, inner_neg_right, inner_fderiv_oseenGradientKernel_apply_comm ht A x a b]

/-- **The heat evolution of a divergence.** Let the matrix field `F ∈ Lᵖ`, `1 ≤ p ≤ ∞`, have weak
divergence `f ∈ Lᵖ` in the second index, `fⱼ = ∂ₖFⱼₖ`: for every `a`, the field `F† a` has weak
divergence `⟪a, f⟫`. Then `(K_t ⋆ f)(x) = ∫ F(y) ∇K_t(x - y) dy` for every `t > 0` and `x`. -/
theorem heatKernel_convolution_eq_integral_apply_gradient {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {F : E → E →L[ℝ] E} {f : E → E} (hF : MemLp F p volume) (hf : MemLp f p volume)
    (hdiv : ∀ a, HasWeakDivergenceOn volume ⊤ (fun x => adjoint (F x) a) fun x => ⟪a, f x⟫)
    (x : E) : (heatKernel t ⋆ f) x = ∫ y, F y (∇ (heatKernel t) (x - y)) := by
  have : p.conjExponent.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp).symm
  have hmp := (volume : Measure E).measurePreserving_sub_left x
  have hK : MemLp (fun y : E => heatKernel t (x - y)) p.conjExponent volume :=
    (memLp_heatKernel ht (by simp [ENNReal.conjExponent])).comp_measurePreserving hmp
  have hDK : MemLp (fun y : E => ∇ (heatKernel t) (x - y)) p.conjExponent volume :=
    (memLp_gradient_heatKernel ht (by simp [ENNReal.conjExponent])).comp_measurePreserving hmp
  have hFa (a : E) : MemLp (fun y => adjoint (F y) a) p volume :=
    ((ContinuousLinearMap.apply ℝ E a).comp (starL' ℝ).toContinuousLinearMap).comp_memLp' hF
  have hKf : Integrable fun y => heatKernel t (x - y) • f y :=
    memLp_one_iff_integrable.1 ((lsmul ℝ ℝ).memLp_of_bilin 1 hK hf)
  have hFK : Integrable fun y => F y (∇ (heatKernel t) (x - y)) :=
    memLp_one_iff_integrable.1 ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).memLp_of_bilin 1 hF hDK)
  -- Integrate `⟪a, f⟫ = div (F† a)` by parts against `y ↦ K_t(x - y)`.
  have hψ : HasWeakFDerivOn volume ⊤ (fun y : E => heatKernel t (x - y))
      fun y => innerSL ℝ (-∇ (heatKernel t) (x - y)) := by
    have hC : ContDiff ℝ 1 fun y : E => heatKernel t (x - y) :=
      (contDiff_heatKernel t).comp (contDiff_const.sub contDiff_id)
    have hy (y : E) : HasFDerivAt (fun y : E => heatKernel t (x - y))
        (innerSL ℝ (-∇ (heatKernel t) (x - y))) y := by
      have hg := (hasGradientAt_heatKernel t (x - y)).hasFDerivAt
      rw [← (hasGradientAt_heatKernel t (x - y)).gradient] at hg
      refine (hg.comp y ((hasFDerivAt_id y).const_sub x)).congr_fderiv ?_
      ext v
      simp
    convert hC.contDiffOn.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⊤) using 1
    exact funext fun y => (hy y).fderiv.symm
  rw [convolution_lsmul_swap]
  refine ext_inner_left ℝ fun a => ?_
  rw [← integral_inner hKf, ← integral_inner hFK]
  have hl (y : E) : ⟪a, heatKernel t (x - y) • f y⟫ = heatKernel t (x - y) * ⟪a, f y⟫ :=
    real_inner_smul_right _ _ _
  have hr (y : E) : ⟪a, F y (∇ (heatKernel t) (x - y))⟫ =
      -innerSL ℝ (-∇ (heatKernel t) (x - y)) (adjoint (F y) a) := by
    rw [innerSL_apply_apply, inner_neg_left, neg_neg, adjoint_inner_right, real_inner_comm]
  have h := (hdiv a).integral_apply_eq_neg_integral_mul (s := p.conjExponent) (s' := p)
    (t := p.conjExponent) (t' := p) hψ le_rfl (fun K _ => hK.restrict K)
    (fun K _ => ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp_memLp' hDK.neg).restrict K)
    (fun K _ => (hFa a).restrict K) (fun K _ => ((innerSL ℝ a).comp_memLp' hf).restrict K)
    ((hFK.const_inner a).neg.congr (.of_forall fun y => by simp [hr]))
    ((hKf.const_inner a).congr (.of_forall hl))
    (memLp_one_iff_integrable.1 ((lsmul ℝ ℝ).memLp_of_bilin 1 hK (hFa a)))
  simp only [hl, hr, integral_neg, h, neg_neg]

/-- **`ℙ e^{tΔ} div F = O_t ⋆ F`.** Let the matrix field `F ∈ L²` have weak divergence `f ∈ L²` in
the second index, `fⱼ = ∂ₖFⱼₖ`: for every `a`, the field `F† a` has weak divergence `⟪a, f⟫`. Then
for every `t > 0` the Leray projection of `e^{tΔ} f` is the convolution of `F` with the Oseen
kernel. -/
theorem coeFn_lerayProjection_heatSemigroup_eq_oseenKernel_convolution {t : ℝ≥0} (ht : t ≠ 0)
    {F : E → E →L[ℝ] E} (hF : MemLp F 2 volume) (f : Lp E 2 (volume : Measure E))
    (hdiv : ∀ a, HasWeakDivergenceOn volume ⊤ (fun x => adjoint (F x) a) fun x => ⟪a, f x⟫) :
    lerayProjection volume (heatSemigroup ENNReal.ofNat_ne_top t f) =ᵐ[volume]
      convolution (𝕜 := ℝ) (oseenKernel t) F
        (ContinuousLinearMap.id ℝ ((E →L[ℝ] E) →L[ℝ] E)) volume := by
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  refine coeFn_lerayProjection_eq_oseenKernel_convolution ht' hF
    ((heatSemigroup_ae_eq_convolution_coeFn ENNReal.ofNat_ne_top ht f).trans (.of_forall ?_))
  exact heatKernel_convolution_eq_integral_apply_gradient ht' one_le_two hF (Lp.memLp f) hdiv

/-- At positive time, Oseen convolution on a tensor field with square-integrable weak
divergence equals the projected heat evolution of that divergence. -/
theorem oseenConvolutionL_eq_lerayProjection_heatSemigroup {t : ℝ≥0} (ht : t ≠ 0)
    {F : E → E →L[ℝ] E} (hF : MemLp F 2 volume) (f : Lp E 2 (volume : Measure E))
    (hdiv : ∀ a, HasWeakDivergenceOn volume ⊤ (fun x ↦ adjoint (F x) a) fun x ↦ ⟪a, f x⟫) :
    oseenConvolutionL (le_refl 2) t (hF.toLp F) =
      lerayProjection volume (heatSemigroup ENNReal.ofNat_ne_top t f) := by
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  apply Lp.ext
  refine (coeFn_oseenConvolutionL _ ht' _).trans ?_
  rw [convolution_congr _ .rfl hF.coeFn_toLp]
  exact (coeFn_lerayProjection_heatSemigroup_eq_oseenKernel_convolution ht hF f hdiv).symm

end TauCeti
