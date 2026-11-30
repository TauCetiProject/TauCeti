/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Vortex.Gauge.ComplexStructure
public import TauCeti.Analysis.PDE.Vortex.WeakKernel
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Sobolev.BesselPotential.Basic

/-!
# The kernel of the vortex operator is orthogonal to the gauge directions

At a field `x`, the gauge-fixed operator `L_x = d₀* ⊕ d₁` (`TauCeti.Vortex.gaugeFixedOperator`)
has the gauge-fixing row `d₀*`, the formal `L²` adjoint of the infinitesimal gauge action
`d₀ u = gaugeDirection x u`. An element `y` of the kernel of `L_x` satisfies `d₀* y = 0`, so it is
`L²`-orthogonal to every infinitesimal gauge transformation `d₀ u`; since the kernel is preserved
by the complex structure `J` of variations
(`TauCeti.Vortex.variationComplexStructure_comp_mem_gaugeFixedKernel`) and `J` is skew-adjoint, it
is orthogonal to every `J d₀ u` as well. This file proves these orthogonality relations for phases
`u` in `H¹(ℂ)` of class `C¹`, which need not be compactly supported, and their consequence for the
`L²`-orthogonal projection `Π` onto the weak kernel `TauCeti.Vortex.weakGaugeFixedKernel x`:

`Π (y + d₀ u₁ + J d₀ u₂) = y`  for `y` in the kernel.

This is how the slow part of a family of fields is read off: a variation known only up to the
gauge directions `d₀ u₁ + J d₀ u₂`, such as the base coupling `∂_s Φ + J ∂_t Φ` of a moving family
of plane vortices, has a well-defined projection onto the kernel.

**Integration by parts without compact support.** Pointwise,
`⟪d₀ u, y⟫ = u d₀* y - ∂₁ (u y₀) - ∂₂ (u y₁)` (`TauCeti.Vortex.mul_gaugeAdjoint_eq`). For `y` in
the kernel the first term vanishes, and when `y` lies in `H¹(ℂ)⁴` the currents `u y₀`, `u y₁` and
their derivatives are products of square-integrable functions. So `⟪d₀ u, y⟫` is integrable
(`TauCeti.Vortex.integrable_inner_gaugeDirection_of_mem_gaugeFixedKernel`), with integral zero
(`TauCeti.Vortex.integral_inner_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel`,
from `TauCeti.Vortex.integral_mul_gaugeAdjoint_of_integrable`). At a smooth field with bounded
derivatives, such as a smooth framed vortex lying in every `A_m^s`, every kernel element lies in
every `H^s(ℂ)⁴` (`TauCeti.Vortex.contDiff_and_mem_sobolevFields_of_mem_gaugeFixedKernel`), so the
Sobolev hypothesis on `y` holds automatically there.

## Main results

* `TauCeti.Vortex.integral_inner_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel`: a kernel element
  in `H¹(ℂ)⁴` is `L²`-orthogonal to `d₀ u` for every `C¹` phase `u ∈ H¹(ℂ)`, and
  `integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel` to
  `J d₀ u`.
* `TauCeti.Vortex.memLp_gaugeDirection`: at a bounded measurable field, `d₀ u` is square
  integrable.
* `TauCeti.Vortex.starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add`: the
  `L²`-orthogonal projection onto the weak kernel sends `y + d₀ u₁ + J d₀ u₂` to `y`.

## References

* A. Jaffe and C. H. Taubes, *Vortices and Monopoles*, Progress in Physics 2, Birkhäuser, 1980,
  Chapter III.
* C. H. Taubes, *Gr ⇒ SW: From pseudo-holomorphic curves to Seiberg–Witten solutions*,
  J. Differential Geom. 51 (1999), 203–334.
-/

public section

noncomputable section

open Complex MeasureTheory TemperedDistribution
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace TauCeti.Vortex

variable {x y : ℂ → EuclideanSpace ℝ (Fin 4)} {u : ℂ → ℝ}

/-- `J` preserves the Sobolev fields of every order, as it permutes the coordinates up to sign. -/
theorem variationComplexStructure_comp_mem_sobolevFields {s : ℝ} (hy : y ∈ sobolevFields s) :
    (fun z ↦ variationComplexStructure (y z)) ∈ sobolevFields s := by
  rw [mem_sobolevFields] at hy ⊢
  intro i
  fin_cases i
  · convert neg_mem (hy 1) using 1
    funext z
    simp
  · simpa using hy 0
  · convert neg_mem (hy 3) using 1
    funext z
    simp
  · simpa using hy 2

/-! ### Orthogonality to the gauge directions -/

section Orthogonal

/-- The currents `u yᵢ` of a `C¹` phase `u ∈ H¹(ℂ)` and a `C¹` field `y ∈ H¹(ℂ)⁴`, and their
directional derivatives, are integrable. -/
private theorem integrable_mul_and_integrable_fderiv_mul (hyS : y ∈ sobolevFields 1)
    (hy₁ : ContDiff ℝ 1 y) (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u)
    (i : Fin 4) (v : ℂ) :
    Integrable (fun z ↦ u z * y z i) ∧
      Integrable (fun z ↦ fderiv ℝ (fun w ↦ u w * y w i) z v) := by
  have hyi : ContDiff ℝ 1 fun w ↦ y w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy₁ :)
  have hyS' : (fun w ↦ y w i) ∈ realSobolevFunctions ℂ (0 + 1) 2 := by
    rw [zero_add]
    exact mem_sobolevFields.1 hyS i
  have hu' : u ∈ realSobolevFunctions ℂ (0 + 1) 2 := by rwa [zero_add]
  have hyL : MemLp (fun w ↦ y w i) 2 := memLp_of_mem_realSobolevFunctions hyS'
  have huL : MemLp u 2 := memLp_of_mem_realSobolevFunctions hu'
  have hyL' : MemLp (fun z ↦ fderiv ℝ (fun w ↦ y w i) z v) 2 :=
    memLp_of_mem_realSobolevFunctions
      (fderiv_apply_mem_realSobolevFunctions (by norm_num) (by norm_num) le_rfl hyi hyS' v)
  have huL' : MemLp (fun z ↦ fderiv ℝ u z v) 2 :=
    memLp_of_mem_realSobolevFunctions
      (fderiv_apply_mem_realSobolevFunctions (by norm_num) (by norm_num) le_rfl hu₁ hu' v)
  refine ⟨huL.integrable_mul hyL, ?_⟩
  have h : (fun z ↦ fderiv ℝ (fun w ↦ u w * y w i) z v) =
      fun z ↦ u z * fderiv ℝ (fun w ↦ y w i) z v + fderiv ℝ u z v * y z i := by
    funext z
    rw [fderiv_fun_mul (hu₁.differentiable one_ne_zero z) (hyi.differentiable one_ne_zero z)]
    simp
    ring
  rw [h]
  exact (huL.integrable_mul hyL').add (huL'.integrable_mul hyL)

/-- Pointwise, the pairing of a gauge direction with an element of the kernel of `L_x` is the
divergence `-∂₁ (u y₀) - ∂₂ (u y₁)`, since `d₀* y = 0`. -/
private theorem inner_gaugeDirection_eq_neg_fderiv_sub (hy : y ∈ gaugeFixedKernel x)
    (hu₁ : ContDiff ℝ 1 u) (z : ℂ) :
    ⟪gaugeDirection x u z, y z⟫ =
      -fderiv ℝ (fun w ↦ u w * y w 0) z 1 - fderiv ℝ (fun w ↦ u w * y w 1) z I := by
  obtain ⟨hy₂, -, hyk⟩ := mem_gaugeFixedKernel.1 hy
  have h := mul_gaugeAdjoint_eq (x := x) (hy₂.differentiable two_ne_zero z)
    (hu₁.differentiable one_ne_zero z)
  rw [← gaugeFixedOperator_apply_zero, hyk z] at h
  simp only [PiLp.zero_apply, mul_zero] at h
  linarith

/-- **The pairing of a gauge direction with the kernel is integrable.** For an element `y` of the
kernel of `L_x` lying in `H¹(ℂ)⁴` and a `C¹` phase `u ∈ H¹(ℂ)`, the pointwise pairing
`⟪d₀ u, y⟫` is integrable over the plane. -/
theorem integrable_inner_gaugeDirection_of_mem_gaugeFixedKernel (hy : y ∈ gaugeFixedKernel x)
    (hyS : y ∈ sobolevFields 1) (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    Integrable (fun z ↦ ⟪gaugeDirection x u z, y z⟫) := by
  have hy₁ : ContDiff ℝ 1 y := (mem_gaugeFixedKernel.1 hy).1.of_le one_le_two
  simp_rw [inner_gaugeDirection_eq_neg_fderiv_sub hy hu₁]
  exact (integrable_mul_and_integrable_fderiv_mul hyS hy₁ hu hu₁ 0 1).2.neg.sub
    (integrable_mul_and_integrable_fderiv_mul hyS hy₁ hu hu₁ 1 I).2

/-- **The kernel is orthogonal to the gauge directions.** An element `y` of the kernel of the
gauge-fixed operator `L_x` lying in `H¹(ℂ)⁴` is `L²`-orthogonal to the infinitesimal gauge
transformation `d₀ u` of every `C¹` phase `u ∈ H¹(ℂ)`: `∫ ⟪d₀ u, y⟫ = ∫ u d₀* y = 0`. -/
theorem integral_inner_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel
    (hy : y ∈ gaugeFixedKernel x) (hyS : y ∈ sobolevFields 1)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    ∫ z, ⟪gaugeDirection x u z, y z⟫ = 0 := by
  obtain ⟨hy₂, -, hyk⟩ := mem_gaugeFixedKernel.1 hy
  have hy₁ : ContDiff ℝ 1 y := hy₂.of_le one_le_two
  have hc := integrable_mul_and_integrable_fderiv_mul hyS hy₁ hu hu₁
  have h₀ (z : ℂ) : gaugeAdjoint x y z = 0 := by
    simpa using congrArg (· 0) (hyk z)
  rw [← integral_mul_gaugeAdjoint_of_integrable (hy₁.differentiable one_ne_zero)
    (hu₁.differentiable one_ne_zero) (hc 0 1).1 (hc 1 I).1 (hc 0 1).2 (hc 1 I).2]
  simp only [h₀, mul_zero, integral_zero]

/-- The pairing of the rotation `J d₀ u` of a gauge direction with the kernel is integrable. -/
theorem integrable_inner_variationComplexStructure_gaugeDirection_of_mem_gaugeFixedKernel
    (hy : y ∈ gaugeFixedKernel x) (hyS : y ∈ sobolevFields 1)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    Integrable (fun z ↦ ⟪variationComplexStructure (gaugeDirection x u z), y z⟫) := by
  simp_rw [inner_variationComplexStructure_left]
  exact (integrable_inner_gaugeDirection_of_mem_gaugeFixedKernel
    (variationComplexStructure_comp_mem_gaugeFixedKernel hy)
    (variationComplexStructure_comp_mem_sobolevFields hyS) hu hu₁).neg

/-- **The kernel is orthogonal to the rotated gauge directions.** An element `y` of the kernel of
`L_x` lying in `H¹(ℂ)⁴` is `L²`-orthogonal to `J d₀ u` for every `C¹` phase `u ∈ H¹(ℂ)`: `J` is
skew-adjoint and preserves the kernel, so `∫ ⟪J d₀ u, y⟫ = -∫ ⟪d₀ u, J y⟫ = 0`. -/
theorem integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel
    (hy : y ∈ gaugeFixedKernel x) (hyS : y ∈ sobolevFields 1)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    ∫ z, ⟪variationComplexStructure (gaugeDirection x u z), y z⟫ = 0 := by
  simp_rw [inner_variationComplexStructure_left]
  rw [integral_neg, integral_inner_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel
    (variationComplexStructure_comp_mem_gaugeFixedKernel hy)
    (variationComplexStructure_comp_mem_sobolevFields hyS) hu hu₁, neg_zero]

end Orthogonal

/-! ### Square integrability of the gauge directions -/

/-- **Gauge directions are square integrable.** At a measurable field `x` bounded by `C`, the
infinitesimal gauge transformation `d₀ u = (-∂₁ u, -∂₂ u, -q u, p u)` of a `C¹` phase `u ∈ H¹(ℂ)`
is square integrable. -/
theorem memLp_gaugeDirection {C : ℝ} (hx : AEStronglyMeasurable x) (hC : ∀ z, ‖x z‖ ≤ C)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    MemLp (gaugeDirection x u) 2 := by
  have hu' : u ∈ realSobolevFunctions ℂ (0 + 1) 2 := by rwa [zero_add]
  have huL : MemLp u 2 := memLp_of_mem_realSobolevFunctions hu
  have huL' (v : ℂ) : MemLp (fun z ↦ fderiv ℝ u z v) 2 :=
    memLp_of_mem_realSobolevFunctions
      (fderiv_apply_mem_realSobolevFunctions (by norm_num) (by norm_num) le_rfl hu₁ hu' v)
  -- The section rows are `u` times a bounded measurable coordinate of `x`.
  have hmul (i : Fin 4) : MemLp (fun z ↦ u z * x z i) 2 :=
    huL.of_le_mul (c := C) (hu₁.continuous.aestronglyMeasurable.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable hx :))
      (.of_forall fun z ↦ by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le (x z) i).trans (hC z))
          (norm_nonneg _))
  refine memLp_piLp_iff.2 fun i ↦ ?_
  fin_cases i
  · convert (huL' 1).neg using 1
    funext z
    simp [gaugeDirection_apply_zero]
  · convert (huL' I).neg using 1
    funext z
    simp [gaugeDirection_apply_one]
  · convert (hmul 3).neg using 1
    funext z
    simp [gaugeDirection_apply_two]
  · convert hmul 2 using 1
    funext z
    simp [gaugeDirection_apply_three]

/-! ### The projection onto the kernel -/

/-- **The projection onto the kernel removes the gauge directions.** Let `x` be a smooth field
whose coordinates have bounded derivatives of every order, `y` an element of the kernel of `L_x`,
and `u₁`, `u₂` two `C¹` phases in `H¹(ℂ)`. The `L²`-orthogonal projection onto the weak kernel of
`L_x` sends the class of `y + d₀ u₁ + J d₀ u₂` to the class of `y`. -/
theorem starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hy : y ∈ gaugeFixedKernel x) {u₁ u₂ : ℂ → ℝ} (hu₁ : u₁ ∈ realSobolevFunctions ℂ 1 2)
    (hu₁c : ContDiff ℝ 1 u₁) (hu₂ : u₂ ∈ realSobolevFunctions ℂ 1 2) (hu₂c : ContDiff ℝ 1 u₂)
    (hP : MemLp (fun z ↦ y z + gaugeDirection x u₁ z +
      variationComplexStructure (gaugeDirection x u₂ z)) 2) :
    (weakGaugeFixedKernel x).starProjection (hP.toLp _) = gaugeFixedKernelToLp x ⟨y, hy⟩ := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (gaugeFixedKernelToLp_mem_weakGaugeFixedKernel hx.continuous _) fun g hg ↦ ?_
  -- An element of the weak kernel is a smooth kernel element lying in every `H^s(ℂ)⁴`.
  obtain ⟨κ, -, hκS, hκ, hgκ⟩ :=
    exists_contDiff_and_mem_gaugeFixedKernel_ae_eq_of_mem_weakGaugeFixedKernel hx hbound hg
  rw [L2.inner_def]
  have hae : (fun z ↦ ⟪(hP.toLp _ - gaugeFixedKernelToLp x ⟨y, hy⟩ :
      Lp (EuclideanSpace ℝ (Fin 4)) 2 (volume : Measure ℂ)) z, g z⟫) =ᵐ[volume]
      fun z ↦ ⟪gaugeDirection x u₁ z, κ z⟫ +
        ⟪variationComplexStructure (gaugeDirection x u₂ z), κ z⟫ := by
    filter_upwards [Lp.coeFn_sub (hP.toLp _) (gaugeFixedKernelToLp x ⟨y, hy⟩), hP.coeFn_toLp,
      coeFn_gaugeFixedKernelToLp (x := x) ⟨y, hy⟩, hgκ] with z h₁ h₂ h₃ h₄
    rw [h₁, Pi.sub_apply, h₂, h₃, h₄, ← inner_add_left]
    congr 1
    abel
  rw [integral_congr_ae hae, integral_add
      (integrable_inner_gaugeDirection_of_mem_gaugeFixedKernel hκ (hκS 1) hu₁ hu₁c)
      (integrable_inner_variationComplexStructure_gaugeDirection_of_mem_gaugeFixedKernel hκ
        (hκS 1) hu₂ hu₂c),
    integral_inner_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel hκ (hκS 1) hu₁ hu₁c,
    integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel hκ
      (hκS 1) hu₂ hu₂c, add_zero]

end TauCeti.Vortex
