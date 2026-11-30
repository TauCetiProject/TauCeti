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
`⟪d₀ u, y⟫ = u d₀* y - ∂₁ (u y₀) - ∂₂ (u y₁)` (`TauCeti.Vortex.mul_gaugeAdjoint_eq`). The first
term vanishes when `y` satisfies the gauge-fixing condition `d₀* y = 0`, as kernel elements do
(`TauCeti.Vortex.gaugeAdjoint_eq_zero_of_mem_gaugeFixedKernel`), and when `y` is a `C¹` field in
`H¹(ℂ)⁴` the currents `u y₀`, `u y₁` and their derivatives are products of square-integrable
functions. So `⟪d₀ u, y⟫` is integrable
(`TauCeti.Vortex.integrable_inner_gaugeDirection_of_gaugeAdjoint_eq_zero`), with integral zero
(`TauCeti.Vortex.integral_inner_gaugeDirection_eq_zero_of_gaugeAdjoint_eq_zero`,
from `TauCeti.Vortex.integral_mul_gaugeAdjoint_of_integrable`). At a smooth field with bounded
derivatives, such as a smooth framed vortex lying in every `A_m^s`, every kernel element lies in
every `H^s(ℂ)⁴` (`TauCeti.Vortex.contDiff_and_mem_sobolevFields_of_mem_gaugeFixedKernel`), so the
Sobolev hypothesis on `y` holds automatically there.

## Main results

* `TauCeti.Vortex.integral_inner_gaugeDirection_eq_zero_of_gaugeAdjoint_eq_zero`: a `C¹` field
  in `H¹(ℂ)⁴` with `d₀* y = 0` is `L²`-orthogonal to `d₀ u` for every `C¹` phase `u ∈ H¹(ℂ)`, and
  `integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel`: a
  kernel element in `H¹(ℂ)⁴` is orthogonal to `J d₀ u`.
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

/-- The directional derivatives of a `C¹` function in `H¹(ℂ)` are square integrable. -/
private theorem memLp_fderiv_apply_of_mem_realSobolevFunctions_one {f : ℂ → ℝ}
    (hf : f ∈ realSobolevFunctions ℂ 1 2) (hf₁ : ContDiff ℝ 1 f) (v : ℂ) :
    MemLp (fun z ↦ fderiv ℝ f z v) 2 :=
  memLp_of_mem_realSobolevFunctions
    (fderiv_apply_mem_realSobolevFunctions (by norm_num) (by norm_num) le_rfl hf₁
      (by rwa [zero_add]) v)

/-- **Gauge directions are square integrable.** At an essentially bounded field `x`, the
infinitesimal gauge transformation `d₀ u` of a `C¹` phase `u ∈ H¹(ℂ)` is square integrable: its
coordinates are `-∂₁ u`, `-∂₂ u`, `-u x₃` and `u x₂`. -/
theorem memLp_gaugeDirection (hx : MemLp x ⊤) (hu : u ∈ realSobolevFunctions ℂ 1 2)
    (hu₁ : ContDiff ℝ 1 u) : MemLp (gaugeDirection x u) 2 := by
  have huL : MemLp u 2 := memLp_of_mem_realSobolevFunctions hu
  have hxi (i : Fin 4) : MemLp (fun z ↦ x z i) ⊤ := memLp_piLp_iff.1 hx i
  refine memLp_piLp_iff.2 fun i ↦ ?_
  fin_cases i
  · simpa [Pi.neg_def] using
      (memLp_fderiv_apply_of_mem_realSobolevFunctions_one hu hu₁ 1).neg
  · simpa [Pi.neg_def] using
      (memLp_fderiv_apply_of_mem_realSobolevFunctions_one hu hu₁ I).neg
  · simpa [Pi.neg_def, Pi.mul_def] using (huL.mul (hxi 3)).neg
  · simpa [Pi.neg_def, Pi.mul_def] using huL.mul (hxi 2)

/-- At an essentially bounded field `x`, the variation `y + d₀ u₁ + J d₀ u₂` is square integrable
for a square-integrable `y` and two `C¹` phases `u₁, u₂ ∈ H¹(ℂ)`. -/
theorem memLp_add_gaugeDirection_add (hx : MemLp x ⊤) (hy : MemLp y 2) {u₁ u₂ : ℂ → ℝ}
    (hu₁ : u₁ ∈ realSobolevFunctions ℂ 1 2) (hu₁c : ContDiff ℝ 1 u₁)
    (hu₂ : u₂ ∈ realSobolevFunctions ℂ 1 2) (hu₂c : ContDiff ℝ 1 u₂) :
    MemLp (fun z ↦ y z + gaugeDirection x u₁ z +
      variationComplexStructure (gaugeDirection x u₂ z)) 2 :=
  (hy.add (memLp_gaugeDirection hx hu₁ hu₁c)).add
    (variationComplexStructure.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp'
      (memLp_gaugeDirection hx hu₂ hu₂c))

/-- The currents `u yᵢ` of a `C¹` phase `u ∈ H¹(ℂ)` and a `C¹` field `y ∈ H¹(ℂ)⁴`, and their
directional derivatives, are integrable. -/
private theorem integrable_mul_and_integrable_fderiv_mul (hyS : y ∈ sobolevFields 1)
    (hy₁ : ContDiff ℝ 1 y) (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u)
    (i : Fin 4) (v : ℂ) :
    Integrable (fun z ↦ u z * y z i) ∧
      Integrable (fun z ↦ fderiv ℝ (fun w ↦ u w * y w i) z v) := by
  have hyi : ContDiff ℝ 1 fun w ↦ y w i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hy₁ :)
  have hyS' : (fun w ↦ y w i) ∈ realSobolevFunctions ℂ 1 2 := mem_sobolevFields.1 hyS i
  have hyL : MemLp (fun w ↦ y w i) 2 := memLp_of_mem_realSobolevFunctions hyS'
  have huL : MemLp u 2 := memLp_of_mem_realSobolevFunctions hu
  have hyL' := memLp_fderiv_apply_of_mem_realSobolevFunctions_one hyS' hyi v
  have huL' := memLp_fderiv_apply_of_mem_realSobolevFunctions_one hu hu₁ v
  refine ⟨huL.integrable_mul hyL, ?_⟩
  have h : (fun z ↦ fderiv ℝ (fun w ↦ u w * y w i) z v) =
      fun z ↦ u z * fderiv ℝ (fun w ↦ y w i) z v + fderiv ℝ u z v * y z i := by
    funext z
    rw [fderiv_fun_mul (hu₁.differentiable one_ne_zero z) (hyi.differentiable one_ne_zero z)]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact (huL.integrable_mul hyL').add (huL'.integrable_mul hyL)

/-- Pointwise, the pairing of a gauge direction with a `C¹` field `y` satisfying the gauge-fixing
condition `d₀* y = 0` is the divergence `-∂₁ (u y₀) - ∂₂ (u y₁)`. -/
private theorem inner_gaugeDirection_eq_neg_fderiv_sub (hy₁ : ContDiff ℝ 1 y)
    (hyc : ∀ z, gaugeAdjoint x y z = 0) (hu₁ : ContDiff ℝ 1 u) (z : ℂ) :
    ⟪gaugeDirection x u z, y z⟫ =
      -fderiv ℝ (fun w ↦ u w * y w 0) z 1 - fderiv ℝ (fun w ↦ u w * y w 1) z I := by
  have h := mul_gaugeAdjoint_eq (x := x) (hy₁.differentiable one_ne_zero z)
    (hu₁.differentiable one_ne_zero z)
  rw [hyc z, mul_zero] at h
  linarith

/-- **The pairing of a gauge direction with the Coulomb condition is integrable.** For a `C¹`
field `y ∈ H¹(ℂ)⁴` satisfying the gauge-fixing condition `d₀* y = 0` and a `C¹` phase
`u ∈ H¹(ℂ)`, the pointwise pairing `⟪d₀ u, y⟫` is integrable over the plane. -/
theorem integrable_inner_gaugeDirection_of_gaugeAdjoint_eq_zero (hy₁ : ContDiff ℝ 1 y)
    (hyc : ∀ z, gaugeAdjoint x y z = 0) (hyS : y ∈ sobolevFields 1)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    Integrable (fun z ↦ ⟪gaugeDirection x u z, y z⟫) := by
  simp_rw [inner_gaugeDirection_eq_neg_fderiv_sub hy₁ hyc hu₁]
  exact (integrable_mul_and_integrable_fderiv_mul hyS hy₁ hu hu₁ 0 1).2.neg.sub
    (integrable_mul_and_integrable_fderiv_mul hyS hy₁ hu hu₁ 1 I).2

/-- **The Coulomb condition is orthogonality to the gauge directions.** A `C¹` field
`y ∈ H¹(ℂ)⁴` satisfying the gauge-fixing condition `d₀* y = 0`, such as an element of the kernel
of `L_x` (`TauCeti.Vortex.gaugeAdjoint_eq_zero_of_mem_gaugeFixedKernel`), is `L²`-orthogonal to
the infinitesimal gauge transformation `d₀ u` of every `C¹` phase `u ∈ H¹(ℂ)`:
`∫ ⟪d₀ u, y⟫ = ∫ u d₀* y = 0`. -/
theorem integral_inner_gaugeDirection_eq_zero_of_gaugeAdjoint_eq_zero (hy₁ : ContDiff ℝ 1 y)
    (hyc : ∀ z, gaugeAdjoint x y z = 0) (hyS : y ∈ sobolevFields 1)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    ∫ z, ⟪gaugeDirection x u z, y z⟫ = 0 := by
  have hc := integrable_mul_and_integrable_fderiv_mul hyS hy₁ hu hu₁
  rw [← integral_mul_gaugeAdjoint_of_integrable (hy₁.differentiable one_ne_zero)
    (hu₁.differentiable one_ne_zero) (hc 0 1).1 (hc 1 I).1 (hc 0 1).2 (hc 1 I).2]
  simp only [hyc, mul_zero, integral_zero]

/-- The pairing of the rotation `J d₀ u` of a gauge direction with the kernel is integrable. -/
theorem integrable_inner_variationComplexStructure_gaugeDirection_of_mem_gaugeFixedKernel
    (hy : y ∈ gaugeFixedKernel x) (hyS : y ∈ sobolevFields 1)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    Integrable (fun z ↦ ⟪variationComplexStructure (gaugeDirection x u z), y z⟫) := by
  have hJ := variationComplexStructure_comp_mem_gaugeFixedKernel hy
  simp_rw [inner_variationComplexStructure_left]
  exact (integrable_inner_gaugeDirection_of_gaugeAdjoint_eq_zero
    ((mem_gaugeFixedKernel.1 hJ).1.of_le one_le_two)
    (gaugeAdjoint_eq_zero_of_mem_gaugeFixedKernel hJ)
    (variationComplexStructure_comp_mem_sobolevFields hyS) hu hu₁).neg

/-- **The kernel is orthogonal to the rotated gauge directions.** An element `y` of the kernel of
`L_x` lying in `H¹(ℂ)⁴` is `L²`-orthogonal to `J d₀ u` for every `C¹` phase `u ∈ H¹(ℂ)`: `J` is
skew-adjoint and preserves the kernel, so `∫ ⟪J d₀ u, y⟫ = -∫ ⟪d₀ u, J y⟫ = 0`. -/
theorem integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel
    (hy : y ∈ gaugeFixedKernel x) (hyS : y ∈ sobolevFields 1)
    (hu : u ∈ realSobolevFunctions ℂ 1 2) (hu₁ : ContDiff ℝ 1 u) :
    ∫ z, ⟪variationComplexStructure (gaugeDirection x u z), y z⟫ = 0 := by
  have hJ := variationComplexStructure_comp_mem_gaugeFixedKernel hy
  simp_rw [inner_variationComplexStructure_left]
  rw [integral_neg, integral_inner_gaugeDirection_eq_zero_of_gaugeAdjoint_eq_zero
    ((mem_gaugeFixedKernel.1 hJ).1.of_le one_le_two)
    (gaugeAdjoint_eq_zero_of_mem_gaugeFixedKernel hJ)
    (variationComplexStructure_comp_mem_sobolevFields hyS) hu hu₁, neg_zero]

end Orthogonal

/-! ### The projection onto the kernel -/

/-- `starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add`, for a given proof that the
variation is square integrable. -/
private theorem starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add_of_memLp
    (hx : ContDiff ℝ ∞ x)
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
  have hκ₁ : ContDiff ℝ 1 κ := (mem_gaugeFixedKernel.1 hκ).1.of_le one_le_two
  have hκc := gaugeAdjoint_eq_zero_of_mem_gaugeFixedKernel hκ
  rw [integral_congr_ae hae, integral_add
      (integrable_inner_gaugeDirection_of_gaugeAdjoint_eq_zero hκ₁ hκc (hκS 1) hu₁ hu₁c)
      (integrable_inner_variationComplexStructure_gaugeDirection_of_mem_gaugeFixedKernel hκ
        (hκS 1) hu₂ hu₂c),
    integral_inner_gaugeDirection_eq_zero_of_gaugeAdjoint_eq_zero hκ₁ hκc (hκS 1) hu₁ hu₁c,
    integral_inner_variationComplexStructure_gaugeDirection_eq_zero_of_mem_gaugeFixedKernel hκ
      (hκS 1) hu₂ hu₂c, add_zero]

/-- **The projection onto the kernel removes the gauge directions.** Let `x` be a smooth field
whose coordinates have bounded derivatives of every order, `y` an element of the kernel of `L_x`,
and `u₁`, `u₂` two `C¹` phases in `H¹(ℂ)`. The `L²`-orthogonal projection onto the weak kernel of
`L_x` sends the class of `y + d₀ u₁ + J d₀ u₂` to the class of `y`. -/
theorem starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add (hx : ContDiff ℝ ∞ x)
    (hbound : ∀ i n, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ x z i) z‖ ≤ C)
    (hy : y ∈ gaugeFixedKernel x) {u₁ u₂ : ℂ → ℝ} (hu₁ : u₁ ∈ realSobolevFunctions ℂ 1 2)
    (hu₁c : ContDiff ℝ 1 u₁) (hu₂ : u₂ ∈ realSobolevFunctions ℂ 1 2) (hu₂c : ContDiff ℝ 1 u₂) :
    (weakGaugeFixedKernel x).starProjection
        ((memLp_add_gaugeDirection_add
          (memLp_piLp_iff.2 fun i ↦ (hbound i 0).elim fun C hC ↦ memLp_top_of_bound
            ((EuclideanSpace.proj i).continuous.comp hx.continuous).aestronglyMeasurable C
            (.of_forall fun z ↦ by simpa using hC z))
          (memLp_of_mem_gaugeFixedKernel hy) hu₁ hu₁c hu₂ hu₂c).toLp _) =
      gaugeFixedKernelToLp x ⟨y, hy⟩ :=
  starProjection_weakGaugeFixedKernel_toLp_add_gaugeDirection_add_of_memLp hx hbound hy hu₁ hu₁c
    hu₂ hu₂c _

end TauCeti.Vortex
