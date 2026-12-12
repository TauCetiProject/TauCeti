/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import TauCeti.Dynamics.Flow.Interval
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.ODE.Gronwall.LogLipschitz
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Planar
import TauCeti.Analysis.PDE.Incompressible.VolumePreservation
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.MeasureTheory.Function.EssSup.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.PosLog

/-!
# Uniqueness of Lagrangian vorticities in the plane

Let `ω₀` be a scalar vorticity in an oriented Euclidean plane. A *Lagrangian* evolution of `ω₀`
on `[a, b]` is a family of vorticities `ω t` together with a flow `φ` of their Biot–Savart
velocities `u t = ω t ⋆ K` such that the vorticity is carried by the flow:
`ω t (φ t x) = ω₀ x` for almost every `x`. These are the solutions of the two-dimensional Euler
equations in vorticity form that Yudovich's theory constructs. This file proves that, for
vorticities bounded in `L¹ ∩ L^∞` whose velocities are continuous in time at each point, a
Lagrangian evolution is determined by `ω₀`: two of them have the same flow on `[a, b]`
(`Orientation.eqOn_of_isFlowOn_convolution_biotSavartKernel`) and the same vorticity at each time
(`Orientation.ae_eq_of_isFlowOn_convolution_biotSavartKernel`).

Since each time map preserves area, the velocity can be written in Lagrangian coordinates,
`u t p = ∫ ω₀ x K (p - φ t x) dx`
(`Orientation.convolution_biotSavartKernel_eq_integral_comp`, the Biot–Savart case of
`MeasureTheory.MeasurePreserving.convolution_eq_integral_comp`).

At a single time, two vorticities carried from `ω₀` by area-preserving maps `φ₁` and `φ₂` have
velocities whose difference along the two families of positions, in the mean weighted by `|ω₀|`,
is at most `14 (A + M) (A + 1) ℓ(D)`, where `D = ∫ |ω₀ x| ‖φ₁ x - φ₂ x‖ dx`
(`Orientation.lintegral_enorm_mul_edist_convolution_biotSavartKernel_le`). This stability estimate
drives the uniqueness argument below. Its uniform counterpart: if `φ₁` and `φ₂` lie within `δ` of
each other everywhere, then the two velocities differ by at most `26 (A + M) ℓ(δ)` at every point
(`Orientation.norm_convolution_biotSavartKernel_sub_le_of_dist_le`). This drives the construction
of Yudovich's solutions by Picard iteration
(`TauCeti.Analysis.PDE.Incompressible.Yudovich.Existence`).

## The argument

Let `(ω₁, φ₁)` and `(ω₂, φ₂)` be two Lagrangian evolutions of `ω₀`, with `‖ωᵢ t‖₁ ≤ A` and
`|ωᵢ t| ≤ M`, and let

`D t = ∫ |ω₀ x| ‖φ₁ t x - φ₂ t x‖ dx`

be the mean distance of the two flows, weighted by the initial vorticity. It is finite and
continuous in time (`TauCeti.IsFlowOn.continuousOn_integral_norm_mul_dist`). Along each
trajectory, `‖φ₁ t x - φ₂ t x‖ ≤ ∫ₐᵗ ‖u₁ s (φ₁ s x) - u₂ s (φ₂ s x)‖ ds`, and averaging against
`|ω₀|` gives the same bound for `D t` (`TauCeti.IsFlowOn.ofReal_integral_norm_mul_dist_le`).
Split the integrand at
`u₁ s (φ₂ s x)`:

* `‖u₁ s (φ₁ s x) - u₁ s (φ₂ s x)‖ ≤ C ℓ(‖φ₁ s x - φ₂ s x‖)`, since `u₁ s` is log-Lipschitz,
  with `C = 7 (A + M)` and `ℓ(r) = r (1 + log⁺ r⁻¹)`;
* in Lagrangian coordinates `u₁ s p - u₂ s p = ∫ ω₀ y (K (p - φ₁ s y) - K (p - φ₂ s y)) dy`.
  Integrating against `|ω₀|` at `p = φ₂ s x`, exchanging the two integrals and returning to
  Eulerian coordinates for `ω₂ s` bounds this term by the weighted variation of the kernel
  (`Orientation.integral_norm_mul_norm_biotSavartKernel_sub_le`), again `C ℓ(‖φ₁ s y - φ₂ s y‖)`
  after integration against `|ω₀ y|`.

The modulus `ℓ` is not concave, but `ℓ(r) ≤ (1 - log ε) (r + ε)` for `ε ∈ (0, 1]`
(`Real.mul_one_add_posLog_inv_le`), and the choice `ε = min (D s) 1` gives
`∫ |ω₀| ℓ(‖φ₁ s - φ₂ s‖) ≤ (A + 1) ℓ(D s)`
(`MeasureTheory.Integrable.lintegral_enorm_mul_ofReal_mul_one_add_posLog_inv_le`). Hence
`D t ≤ ∫ₐᵗ 2 C (A + 1) ℓ(D s) ds`, and Osgood's lemma
(`TauCeti.eqOn_zero_of_le_integral_mul_one_add_posLog_inv`) gives `D = 0`. Then the two velocities
agree, so the flows agree by uniqueness of the flow of a log-Lipschitz field, and the vorticities
agree because the time maps preserve area.

## References

* C. Marchioro and M. Pulvirenti, *Mathematical Theory of Incompressible Nonviscous Fluids*,
  Springer (1994), Chapter 2: the Lagrangian formulation of Yudovich's theorem and the stability
  estimate for the mean distance of two flows.
* G. Crippa and G. Stefani, *An elementary proof of existence and uniqueness for the Euler flow
  in localized Yudovich spaces*, Calc. Var. Partial Differential Equations 63 (2024).
-/

public section

noncomputable section

open ContinuousLinearMap Function MeasureTheory Metric Set Real
open scoped Convolution ENNReal

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2)] [MeasurableSpace E] [BorelSpace E] (o : Orientation ℝ E (Fin 2))

/-- **The velocity in Lagrangian coordinates.** Let `φ` preserve area and carry the vorticity `ω₀`
to `ω`, in the sense that `ω (φ x) = ω₀ x` for almost every `x`. Then the velocity of `ω` is
`(K ⋆ ω) p = ∫ ω₀ x K (p - φ x) dx`: each particle contributes from its current position `φ x`
with the vorticity it carries. -/
theorem convolution_biotSavartKernel_eq_integral_comp {ω ω₀ : E → ℝ} {φ : E → E}
    (hφ : MeasurePreserving φ) (hω : AEStronglyMeasurable ω) (h : ω ∘ φ =ᵐ[volume] ω₀) (p : E) :
    (ω ⋆[lsmul ℝ ℝ] o.biotSavartKernel) p = ∫ x, ω₀ x • o.biotSavartKernel (p - φ x) := by
  simpa only [lsmul_apply] using hφ.convolution_eq_integral_comp (lsmul ℝ ℝ) hω
    o.measurable_biotSavartKernel.aestronglyMeasurable h p

section Uniqueness

variable {ω₀ ω₁ ω₂ : E → ℝ} {φ₁ φ₂ : E → E} {A M : ℝ}

/-- The weighted variation of the kernel, in `ℝ≥0∞` and with both kernels reflected:
`∫ |ω z| ‖K (z - x) - K (z - y)‖ dz ≤ 7 (A + M) ℓ(‖x - y‖)`. -/
private lemma lintegral_enorm_mul_enorm_biotSavartKernel_sub_le {ω : E → ℝ} (hω : Integrable ω)
    (hA : ∫ z, ‖ω z‖ ≤ A) (hM : ∀ᵐ z, ‖ω z‖ ≤ M) (x y : E) :
    ∫⁻ z, ‖ω z‖ₑ * ‖o.biotSavartKernel (z - x) - o.biotSavartKernel (z - y)‖ₑ ≤
      ENNReal.ofReal (7 * (A + M) * (dist x y * (1 + log⁺ (dist x y)⁻¹))) := by
  have hint : Integrable fun z ↦
      ‖ω z‖ * ‖o.biotSavartKernel (x - z) - o.biotSavartKernel (y - z)‖ :=
    ((o.convolutionExistsAt_biotSavartKernel hω hM x).integrable.sub
      (o.convolutionExistsAt_biotSavartKernel hω hM y).integrable).norm.congr
      (.of_forall fun z ↦ by simp only [lsmul_apply, Pi.sub_apply, ← smul_sub, norm_smul])
  have hℓ : 0 ≤ dist x y * (1 + log⁺ (dist x y)⁻¹) := mul_one_add_posLog_inv_nonneg dist_nonneg
  calc ∫⁻ z, ‖ω z‖ₑ * ‖o.biotSavartKernel (z - x) - o.biotSavartKernel (z - y)‖ₑ
      = ENNReal.ofReal
          (∫ z, ‖ω z‖ * ‖o.biotSavartKernel (x - z) - o.biotSavartKernel (y - z)‖) := by
        rw [MeasureTheory.ofReal_integral_norm_mul_eq_lintegral_eNorm_mul hint
          (.of_forall fun _ ↦ norm_nonneg _)]
        refine lintegral_congr fun z ↦ ?_
        rw [← neg_sub z x, ← neg_sub z y]
        simp only [ofReal_norm, biotSavartKernel_neg, neg_sub_neg, eNorm_sub_rev]
    _ ≤ ENNReal.ofReal (7 * (A + M) * (dist x y * (1 + log⁺ (dist x y)⁻¹))) :=
        ENNReal.ofReal_le_ofReal ((o.integral_norm_mul_norm_biotSavartKernel_sub_le hω hM x y).trans
          (mul_le_mul_of_nonneg_right (by linarith) hℓ))

/-- The velocities of two vorticities carried from `ω₀` by area-preserving maps `φ₁` and `φ₂`
differ at `p` by at most `∫ |ω₀ x| ‖K (p - φ₁ x) - K (p - φ₂ x)‖ dx`. -/
private lemma enorm_convolution_biotSavartKernel_sub_le (hφ₁ : MeasurePreserving φ₁)
    (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁) (hω₂ : Integrable ω₂)
    (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M) (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M) (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀)
    (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀) (p : E) :
    ‖(ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) p - (ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) p‖ₑ ≤
      ∫⁻ x, ‖ω₀ x‖ₑ * ‖o.biotSavartKernel (p - φ₁ x) - o.biotSavartKernel (p - φ₂ x)‖ₑ := by
  have hint {ω : E → ℝ} {φ : E → E} (hφ : MeasurePreserving φ) (hω : Integrable ω)
      (hM : ∀ᵐ z, ‖ω z‖ ≤ M) (h : ω ∘ φ =ᵐ[volume] ω₀) :
      Integrable fun x ↦ ω₀ x • o.biotSavartKernel (p - φ x) :=
    (hφ.integrable_comp_of_integrable
      (o.convolutionExistsAt_biotSavartKernel hω hM p).integrable).congr (by
        filter_upwards [h] with x hx
        simp only [Function.comp_apply, lsmul_apply] at hx ⊢
        rw [hx])
  rw [o.convolution_biotSavartKernel_eq_integral_comp hφ₁ hω₁.aestronglyMeasurable h₁,
    o.convolution_biotSavartKernel_eq_integral_comp hφ₂ hω₂.aestronglyMeasurable h₂,
    ← integral_sub (hint hφ₁ hω₁ hM₁ h₁) (hint hφ₂ hω₂ hM₂ h₂)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun x ↦ ?_))
  rw [← smul_sub, eNorm_smul]

/-- The two velocities at the same positions `φ₂ x`, in the mean weighted by `|ω₀|`: write them in
Lagrangian coordinates, exchange the two integrals, and return to Eulerian coordinates for `ω₂`.
The result is at most `∫ |ω₀ x| C ℓ(‖φ₁ x - φ₂ x‖) dx`, with `C = 7 (A + M)`. -/
private lemma lintegral_enorm_mul_edist_convolution_comp_le (hφ₁ : MeasurePreserving φ₁)
    (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁) (hω₂ : Integrable ω₂)
    (hA₂ : ∫ z, ‖ω₂ z‖ ≤ A) (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M) (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M)
    (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀) (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀) :
    ∫⁻ y, ‖ω₀ y‖ₑ * edist ((ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₂ y))
        ((ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₂ y)) ≤
      ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal
        (7 * (A + M) * (dist (φ₁ x) (φ₂ x) * (1 + log⁺ (dist (φ₁ x) (φ₂ x))⁻¹))) := by
  have hm₁ := hφ₁.measurable
  have hm₂ := hφ₂.measurable
  have hω₀ : AEMeasurable fun x ↦ ‖ω₀ x‖ₑ :=
    ((hω₁.aestronglyMeasurable.comp_measurePreserving hφ₁).congr h₁).eNorm
  have hK : Measurable fun q : E × E ↦
      ‖o.biotSavartKernel (φ₂ q.1 - φ₁ q.2) - o.biotSavartKernel (φ₂ q.1 - φ₂ q.2)‖ₑ := by
    fun_prop
  calc _ ≤ ∫⁻ y, ‖ω₀ y‖ₑ * ∫⁻ x, ‖ω₀ x‖ₑ *
          ‖o.biotSavartKernel (φ₂ y - φ₁ x) - o.biotSavartKernel (φ₂ y - φ₂ x)‖ₑ := by
        refine lintegral_mono fun y ↦ mul_le_mul_right ?_ _
        rw [edist_dist, dist_eq_norm, ofReal_norm]
        exact o.enorm_convolution_biotSavartKernel_sub_le hφ₁ hφ₂ hω₁ hω₂ hM₁ hM₂ h₁ h₂ _
    _ = ∫⁻ x, ‖ω₀ x‖ₑ * ∫⁻ y, ‖ω₀ y‖ₑ *
          ‖o.biotSavartKernel (φ₂ y - φ₁ x) - o.biotSavartKernel (φ₂ y - φ₂ x)‖ₑ := by
        rw [lintegral_congr fun y ↦ (lintegral_const_mul' _ _ eNorm_ne_top).symm,
          lintegral_lintegral_swap ((hω₀.comp_fst).mul ((hω₀.comp_snd).mul hK.aemeasurable))]
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]
        exact lintegral_congr fun y ↦ mul_left_comm _ _ _
    _ ≤ _ := by
        refine lintegral_mono fun x ↦ mul_le_mul_right ?_ _
        -- Eulerian coordinates for `ω₂`: `z = φ₂ y`.
        have hg : AEMeasurable (fun z ↦ ‖ω₂ z‖ₑ *
            ‖o.biotSavartKernel (z - φ₁ x) - o.biotSavartKernel (z - φ₂ x)‖ₑ) :=
          hω₂.aestronglyMeasurable.eNorm.mul (by fun_prop)
        calc ∫⁻ y, ‖ω₀ y‖ₑ *
              ‖o.biotSavartKernel (φ₂ y - φ₁ x) - o.biotSavartKernel (φ₂ y - φ₂ x)‖ₑ
            = ∫⁻ z, ‖ω₂ z‖ₑ *
                ‖o.biotSavartKernel (z - φ₁ x) - o.biotSavartKernel (z - φ₂ x)‖ₑ := by
              rw [← hφ₂.lintegral_comp' hg]
              refine lintegral_congr_ae (h₂.mono fun y hy ↦ ?_)
              simp only [Function.comp_apply] at hy
              simp only [hy]
          _ ≤ _ := o.lintegral_enorm_mul_enorm_biotSavartKernel_sub_le hω₂ hA₂ hM₂ _ _

/-- **The stability estimate at one time.** For two vorticities carried from `ω₀` by
area-preserving maps `φ₁` and `φ₂`, the velocities along the two families of positions differ,
in the mean weighted by `|ω₀|`, by at most `2 ∫ |ω₀ x| C ℓ(‖φ₁ x - φ₂ x‖) dx`, with
`C = 7 (A + M)`. -/
private lemma lintegral_enorm_mul_edist_convolution_le_two_mul (hφ₁ : MeasurePreserving φ₁)
    (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁) (hω₂ : Integrable ω₂)
    (hA₁ : ∫ z, ‖ω₁ z‖ ≤ A) (hA₂ : ∫ z, ‖ω₂ z‖ ≤ A) (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M)
    (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M) (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀) (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀) :
    ∫⁻ x, ‖ω₀ x‖ₑ * edist ((ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₁ x))
        ((ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₂ x)) ≤
      2 * ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal
        (7 * (A + M) * (dist (φ₁ x) (φ₂ x) * (1 + log⁺ (dist (φ₁ x) (φ₂ x))⁻¹))) := by
  set u₁ := ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel
  set u₂ := ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel
  set ℓ : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal
    (7 * (A + M) * (dist (φ₁ x) (φ₂ x) * (1 + log⁺ (dist (φ₁ x) (φ₂ x))⁻¹)))
  have hm₁ := hφ₁.measurable
  have hm₂ := hφ₂.measurable
  have hℓ : AEMeasurable fun x ↦ ‖ω₀ x‖ₑ * ℓ x :=
    ((hω₁.aestronglyMeasurable.comp_measurePreserving hφ₁).congr h₁).eNorm.mul (by fun_prop)
  -- Split at `u₁ (φ₂ x)`. The velocity `u₁` at the two positions: the log-Lipschitz bound.
  have h1 (x : E) : edist (u₁ (φ₁ x)) (u₁ (φ₂ x)) ≤ ℓ x := by
    rw [edist_dist, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ((o.norm_convolution_biotSavartKernel_sub_le hω₁ hM₁ _ _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (mul_one_add_posLog_inv_nonneg dist_nonneg)))
  calc ∫⁻ x, ‖ω₀ x‖ₑ * edist (u₁ (φ₁ x)) (u₂ (φ₂ x))
      ≤ ∫⁻ x, (‖ω₀ x‖ₑ * ℓ x + ‖ω₀ x‖ₑ * edist (u₁ (φ₂ x)) (u₂ (φ₂ x))) :=
        lintegral_mono fun x ↦ by
          rw [← mul_add]
          exact mul_le_mul_right ((edist_triangle _ (u₁ (φ₂ x)) _).trans
            (add_le_add (h1 x) le_rfl)) _
    _ = (∫⁻ x, ‖ω₀ x‖ₑ * ℓ x) + ∫⁻ x, ‖ω₀ x‖ₑ * edist (u₁ (φ₂ x)) (u₂ (φ₂ x)) :=
        lintegral_add_left' hℓ _
    _ ≤ 2 * ∫⁻ x, ‖ω₀ x‖ₑ * ℓ x := by
        rw [two_mul]
        exact add_le_add le_rfl
          (o.lintegral_enorm_mul_edist_convolution_comp_le hφ₁ hφ₂ hω₁ hω₂ hA₂ hM₁ hM₂ h₁ h₂)

/-- **The stability estimate at one time.** Let `ω₁` and `ω₂` be vorticities bounded in `L¹` by
`A` and in `L^∞` by `M`, carried from `ω₀` by area-preserving maps `φ₁` and `φ₂`:
`ωᵢ (φᵢ x) = ω₀ x` for almost every `x`. With the mean distance
`D = ∫ |ω₀ x| ‖φ₁ x - φ₂ x‖ dx` of the two families of positions, the velocities `uᵢ = ωᵢ ⋆ K`
along them differ, in the mean weighted by `|ω₀|`, by
`∫ |ω₀ x| ‖u₁ (φ₁ x) - u₂ (φ₂ x)‖ dx ≤ 14 (A + M) (A + 1) ℓ(D)`, with `ℓ(r) = r (1 + log⁺ r⁻¹)`.
This is the estimate behind the uniqueness of Lagrangian solutions. -/
theorem lintegral_enorm_mul_edist_convolution_biotSavartKernel_le (hφ₁ : MeasurePreserving φ₁)
    (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁) (hω₂ : Integrable ω₂)
    (hA₁ : ∫ z, ‖ω₁ z‖ ≤ A) (hA₂ : ∫ z, ‖ω₂ z‖ ≤ A) (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M)
    (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M) (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀) (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀)
    (hint : Integrable fun x ↦ ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x)) :
    ∫⁻ x, ‖ω₀ x‖ₑ * edist ((ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₁ x))
        ((ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₂ x)) ≤
      ENNReal.ofReal (14 * (A + M) * (A + 1) * ((∫ x, ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x)) *
        (1 + log⁺ (∫ x, ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x))⁻¹))) := by
  set D := ∫ x, ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x)
  have hm₁ := hφ₁.measurable
  have hm₂ := hφ₂.measurable
  -- `ω₀` is `ω₁` pulled back along the area-preserving map `φ₁`.
  have hω₀ : Integrable ω₀ := (hφ₁.integrable_comp_of_integrable hω₁).congr h₁
  have hA₀ : ∫ x, ‖ω₀ x‖ ≤ A := by
    have hmap := integral_map (μ := volume) hφ₁.aemeasurable (f := fun y ↦ ‖ω₁ y‖)
      (by rw [hφ₁.map_eq]; exact hω₁.aestronglyMeasurable.norm)
    rw [hφ₁.map_eq] at hmap
    exact (integral_congr_ae (h₁.fun_comp norm)).symm.trans_le (hmap.symm.trans_le hA₁)
  have hD₀ : 0 ≤ D := integral_nonneg fun _ ↦ by positivity
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA₀
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le hM₁
  have hC : 0 ≤ 7 * (A + M) := by positivity
  have hDl : ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal (dist (φ₁ x) (φ₂ x)) = ENNReal.ofReal D :=
    (MeasureTheory.ofReal_integral_norm_mul_eq_lintegral_eNorm_mul hint
      (.of_forall fun _ ↦ dist_nonneg)).symm
  have hJ := hω₀.lintegral_enorm_mul_ofReal_mul_one_add_posLog_inv_le
    (δ := fun x ↦ dist (φ₁ x) (φ₂ x)) hA₀ (by fun_prop) (fun _ ↦ dist_nonneg) hD₀ hDl
  calc _ ≤ 2 * ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal
          (7 * (A + M) * (dist (φ₁ x) (φ₂ x) * (1 + log⁺ (dist (φ₁ x) (φ₂ x))⁻¹))) :=
        o.lintegral_enorm_mul_edist_convolution_le_two_mul hφ₁ hφ₂ hω₁ hω₂ hA₁ hA₂ hM₁ hM₂ h₁ h₂
    _ = 2 * ENNReal.ofReal (7 * (A + M)) * ∫⁻ x, ‖ω₀ x‖ₑ *
          ENNReal.ofReal (dist (φ₁ x) (φ₂ x) * (1 + log⁺ (dist (φ₁ x) (φ₂ x))⁻¹)) := by
        rw [mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_mul hC]; ring
    _ ≤ 2 * ENNReal.ofReal (7 * (A + M)) * ENNReal.ofReal ((A + 1) * (D * (1 + log⁺ D⁻¹))) := by
        gcongr
    _ = ENNReal.ofReal (14 * (A + M) * (A + 1) * (D * (1 + log⁺ D⁻¹))) := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul
          (by positivity)]
        ring_nf

/-- The norm of the Biot–Savart kernel has integral `R` over the ball of radius `R` about its
pole, as a lower integral. -/
private lemma lintegral_indicator_ball_enorm_biotSavartKernel (p : E) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ z, (ball p R).indicator (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) z = ENNReal.ofReal R := by
  rw [lintegral_indicator measurableSet_ball,
    ← ofReal_integral_norm_eq_lintegral_eNorm (o.integrableOn_biotSavartKernel_sub_ball p R),
    o.integral_norm_biotSavartKernel_sub_ball p hR]

/-- Integrated against the weight `|ω₀|` carried by an area-preserving map `φ` to a vorticity
bounded by `M`, the kernel `‖K (p - ·)‖` on the ball of radius `R` about `p` contributes at most
`M R`. -/
private lemma lintegral_enorm_mul_indicator_ball_le {ω : E → ℝ} {φ : E → E}
    (hφ : MeasurePreserving φ) (hM : ∀ᵐ z, ‖ω z‖ ≤ M) (h : ω ∘ φ =ᵐ[volume] ω₀) (p : E)
    {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ x, ‖ω₀ x‖ₑ * (ball p R).indicator (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) (φ x) ≤
      ENNReal.ofReal (M * R) := by
  have hM' : ∀ᵐ x, ‖ω₀ x‖ₑ ≤ ENNReal.ofReal M := by
    filter_upwards [hφ.quasiMeasurePreserving.ae hM, h] with x hx hx'
    rw [← hx', comp_apply, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hx
  have hg : Measurable fun z ↦ (ball p R).indicator (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) z :=
    (by fun_prop : Measurable fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ).indicator measurableSet_ball
  calc _ ≤ ∫⁻ x, ENNReal.ofReal M *
          (ball p R).indicator (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) (φ x) :=
        lintegral_mono_ae (hM'.mono fun x hx ↦ by gcongr)
    _ = ENNReal.ofReal M * ENNReal.ofReal R := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hφ.lintegral_comp hg,
          o.lintegral_indicator_ball_enorm_biotSavartKernel p hR]
    _ = ENNReal.ofReal (M * R) := (ENNReal.ofReal_mul (nonneg_of_ae_abs_le hM)).symm


omit [MeasurableSpace E] [BorelSpace E] in
/-- A pointwise bound for the kernel at two positions `z` and `z'` at distance at most `δ > 0`.
Near the pole, where `z` lies within `2δ` of `p`, both kernels are kept, and `z'` lies within
`3δ` of `p`. Away from it the difference is at most three times that of the kernels centred at
`p` and at a fixed point `p - d` with `‖d‖ = δ`. -/
private lemma enorm_biotSavartKernel_sub_le_indicator {p z z' d : E} {δ : ℝ} (hδ : 0 < δ)
    (hd : ‖d‖ = δ) (hzz' : dist z z' ≤ δ) :
    ‖o.biotSavartKernel (p - z) - o.biotSavartKernel (p - z')‖ₑ ≤
      (ball p (2 * δ)).indicator (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) z +
        (ball p (3 * δ)).indicator (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) z' +
        3 * ‖o.biotSavartKernel (z - p) - o.biotSavartKernel (z - (p - d))‖ₑ := by
  by_cases hz : z ∈ ball p (2 * δ)
  · have hz' : z' ∈ ball p (3 * δ) := by
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z' z p, dist_comm z z']
    rw [indicator_of_mem hz, indicator_of_mem hz']
    exact eNorm_sub_le.trans le_self_add
  · rw [indicator_of_notMem hz, zero_add]
    refine le_add_left ?_
    -- Away from the pole, compare with the kernels centred at `p` and at `p - d`.
    set a := p - z
    have ha : 2 * δ ≤ ‖a‖ := by
      rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hz
      exact hz
    have hab : ‖a - (p - z')‖ ≤ δ := by
      rw [sub_sub_sub_cancel_left, ← dist_eq_norm, dist_comm]
      exact hzz'
    have ha0 : 0 < ‖a‖ := by linarith
    have had : ‖a - d‖ ≤ 3 / 2 * ‖a‖ := by linarith [norm_sub_le a d]
    have had0 : 0 < ‖a - d‖ := by linarith [norm_sub_norm_le a d]
    have h1 := o.norm_biotSavartKernel_sub_le (a := a) (b := p - z') (by linarith)
    have h2 := o.norm_biotSavartKernel_sub_biotSavartKernel (norm_pos_iff.1 ha0)
      (norm_pos_iff.1 had0)
    rw [sub_sub_cancel, hd] at h2
    have h3 : ‖o.biotSavartKernel (z - p) - o.biotSavartKernel (z - (p - d))‖ =
        ‖o.biotSavartKernel a - o.biotSavartKernel (a - d)‖ := by
      have e₁ : z - p = -a := (neg_sub p z).symm
      have e₂ : z - (p - d) = -(a - d) := by simp only [a]; abel
      rw [e₁, e₂, o.biotSavartKernel_neg, o.biotSavartKernel_neg, ← norm_neg]
      congr 1
      abel
    have hreal : ‖o.biotSavartKernel a - o.biotSavartKernel (p - z')‖ ≤
        3 * ‖o.biotSavartKernel (z - p) - o.biotSavartKernel (z - (p - d))‖ := by
      rw [h3, h2]
      refine h1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc ‖a - (p - z')‖ ≤ δ := hab
        _ = 3 * (δ / (2 * π * (‖a‖ * ‖a - d‖))) * (2 * π * (‖a‖ * ‖a - d‖)) / 3 := by
          field_simp
        _ ≤ 3 * (δ / (2 * π * (‖a‖ * ‖a - d‖))) * (π * ‖a‖ ^ 2) := by
          rw [div_le_iff₀ three_pos]
          have : 0 ≤ 3 * (δ / (2 * π * (‖a‖ * ‖a - d‖))) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left had (by positivity : 0 ≤ 2 * π * ‖a‖)]
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul three_pos.le]
    exact ENNReal.ofReal_le_ofReal hreal

/-- The arithmetic that collects the three contributions to the kernel difference at displaced
positions: `M (2 δ) + M (3 δ) + 3 · 7 (A + M) ℓ(δ) ≤ 26 (A + M) ℓ(δ)`, since `δ ≤ ℓ(δ)`. -/
private lemma ofReal_add_add_mul_le (hA : 0 ≤ A) (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 ≤ δ) :
    ENNReal.ofReal (M * (2 * δ)) + ENNReal.ofReal (M * (3 * δ)) +
        3 * ENNReal.ofReal (7 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) ≤
      ENNReal.ofReal (26 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) := by
  have hℓ : δ ≤ δ * (1 + log⁺ δ⁻¹) :=
    le_mul_of_one_le_right hδ (le_add_of_nonneg_right posLog_nonneg)
  have hX : 0 ≤ 7 * (A + M) * (δ * (1 + log⁺ δ⁻¹)) :=
    mul_nonneg (by linarith) (mul_one_add_posLog_inv_nonneg hδ)
  rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul three_pos.le,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [mul_le_mul_of_nonneg_left hℓ hM, mul_nonneg hA (mul_one_add_posLog_inv_nonneg hδ)]

/-- **The kernels at displaced positions.** Let `φ₁` and `φ₂` be area-preserving maps carrying
`ω₀` to vorticities `ω₁` and `ω₂` bounded by `M`, with `∫ |ω₁| ≤ A`, and let them move no
particle apart by more than `δ`: `dist (φ₁ x) (φ₂ x) ≤ δ` for every `x`. Then at every point `p`,
`∫ |ω₀ x| ‖K (p - φ₁ x) - K (p - φ₂ x)‖ dx ≤ 26 (A + M) ℓ(δ)`, with `ℓ(r) = r (1 + log⁺ r⁻¹)`. -/
theorem lintegral_enorm_mul_enorm_biotSavartKernel_sub_le_of_dist_le
    (hφ₁ : MeasurePreserving φ₁) (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁)
    (hA₁ : ∫ z, ‖ω₁ z‖ ≤ A) (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M) (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M)
    (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀) (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀)
    {δ : ℝ} (hδ : ∀ x, dist (φ₁ x) (φ₂ x) ≤ δ) (p : E) :
    ∫⁻ x, ‖ω₀ x‖ₑ * ‖o.biotSavartKernel (p - φ₁ x) - o.biotSavartKernel (p - φ₂ x)‖ₑ ≤
      ENNReal.ofReal (26 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) := by
  have hδ₀ : 0 ≤ δ := dist_nonneg.trans (hδ 0)
  rcases hδ₀.eq_or_lt with rfl | hδ₀
  · -- The two maps agree, and so do the kernels.
    refine le_of_eq_of_le (lintegral_eq_zero_of_ae_eq_zero (.of_forall fun x ↦ ?_)) zero_le
    simp [dist_le_zero.1 (hδ x)]
  have := Module.nontrivial_of_finrank_eq_succ (Fact.out : Module.finrank ℝ E = 2)
  obtain ⟨d, hd⟩ := exists_norm_eq E hδ₀.le
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA₁
  have hm₁ := hφ₁.measurable
  have hω₀ : AEMeasurable fun x ↦ ‖ω₀ x‖ₑ :=
    ((hω₁.aestronglyMeasurable.comp_measurePreserving hφ₁).congr h₁).eNorm
  set T : E → ℝ≥0∞ := fun z ↦ ‖o.biotSavartKernel (z - p) - o.biotSavartKernel (z - (p - d))‖ₑ
  have hT : Measurable T := by fun_prop
  -- The far part, in Eulerian coordinates for `ω₁`.
  have h3 : ∫⁻ x, ‖ω₀ x‖ₑ * T (φ₁ x) ≤
      ENNReal.ofReal (7 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) := by
    have hg : AEMeasurable fun z ↦ ‖ω₁ z‖ₑ * T z :=
      hω₁.aestronglyMeasurable.eNorm.mul hT.aemeasurable
    rw [lintegral_congr_ae (h₁.mono fun x hx ↦ by rw [← hx, Function.comp_apply]),
      hφ₁.lintegral_comp' (f := fun z ↦ ‖ω₁ z‖ₑ * T z) hg]
    simpa [hd] using o.lintegral_enorm_mul_enorm_biotSavartKernel_sub_le hω₁ hA₁ hM₁ p (p - d)
  calc _ ≤ ∫⁻ x, (‖ω₀ x‖ₑ * (ball p (2 * δ)).indicator
          (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) (φ₁ x) +
        ‖ω₀ x‖ₑ * (ball p (3 * δ)).indicator (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) (φ₂ x) +
        3 * (‖ω₀ x‖ₑ * T (φ₁ x))) := lintegral_mono fun x ↦ by
          rw [mul_left_comm, ← mul_add, ← mul_add]
          gcongr
          exact o.enorm_biotSavartKernel_sub_le_indicator hδ₀ hd (hδ x)
    _ = (∫⁻ x, ‖ω₀ x‖ₑ * (ball p (2 * δ)).indicator
          (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) (φ₁ x)) +
        (∫⁻ x, ‖ω₀ x‖ₑ * (ball p (3 * δ)).indicator
          (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) (φ₂ x)) +
        3 * ∫⁻ x, ‖ω₀ x‖ₑ * T (φ₁ x) := by
      have h₁m : AEMeasurable fun x ↦ ‖ω₀ x‖ₑ *
          (ball p (2 * δ)).indicator (fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ) (φ₁ x) :=
        hω₀.mul ((((by fun_prop : Measurable fun z ↦ ‖o.biotSavartKernel (p - z)‖ₑ).indicator
          measurableSet_ball).comp hm₁).aemeasurable)
      have h₃m : AEMeasurable fun x ↦ 3 * (‖ω₀ x‖ₑ * T (φ₁ x)) :=
        (hω₀.mul (hT.comp hm₁).aemeasurable).const_mul 3
      rw [lintegral_add_right' _ h₃m, lintegral_add_left' h₁m,
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    _ ≤ ENNReal.ofReal (M * (2 * δ)) + ENNReal.ofReal (M * (3 * δ)) +
        3 * ENNReal.ofReal (7 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) := by
      gcongr
      · exact o.lintegral_enorm_mul_indicator_ball_le hφ₁ hM₁ h₁ p (by positivity)
      · exact o.lintegral_enorm_mul_indicator_ball_le hφ₂ hM₂ h₂ p (by positivity)
    _ ≤ ENNReal.ofReal (26 * (A + M) * (δ * (1 + log⁺ δ⁻¹))) :=
      ofReal_add_add_mul_le hA0 (nonneg_of_ae_abs_le hM₁) hδ₀.le

/-- **The uniform stability estimate.** Let `φ₁` and `φ₂` be area-preserving maps carrying `ω₀` to
vorticities `ω₁` and `ω₂` bounded in `L¹ ∩ L^∞`, with `∫ |ω₁| ≤ A` and `|ωᵢ| ≤ M`, and let them
move no particle apart by more than `δ`: `dist (φ₁ x) (φ₂ x) ≤ δ` for every `x`. Then the
velocities `uᵢ = ωᵢ ⋆ K` differ at every point by at most `26 (A + M) ℓ(δ)`, with
`ℓ(r) = r (1 + log⁺ r⁻¹)`. -/
theorem norm_convolution_biotSavartKernel_sub_le_of_dist_le (hφ₁ : MeasurePreserving φ₁)
    (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁) (hω₂ : Integrable ω₂)
    (hA₁ : ∫ z, ‖ω₁ z‖ ≤ A) (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M) (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M)
    (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀) (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀) {δ : ℝ}
    (hδ : ∀ x, dist (φ₁ x) (φ₂ x) ≤ δ) (p : E) :
    ‖(ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) p - (ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) p‖ ≤
      26 * (A + M) * (δ * (1 + log⁺ δ⁻¹)) := by
  have h := (o.enorm_convolution_biotSavartKernel_sub_le hφ₁ hφ₂ hω₁ hω₂ hM₁ hM₂ h₁ h₂ p).trans
    (o.lintegral_enorm_mul_enorm_biotSavartKernel_sub_le_of_dist_le hφ₁ hφ₂ hω₁ hA₁ hM₁ hM₂ h₁ h₂
      hδ p)
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA₁
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le hM₁
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (mul_one_add_posLog_inv_nonneg (dist_nonneg.trans (hδ 0))))] at h

/-- If the mean distance of the two families of positions vanishes, the two velocities agree. -/
private lemma convolution_biotSavartKernel_eq_of_integral_eq_zero (hφ₁ : MeasurePreserving φ₁)
    (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁) (hω₂ : Integrable ω₂)
    (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M) (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M) (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀)
    (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀) (hint : Integrable fun x ↦ ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x))
    (hD : ∫ x, ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x) = 0) :
    ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel = ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel := by
  funext p
  have h0 : ∀ᵐ x, ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x) = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint).1 hD
  have h := o.enorm_convolution_biotSavartKernel_sub_le hφ₁ hφ₂ hω₁ hω₂ hM₁ hM₂ h₁ h₂ p
  rw [lintegral_congr_ae (g := fun _ ↦ 0) (h0.mono fun x hx ↦ ?_), lintegral_zero] at h
  · exact sub_eq_zero.1 (eNorm_eq_zero.1 (nonpos_iff_eq_zero.1 h))
  rcases mul_eq_zero.1 hx with h | h
  · simp [norm_eq_zero.1 h]
  · simp [dist_eq_zero.1 h]

/-- **The integral inequality for the mean distance.** For two Lagrangian evolutions of `ω₀`, the
mean distance `D t = ∫ |ω₀ x| ‖φ₁ t x - φ₂ t x‖ dx` satisfies
`D t ≤ ∫ₐᵗ 14 (A + M) (A + 1) ℓ(D s) ds` on `[a, b]`. -/
private lemma integral_norm_mul_dist_le_integral {a b : ℝ} {ω₁ ω₂ : ℝ → E → ℝ}
    {φ₁ φ₂ : ℝ → E → E} (hω₁ : ∀ s ∈ Icc a b, Integrable (ω₁ s))
    (hω₂ : ∀ s ∈ Icc a b, Integrable (ω₂ s)) (hA₁ : ∀ s ∈ Icc a b, ∫ y, ‖ω₁ s y‖ ≤ A)
    (hA₂ : ∀ s ∈ Icc a b, ∫ y, ‖ω₂ s y‖ ≤ A) (hM₁ : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω₁ s y‖ ≤ M)
    (hM₂ : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω₂ s y‖ ≤ M)
    (hφ₁ : IsFlowOn (fun s ↦ ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ₁ a b)
    (hφ₂ : IsFlowOn (fun s ↦ ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ₂ a b)
    (hmp₁ : ∀ t ∈ Icc a b, MeasurePreserving (φ₁ t))
    (hmp₂ : ∀ t ∈ Icc a b, MeasurePreserving (φ₂ t))
    (h₁ : ∀ t ∈ Icc a b, ω₁ t ∘ φ₁ t =ᵐ[volume] ω₀)
    (h₂ : ∀ t ∈ Icc a b, ω₂ t ∘ φ₂ t =ᵐ[volume] ω₀) (hω₀ : Integrable ω₀)
    (hg : ContinuousOn (fun q : ℝ × E ↦ (ω₁ q.1 ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₁ q.1 q.2) -
      (ω₂ q.1 ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₂ q.1 q.2)) (Icc a b ×ˢ univ))
    (hint : ∀ t ∈ Icc a b, Integrable fun x ↦ ‖ω₀ x‖ * dist (φ₁ t x) (φ₂ t x))
    (hD : ContinuousOn (fun t ↦ ∫ x, ‖ω₀ x‖ * dist (φ₁ t x) (φ₂ t x)) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∫ x, ‖ω₀ x‖ * dist (φ₁ t x) (φ₂ t x) ≤ ∫ s in a..t, 14 * (A + M) * (A + 1) *
      ((∫ x, ‖ω₀ x‖ * dist (φ₁ s x) (φ₂ s x)) *
        (1 + log⁺ (∫ x, ‖ω₀ x‖ * dist (φ₁ s x) (φ₂ s x))⁻¹)) := by
  set D : ℝ → ℝ := fun s ↦ ∫ x, ‖ω₀ x‖ * dist (φ₁ s x) (φ₂ s x)
  set K := 14 * (A + M) * (A + 1)
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hA₁ t ht)
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le (hM₁ t ht)
  have hK : 0 ≤ K := by positivity
  have hD₀ (s : ℝ) : 0 ≤ D s := integral_nonneg fun _ ↦ by positivity
  have hℓ (s : ℝ) : 0 ≤ K * (D s * (1 + log⁺ (D s)⁻¹)) :=
    mul_nonneg hK (mul_one_add_posLog_inv_nonneg (hD₀ s))
  have hIoc : Ioc a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  have hDc : ContinuousOn (fun s ↦ K * (D s * (1 + log⁺ (D s)⁻¹))) (Icc a b) :=
    continuousOn_const.mul (continuousOn_mul_one_add_posLog_inv.comp hD fun s _ ↦ hD₀ s)
  rw [← ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hℓ s)]
  calc ENNReal.ofReal (D t)
      ≤ ∫⁻ s in Ioc a t, ∫⁻ x, ‖ω₀ x‖ₑ * ‖(ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₁ s x) -
          (ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₂ s x)‖ₑ :=
        hφ₁.ofReal_integral_norm_mul_dist_le hφ₂ hω₀.aestronglyMeasurable hg (hint t ht) ht
    _ ≤ ∫⁻ s in Ioc a t, ENNReal.ofReal (K * (D s * (1 + log⁺ (D s)⁻¹))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
        have h := o.lintegral_enorm_mul_edist_convolution_biotSavartKernel_le
          (hmp₁ s (hIoc hs)) (hmp₂ s (hIoc hs)) (hω₁ s (hIoc hs)) (hω₂ s (hIoc hs))
          (hA₁ s (hIoc hs)) (hA₂ s (hIoc hs)) (hM₁ s (hIoc hs)) (hM₂ s (hIoc hs))
          (h₁ s (hIoc hs)) (h₂ s (hIoc hs)) (hint s (hIoc hs))
        refine (le_of_eq (lintegral_congr fun x ↦ ?_)).trans h
        rw [edist_dist, dist_eq_norm, ofReal_norm]
    _ = ENNReal.ofReal (∫ s in a..t, K * (D s * (1 + log⁺ (D s)⁻¹))) := by
        rw [intervalIntegral.integral_of_le ht.1, ofReal_integral_eq_lintegral_ofReal
          ((hDc.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (.of_forall hℓ)]

end Uniqueness

variable {ω₀ : E → ℝ} {ω₁ ω₂ : ℝ → E → ℝ} {φ₁ φ₂ : ℝ → E → E} {A M a b : ℝ}

/-- The consequences of the hypotheses of the uniqueness theorems for one evolution `(ω, φ)`: the
velocities are log-Lipschitz with constant `7 (A + M)` and bounded by `√(2 A M / π)`, the time
maps of the flow preserve area, and the velocity along the flow is jointly continuous. -/
private lemma isFlowOn_convolution_biotSavartKernel_facts {ω : ℝ → E → ℝ} {φ : ℝ → E → E}
    (hω : ∀ s ∈ Icc a b, Integrable (ω s)) (hA : ∀ s ∈ Icc a b, ∫ y, ‖ω s y‖ ≤ A)
    (hM : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω s y‖ ≤ M) (hM0 : 0 ≤ M)
    (hcont : ∀ x, ContinuousOn (fun s ↦ (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ : IsFlowOn (fun s ↦ ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ a b) :
    (∀ s ∈ Icc a b,
        LogLipschitzWith (7 * (A + M)).toNNReal (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel)) ∧
      (∀ s ∈ Icc a b, ∀ y, ‖(ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) y‖ ≤ √(2 * A * M / π)) ∧
      (∀ t ∈ Icc a b, MeasurePreserving (φ t)) ∧
      ContinuousOn (fun q : ℝ × E ↦ (ω q.1 ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ q.1 q.2))
        (Icc a b ×ˢ univ) := by
  have hLL (s : ℝ) (hs : s ∈ Icc a b) :
      LogLipschitzWith (7 * (A + M)).toNNReal (ω s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) :=
    (o.logLipschitzWith_convolution_biotSavartKernel (hω s hs) (hM s hs)).weaken
      (Real.toNNReal_le_toNNReal (by linarith [hA s hs]))
  refine ⟨hLL, fun s hs y ↦ ?_, fun t ht ↦ hφ.measurePreserving_of_isSolenoidalOn hcont hLL
    (fun s hs ↦ o.isSolenoidalOn_convolution_biotSavartKernel (hω s hs)) ht, ?_⟩
  · exact (o.norm_convolution_biotSavartKernel_le (hω s hs) (hM s hs) y).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [hA s hs]) hM0) pi_pos.le))
  · exact (LogLipschitzWith.continuousOn_uncurry hLL hcont).comp
      (continuousOn_fst.prodMk (hφ.continuousOn_of_logLipschitzWith hLL))
      fun q hq ↦ ⟨hq.1, mem_univ _⟩

/-- **Uniqueness of Lagrangian flows.** For `s ∈ [a, b]` let the vorticities `ω₁ s` and `ω₂ s` be
bounded in `L¹` by `A` and in `L^∞` by `M`, with Biot–Savart velocities `uᵢ s = ωᵢ s ⋆ K`
continuous in `s` at every point. Let `φᵢ` be a flow of `uᵢ` on `[a, b]` that carries the
vorticity, `ωᵢ t (φᵢ t x) = ω₀ x` for almost every `x` and every `t ∈ [a, b]`. Then `φ₁ = φ₂` on
`[a, b]`. -/
theorem eqOn_of_isFlowOn_convolution_biotSavartKernel
    (hω₁ : ∀ s ∈ Icc a b, Integrable (ω₁ s)) (hω₂ : ∀ s ∈ Icc a b, Integrable (ω₂ s))
    (hA₁ : ∀ s ∈ Icc a b, ∫ y, ‖ω₁ s y‖ ≤ A) (hA₂ : ∀ s ∈ Icc a b, ∫ y, ‖ω₂ s y‖ ≤ A)
    (hM₁ : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω₁ s y‖ ≤ M) (hM₂ : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω₂ s y‖ ≤ M)
    (hcont₁ : ∀ x, ContinuousOn (fun s ↦ (ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hcont₂ : ∀ x, ContinuousOn (fun s ↦ (ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ₁ : IsFlowOn (fun s ↦ ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ₁ a b)
    (hφ₂ : IsFlowOn (fun s ↦ ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ₂ a b)
    (h₁ : ∀ t ∈ Icc a b, ω₁ t ∘ φ₁ t =ᵐ[volume] ω₀)
    (h₂ : ∀ t ∈ Icc a b, ω₂ t ∘ φ₂ t =ᵐ[volume] ω₀) :
    EqOn φ₁ φ₂ (Icc a b) := by
  intro t ht
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le (hM₁ a ha)
  obtain ⟨hLL₁, hV₁, hmp₁, hc₁⟩ :=
    o.isFlowOn_convolution_biotSavartKernel_facts hω₁ hA₁ hM₁ hM0 hcont₁ hφ₁
  obtain ⟨-, hV₂, hmp₂, hc₂⟩ :=
    o.isFlowOn_convolution_biotSavartKernel_facts hω₂ hA₂ hM₂ hM0 hcont₂ hφ₂
  -- The initial vorticity is `ω₁ a`.
  have hω₀ : ω₁ a =ᵐ[volume] ω₀ := by
    have h := h₁ a ha
    rwa [show φ₁ a = id from funext hφ₁.initial, Function.comp_id] at h
  have hω₀i : Integrable ω₀ := (hω₁ a ha).congr hω₀
  -- The mean distance of the flows vanishes, by Osgood's lemma.
  have hint (s : ℝ) (hs : s ∈ Icc a b) :=
    hφ₁.integrable_norm_mul_dist hφ₂ hω₀i hV₁ hV₂ hs (hmp₁ s hs).measurable (hmp₂ s hs).measurable
  have hD := hφ₁.continuousOn_integral_norm_mul_dist hφ₂ hω₀i hV₁ hV₂
    (fun t ht ↦ (hmp₁ t ht).measurable) (fun t ht ↦ (hmp₂ t ht).measurable)
  have hK : 0 ≤ 14 * (A + M) * (A + 1) := by
    have := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hA₁ a ha)
    positivity
  have hD0 := eqOn_zero_of_le_integral_mul_one_add_posLog_inv
    (C := (14 * (A + M) * (A + 1)).toNNReal) hD (fun s _ ↦ integral_nonneg fun _ ↦ by positivity)
    fun s hs ↦ by
      rw [Real.coe_toNNReal _ hK]
      exact o.integral_norm_mul_dist_le_integral hω₁ hω₂ hA₁ hA₂ hM₁ hM₂ hφ₁ hφ₂ hmp₁ hmp₂ h₁ h₂
        hω₀i (hc₁.sub hc₂) hint hD hs
  -- Hence the velocities agree, and so do their flows.
  have hu (s : ℝ) (hs : s ∈ Icc a b) :
      ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel = ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel :=
    o.convolution_biotSavartKernel_eq_of_integral_eq_zero (hmp₁ s hs) (hmp₂ s hs) (hω₁ s hs)
      (hω₂ s hs) (hM₁ s hs) (hM₂ s hs) (h₁ s hs) (h₂ s hs) (hint s hs) (hD0 hs)
  exact hφ₁.eqOn_of_logLipschitzWith hLL₁
    ⟨hφ₂.initial, fun x s hs ↦ by rw [hu s hs]; exact hφ₂.isIntegralCurveOn x s hs⟩ ht

/-- **Uniqueness of Lagrangian vorticities.** Under the hypotheses of
`Orientation.eqOn_of_isFlowOn_convolution_biotSavartKernel`, the vorticities agree almost
everywhere at every time `t ∈ [a, b]`. -/
theorem ae_eq_of_isFlowOn_convolution_biotSavartKernel
    (hω₁ : ∀ s ∈ Icc a b, Integrable (ω₁ s)) (hω₂ : ∀ s ∈ Icc a b, Integrable (ω₂ s))
    (hA₁ : ∀ s ∈ Icc a b, ∫ y, ‖ω₁ s y‖ ≤ A) (hA₂ : ∀ s ∈ Icc a b, ∫ y, ‖ω₂ s y‖ ≤ A)
    (hM₁ : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω₁ s y‖ ≤ M) (hM₂ : ∀ s ∈ Icc a b, ∀ᵐ y, ‖ω₂ s y‖ ≤ M)
    (hcont₁ : ∀ x, ContinuousOn (fun s ↦ (ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hcont₂ : ∀ x, ContinuousOn (fun s ↦ (ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) x) (Icc a b))
    (hφ₁ : IsFlowOn (fun s ↦ ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ₁ a b)
    (hφ₂ : IsFlowOn (fun s ↦ ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) φ₂ a b)
    (h₁ : ∀ t ∈ Icc a b, ω₁ t ∘ φ₁ t =ᵐ[volume] ω₀)
    (h₂ : ∀ t ∈ Icc a b, ω₂ t ∘ φ₂ t =ᵐ[volume] ω₀) {t : ℝ} (ht : t ∈ Icc a b) :
    ω₁ t =ᵐ[volume] ω₂ t := by
  have hM0 : 0 ≤ M := nonneg_of_ae_abs_le (hM₁ t ht)
  have hmp := (o.isFlowOn_convolution_biotSavartKernel_facts hω₁ hA₁ hM₁ hM0 hcont₁ hφ₁).2.2.1 t ht
  have heq : φ₂ t = φ₁ t := (o.eqOn_of_isFlowOn_convolution_biotSavartKernel hω₁ hω₂ hA₁ hA₂
    hM₁ hM₂ hcont₁ hcont₂ hφ₁ hφ₂ h₁ h₂ ht).symm
  have h₂' : ω₂ t ∘ φ₁ t =ᵐ[volume] ω₀ := heq ▸ h₂ t ht
  -- Pull back along the area-preserving map `φ₁ t`.
  have hf : AEMeasurable fun z ↦ ‖ω₁ t z - ω₂ t z‖ₑ :=
    ((hω₁ t ht).sub (hω₂ t ht)).aestronglyMeasurable.eNorm
  have hmap := hmp.lintegral_comp' hf
  rw [lintegral_congr_ae (f := fun x ↦ ‖ω₁ t (φ₁ t x) - ω₂ t (φ₁ t x)‖ₑ)
    (g := fun _ ↦ 0) ?_, lintegral_zero] at hmap
  · filter_upwards [(lintegral_eq_zero_iff' hf).1 hmap.symm] with z hz
    exact sub_eq_zero.1 (eNorm_eq_zero.1 hz)
  filter_upwards [h₁ t ht, h₂'] with x hx₁ hx₂
  simp only [Function.comp_apply] at hx₁ hx₂
  simp [hx₁, hx₂]

end Orientation
