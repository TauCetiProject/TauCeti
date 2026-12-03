/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Basic
public import TauCeti.Dynamics.Flow.Interval
import TauCeti.Analysis.ODE.Gronwall.LogLipschitz
import TauCeti.Analysis.PDE.Incompressible.BiotSavart.Planar
import TauCeti.Analysis.PDE.Incompressible.VolumePreservation
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Dynamics.Flow.LogLipschitz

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
(`Orientation.convolution_biotSavartKernel_eq_integral_comp`).

## The argument

Let `(ω₁, φ₁)` and `(ω₂, φ₂)` be two Lagrangian evolutions of `ω₀`, with `‖ωᵢ t‖₁ ≤ A` and
`|ωᵢ t| ≤ M`, and let

`D t = ∫ |ω₀ x| ‖φ₁ t x - φ₂ t x‖ dx`

be the mean distance of the two flows, weighted by the initial vorticity. Along each trajectory,
`‖φ₁ t x - φ₂ t x‖ ≤ ∫ₐᵗ ‖u₁ s (φ₁ s x) - u₂ s (φ₂ s x)‖ ds`. Split the integrand at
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
`∫ |ω₀| ℓ(‖φ₁ s - φ₂ s‖) ≤ (A + 1) ℓ(D s)`. Hence `D t ≤ ∫ₐᵗ 2 C (A + 1) ℓ(D s) ds`, and Osgood's
lemma (`TauCeti.eqOn_zero_of_le_integral_mul_one_add_posLog_inv`) gives `D = 0`. Then the two
velocities agree, so the flows agree by uniqueness of the flow of a log-Lipschitz field, and the
vorticities agree because the time maps preserve area.

## References

* C. Marchioro and M. Pulvirenti, *Mathematical Theory of Incompressible Nonviscous Fluids*,
  Springer (1994), Chapter 2: the Lagrangian formulation of Yudovich's theorem and the stability
  estimate for the mean distance of two flows.
* G. Crippa and G. Stefani, *An elementary proof of existence and uniqueness for the Euler flow
  in localized Yudovich spaces*, Calc. Var. Partial Differential Equations 63 (2024).
-/

public section

noncomputable section

open ContinuousLinearMap Function MeasureTheory Set Real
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
  have hm : AEStronglyMeasurable (fun z ↦ ω z • o.biotSavartKernel (p - z)) :=
    hω.smul (by fun_prop : Measurable fun z ↦ o.biotSavartKernel (p - z)).aestronglyMeasurable
  have hmap := integral_map (μ := volume) hφ.aemeasurable (by rw [hφ.map_eq]; exact hm)
  rw [hφ.map_eq] at hmap
  rw [convolution_lsmul, hmap]
  exact integral_congr_ae (h.mono fun x hx ↦ by dsimp only; rw [← hx]; rfl)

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
  have hℓ : 0 ≤ dist x y * (1 + log⁺ (dist x y)⁻¹) :=
    mul_nonneg dist_nonneg (add_nonneg zero_le_one posLog_nonneg)
  calc ∫⁻ z, ‖ω z‖ₑ * ‖o.biotSavartKernel (z - x) - o.biotSavartKernel (z - y)‖ₑ
      = ENNReal.ofReal
          (∫ z, ‖ω z‖ * ‖o.biotSavartKernel (x - z) - o.biotSavartKernel (y - z)‖) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
        refine lintegral_congr fun z ↦ ?_
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, ← neg_sub x z,
          ← neg_sub y z, biotSavartKernel_neg, biotSavartKernel_neg, neg_sub_neg, eNorm_sub_rev]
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
        have hmap := lintegral_map' (μ := volume) (by rw [hφ₂.map_eq]; exact hg)
          hφ₂.aemeasurable
        rw [hφ₂.map_eq] at hmap
        calc ∫⁻ y, ‖ω₀ y‖ₑ *
              ‖o.biotSavartKernel (φ₂ y - φ₁ x) - o.biotSavartKernel (φ₂ y - φ₂ x)‖ₑ
            = ∫⁻ z, ‖ω₂ z‖ₑ *
                ‖o.biotSavartKernel (z - φ₁ x) - o.biotSavartKernel (z - φ₂ x)‖ₑ := by
              rw [hmap]
              exact lintegral_congr_ae (h₂.mono fun y hy ↦ by dsimp only; rw [← hy]; rfl)
          _ ≤ _ := o.lintegral_enorm_mul_enorm_biotSavartKernel_sub_le hω₂ hA₂ hM₂ _ _

/-- **The stability estimate at one time.** For two vorticities carried from `ω₀` by
area-preserving maps `φ₁` and `φ₂`, the velocities along the two families of positions differ,
in the mean weighted by `|ω₀|`, by at most `2 ∫ |ω₀ x| C ℓ(‖φ₁ x - φ₂ x‖) dx`, with
`C = 7 (A + M)`. -/
private lemma lintegral_enorm_mul_edist_convolution_le (hφ₁ : MeasurePreserving φ₁)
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
      (mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg dist_nonneg (add_nonneg zero_le_one posLog_nonneg))))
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

/-- The affine bound `ℓ(r) ≤ (1 - log ε) (r + ε)` of the modulus `ℓ(r) = r (1 + log⁺ r⁻¹)`,
integrated against `|ω₀|`: if the mean of `δ ≥ 0` against `|ω₀|` is `D` and `A ≥ ‖ω₀‖₁`, then the
mean of `ℓ ∘ δ` is at most `(1 - log ε) (D + A ε)` for every `ε ∈ (0, 1]`. -/
private lemma lintegral_enorm_mul_ofReal_le_of_pos {δ : E → ℝ} {D ε : ℝ} (hω₀ : Integrable ω₀)
    (hA : ∫ x, ‖ω₀ x‖ ≤ A) (hδ₀ : ∀ x, 0 ≤ δ x) (hD₀ : 0 ≤ D)
    (hD : ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal (δ x) = ENNReal.ofReal D) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal (δ x * (1 + log⁺ (δ x)⁻¹)) ≤
      ENNReal.ofReal ((1 - log ε) * (D + A * ε)) := by
  have hA₀ : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA
  have hW : ∫⁻ x, ‖ω₀ x‖ₑ ≤ ENNReal.ofReal A := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hω₀]
    exact ENNReal.ofReal_le_ofReal hA
  have hl : 0 ≤ 1 - log ε := by linarith [log_nonpos hε.le hε₁]
  calc ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal (δ x * (1 + log⁺ (δ x)⁻¹))
      ≤ ∫⁻ x, ENNReal.ofReal (1 - log ε) *
          (‖ω₀ x‖ₑ * ENNReal.ofReal (δ x) + ENNReal.ofReal ε * ‖ω₀ x‖ₑ) :=
        lintegral_mono fun x ↦ by
          calc ‖ω₀ x‖ₑ * ENNReal.ofReal (δ x * (1 + log⁺ (δ x)⁻¹))
              ≤ ‖ω₀ x‖ₑ * ENNReal.ofReal ((1 - log ε) * (δ x + ε)) :=
                mul_le_mul_right (ENNReal.ofReal_le_ofReal
                  (mul_one_add_posLog_inv_le (hδ₀ x) hε hε₁)) _
            _ = _ := by
              rw [ENNReal.ofReal_mul hl, ENNReal.ofReal_add (hδ₀ x) hε.le]
              ring
    _ = ENNReal.ofReal (1 - log ε) * (ENNReal.ofReal D + ENNReal.ofReal ε * ∫⁻ x, ‖ω₀ x‖ₑ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right' _ (hω₀.aestronglyMeasurable.eNorm.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hD]
    _ ≤ ENNReal.ofReal (1 - log ε) *
          (ENNReal.ofReal D + ENNReal.ofReal ε * ENNReal.ofReal A) := by
        gcongr
    _ = ENNReal.ofReal ((1 - log ε) * (D + A * ε)) := by
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_add hD₀ (by positivity),
          ← ENNReal.ofReal_mul hl, mul_comm ε A]

/-- **A substitute for Jensen's inequality.** If the mean of `δ ≥ 0` against `|ω₀|` is `D`, then
the mean of `ℓ ∘ δ`, with `ℓ(r) = r (1 + log⁺ r⁻¹)`, is at most `(A + 1) ℓ(D)`, where
`A ≥ ‖ω₀‖₁`. The modulus `ℓ` is not concave, so Jensen's inequality does not apply directly. -/
private lemma lintegral_enorm_mul_ofReal_le {δ : E → ℝ} {D : ℝ} (hω₀ : Integrable ω₀)
    (hA : ∫ x, ‖ω₀ x‖ ≤ A) (hδ : AEMeasurable δ) (hδ₀ : ∀ x, 0 ≤ δ x) (hD₀ : 0 ≤ D)
    (hD : ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal (δ x) = ENNReal.ofReal D) :
    ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal (δ x * (1 + log⁺ (δ x)⁻¹)) ≤
      ENNReal.ofReal ((A + 1) * (D * (1 + log⁺ D⁻¹))) := by
  have hA₀ : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA
  have key {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :=
    lintegral_enorm_mul_ofReal_le_of_pos hω₀ hA hδ₀ hD₀ hD hε hε₁
  rcases hD₀.eq_or_lt with rfl | hDpos
  · -- If `D = 0`, then `δ = 0` wherever `ω₀ ≠ 0`.
    have h0 : ∀ᵐ x, ‖ω₀ x‖ₑ * ENNReal.ofReal (δ x) = 0 :=
      (lintegral_eq_zero_iff' (f := fun x ↦ ‖ω₀ x‖ₑ * ENNReal.ofReal (δ x))
        (hω₀.aestronglyMeasurable.eNorm.mul hδ.ennreal_ofReal)).1 (by rw [hD, ENNReal.ofReal_zero])
    refine le_trans (le_of_eq ?_) zero_le
    refine (lintegral_congr_ae (h0.mono fun x hx ↦ ?_)).trans lintegral_zero
    rcases mul_eq_zero.1 hx with h | h
    · simp [h]
    · rw [ENNReal.ofReal_eq_zero] at h
      simp [le_antisymm h (hδ₀ x)]
  rcases le_or_gt D 1 with hD1 | hD1
  · -- `ε = D`
    refine (key hDpos hD1).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    rw [mul_one_add_posLog_inv_of_le_one hD₀ hD1]
    ring
  · -- `ε = 1`
    refine (key one_pos le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [log_one, (posLog_eq_zero_iff _).2 (by
      rw [abs_inv, abs_of_pos hDpos]; exact inv_le_one_of_one_le₀ hD1.le)]
    nlinarith

/-- **The stability estimate at one time, in terms of the mean distance.** With
`D = ∫ |ω₀ x| ‖φ₁ x - φ₂ x‖ dx`, the velocities along the two families of positions differ, in
the mean weighted by `|ω₀|`, by at most `14 (A + M) (A + 1) ℓ(D)`. -/
private lemma lintegral_enorm_mul_edist_convolution_le_ofReal (hφ₁ : MeasurePreserving φ₁)
    (hφ₂ : MeasurePreserving φ₂) (hω₁ : Integrable ω₁) (hω₂ : Integrable ω₂)
    (hA₁ : ∫ z, ‖ω₁ z‖ ≤ A) (hA₂ : ∫ z, ‖ω₂ z‖ ≤ A) (hM₁ : ∀ᵐ z, ‖ω₁ z‖ ≤ M)
    (hM₂ : ∀ᵐ z, ‖ω₂ z‖ ≤ M) (h₁ : ω₁ ∘ φ₁ =ᵐ[volume] ω₀) (h₂ : ω₂ ∘ φ₂ =ᵐ[volume] ω₀)
    (hω₀ : Integrable ω₀) (hA₀ : ∫ x, ‖ω₀ x‖ ≤ A)
    (hint : Integrable fun x ↦ ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x)) :
    ∫⁻ x, ‖ω₀ x‖ₑ * edist ((ω₁ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₁ x))
        ((ω₂ ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₂ x)) ≤
      ENNReal.ofReal (14 * (A + M) * (A + 1) * ((∫ x, ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x)) *
        (1 + log⁺ (∫ x, ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x))⁻¹))) := by
  set D := ∫ x, ‖ω₀ x‖ * dist (φ₁ x) (φ₂ x)
  have hm₁ := hφ₁.measurable
  have hm₂ := hφ₂.measurable
  have hD₀ : 0 ≤ D := integral_nonneg fun _ ↦ by positivity
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA₀
  have hM0 : 0 ≤ M := by
    obtain ⟨z, hz⟩ := hM₁.exists
    exact (norm_nonneg _).trans hz
  have hC : 0 ≤ 7 * (A + M) := by positivity
  have hDl : ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal (dist (φ₁ x) (φ₂ x)) = ENNReal.ofReal D := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
    exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
  have hJ := lintegral_enorm_mul_ofReal_le (δ := fun x ↦ dist (φ₁ x) (φ₂ x)) hω₀ hA₀
    (by fun_prop) (fun _ ↦ dist_nonneg) hD₀ hDl
  calc _ ≤ 2 * ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal
          (7 * (A + M) * (dist (φ₁ x) (φ₂ x) * (1 + log⁺ (dist (φ₁ x) (φ₂ x))⁻¹))) :=
        o.lintegral_enorm_mul_edist_convolution_le hφ₁ hφ₂ hω₁ hω₂ hA₁ hA₂ hM₁ hM₂ h₁ h₂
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

/-- The mean distance `∫ |ω₀ x| ‖ψ₁ t x - ψ₂ t x‖ dx` of two flows with bounded velocities and
measurable time maps is finite and continuous in time on `[a, b]`. -/
private lemma continuousOn_integral_norm_mul_dist {a b V : ℝ} {v₁ v₂ ψ₁ ψ₂ : ℝ → E → E}
    (hω₀ : Integrable ω₀) (hψ₁ : IsFlowOn v₁ ψ₁ a b) (hψ₂ : IsFlowOn v₂ ψ₂ a b)
    (hV₁ : ∀ s ∈ Icc a b, ∀ y, ‖v₁ s y‖ ≤ V) (hV₂ : ∀ s ∈ Icc a b, ∀ y, ‖v₂ s y‖ ≤ V)
    (hm₁ : ∀ t ∈ Icc a b, Measurable (ψ₁ t)) (hm₂ : ∀ t ∈ Icc a b, Measurable (ψ₂ t)) :
    (∀ t ∈ Icc a b, Integrable fun x ↦ ‖ω₀ x‖ * dist (ψ₁ t x) (ψ₂ t x)) ∧
      ContinuousOn (fun t ↦ ∫ x, ‖ω₀ x‖ * dist (ψ₁ t x) (ψ₂ t x)) (Icc a b) := by
  -- Each trajectory moves by at most `V (b - a)`.
  have hdisp {v ψ : ℝ → E → E} (hψ : IsFlowOn v ψ a b) (hV : ∀ s ∈ Icc a b, ∀ y, ‖v s y‖ ≤ V)
      {t : ℝ} (ht : t ∈ Icc a b) (x : E) : ‖ψ t x - x‖ ≤ V * (b - a) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (hψ.isIntegralCurveOn x)
      (fun s hs ↦ hV s (Ico_subset_Icc_self hs) _) t ht
    rw [hψ.initial] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [ht.2])
      ((norm_nonneg _).trans (hV t ht x)))
  have hbound {t : ℝ} (ht : t ∈ Icc a b) (x : E) :
      ‖‖ω₀ x‖ * dist (ψ₁ t x) (ψ₂ t x)‖ ≤ ‖ω₀ x‖ * (2 * (V * (b - a))) := by
    rw [Real.norm_of_nonneg (by positivity), dist_eq_norm, ← sub_sub_sub_cancel_right _ _ x]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
    linarith [hdisp hψ₁ hV₁ ht x, hdisp hψ₂ hV₂ ht x]
  have hmeas {t : ℝ} (ht : t ∈ Icc a b) :
      AEStronglyMeasurable fun x ↦ ‖ω₀ x‖ * dist (ψ₁ t x) (ψ₂ t x) :=
    hω₀.aestronglyMeasurable.norm.mul ((hm₁ t ht).dist (hm₂ t ht)).aestronglyMeasurable
  refine ⟨fun t ht ↦ (hω₀.norm.mul_const _).mono' (hmeas ht) (.of_forall (hbound ht)), ?_⟩
  exact continuousOn_of_dominated (fun t ht ↦ hmeas ht) (fun t ht ↦ .of_forall (hbound ht))
    (hω₀.norm.mul_const _) (.of_forall fun x ↦ continuousOn_const.mul
      (continuous_dist.comp_continuousOn (ContinuousOn.prodMk
        (hψ₁.isIntegralCurveOn x).continuousOn (hψ₂.isIntegralCurveOn x).continuousOn)))

/-- Along two flows `ψ₁` of `v₁` and `ψ₂` of `v₂`, with a velocity difference jointly continuous on
`[a, b] × E`, the mean distance at time `t`, weighted by `|ω₀|`, is at most the time integral of
the weighted mean difference `∫ |ω₀ x| ‖v₁ s (ψ₁ s x) - v₂ s (ψ₂ s x)‖ dx`. -/
private lemma ofReal_integral_norm_mul_dist_le {a b t : ℝ} {v₁ v₂ ψ₁ ψ₂ : ℝ → E → E}
    (hψ₁ : IsFlowOn v₁ ψ₁ a b) (hψ₂ : IsFlowOn v₂ ψ₂ a b) (hω₀ : Integrable ω₀)
    (hg : ContinuousOn (fun q : ℝ × E ↦ v₁ q.1 (ψ₁ q.1 q.2) - v₂ q.1 (ψ₂ q.1 q.2))
      (Icc a b ×ˢ univ))
    (hint : Integrable fun x ↦ ‖ω₀ x‖ * dist (ψ₁ t x) (ψ₂ t x)) (ht : t ∈ Icc a b) :
    ENNReal.ofReal (∫ x, ‖ω₀ x‖ * dist (ψ₁ t x) (ψ₂ t x)) ≤
      ∫⁻ s in Ioc a t, ∫⁻ x, ‖ω₀ x‖ₑ * ‖v₁ s (ψ₁ s x) - v₂ s (ψ₂ s x)‖ₑ := by
  set g : ℝ → E → E := fun s x ↦ v₁ s (ψ₁ s x) - v₂ s (ψ₂ s x)
  have hIoc : Ioc a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  have hgx (x : E) : ContinuousOn (fun s ↦ g s x) (Icc a b) :=
    hg.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
  -- Along each trajectory, the distance at time `t` is at most the integral of `‖g s x‖`.
  have hpt (x : E) : ENNReal.ofReal (dist (ψ₁ t x) (ψ₂ t x)) ≤ ∫⁻ s in Ioc a t, ‖g s x‖ₑ := by
    refine (ENNReal.ofReal_le_ofReal (hψ₁.dist_le_integral_norm_sub hψ₂ (hgx x) ht)).trans
      (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le ht.1, ofReal_integral_eq_lintegral_ofReal
      (((hgx x).norm.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (.of_forall fun _ ↦ norm_nonneg _)]
    simp_rw [ofReal_norm]
  have hgm : AEMeasurable (fun q : E × ℝ ↦ ‖g q.2 q.1‖ₑ)
      ((volume : Measure E).prod (volume.restrict (Ioc a t))) := by
    have hc : ContinuousOn (fun q : E × ℝ ↦ ‖g q.2 q.1‖ₑ) (univ ×ˢ Ioc a t) :=
      continuous_eNorm.comp_continuousOn (hg.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun q hq ↦ ⟨hIoc hq.2, mem_univ _⟩)
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict]
    exact hc.aemeasurable (MeasurableSet.univ.prod measurableSet_Ioc)
  calc ENNReal.ofReal (∫ x, ‖ω₀ x‖ * dist (ψ₁ t x) (ψ₂ t x))
      = ∫⁻ x, ‖ω₀ x‖ₑ * ENNReal.ofReal (dist (ψ₁ t x) (ψ₂ t x)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ by positivity)]
        exact lintegral_congr fun x ↦ by rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    _ ≤ ∫⁻ x, ‖ω₀ x‖ₑ * ∫⁻ s in Ioc a t, ‖g s x‖ₑ :=
        lintegral_mono fun x ↦ mul_le_mul_right (hpt x) _
    _ = ∫⁻ s in Ioc a t, ∫⁻ x, ‖ω₀ x‖ₑ * ‖g s x‖ₑ := by
        rw [lintegral_congr fun x ↦ (lintegral_const_mul' _ _ eNorm_ne_top).symm]
        exact lintegral_lintegral_swap (hω₀.aestronglyMeasurable.eNorm.comp_fst.mul hgm)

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
    (hA₀ : ∫ x, ‖ω₀ x‖ ≤ A)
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
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA₀
  have hM0 : 0 ≤ M := by
    obtain ⟨z, hz⟩ := (hM₁ t ht).exists
    exact (norm_nonneg _).trans hz
  have hK : 0 ≤ K := by positivity
  have hD₀ (s : ℝ) : 0 ≤ D s := integral_nonneg fun _ ↦ by positivity
  have hℓ (s : ℝ) : 0 ≤ K * (D s * (1 + log⁺ (D s)⁻¹)) :=
    mul_nonneg hK (mul_nonneg (hD₀ s) (add_nonneg zero_le_one posLog_nonneg))
  have hIoc : Ioc a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
  have hDc : ContinuousOn (fun s ↦ K * (D s * (1 + log⁺ (D s)⁻¹))) (Icc a b) :=
    continuousOn_const.mul (continuousOn_mul_one_add_posLog_inv.comp hD fun s _ ↦ hD₀ s)
  rw [← ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hℓ s)]
  calc ENNReal.ofReal (D t)
      ≤ ∫⁻ s in Ioc a t, ∫⁻ x, ‖ω₀ x‖ₑ * ‖(ω₁ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₁ s x) -
          (ω₂ s ⋆[lsmul ℝ ℝ] o.biotSavartKernel) (φ₂ s x)‖ₑ :=
        ofReal_integral_norm_mul_dist_le hφ₁ hφ₂ hω₀ hg (hint t ht) ht
    _ ≤ ∫⁻ s in Ioc a t, ENNReal.ofReal (K * (D s * (1 + log⁺ (D s)⁻¹))) := by
        refine setLIntegral_mono' measurableSet_Ioc fun s hs ↦ ?_
        have h := o.lintegral_enorm_mul_edist_convolution_le_ofReal (hmp₁ s (hIoc hs))
          (hmp₂ s (hIoc hs)) (hω₁ s (hIoc hs)) (hω₂ s (hIoc hs)) (hA₁ s (hIoc hs))
          (hA₂ s (hIoc hs)) (hM₁ s (hIoc hs)) (hM₂ s (hIoc hs)) (h₁ s (hIoc hs))
          (h₂ s (hIoc hs)) hω₀ hA₀ (hint s (hIoc hs))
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
  have hM0 : 0 ≤ M := by
    obtain ⟨z, hz⟩ := (hM₁ a ha).exists
    exact (norm_nonneg _).trans hz
  obtain ⟨hLL₁, hV₁, hmp₁, hc₁⟩ :=
    o.isFlowOn_convolution_biotSavartKernel_facts hω₁ hA₁ hM₁ hM0 hcont₁ hφ₁
  obtain ⟨-, hV₂, hmp₂, hc₂⟩ :=
    o.isFlowOn_convolution_biotSavartKernel_facts hω₂ hA₂ hM₂ hM0 hcont₂ hφ₂
  -- The initial vorticity is `ω₁ a`.
  have hω₀ : ω₁ a =ᵐ[volume] ω₀ := by
    have h := h₁ a ha
    rwa [show φ₁ a = id from funext hφ₁.initial, Function.comp_id] at h
  have hω₀i : Integrable ω₀ := (hω₁ a ha).congr hω₀
  have hA₀ : ∫ x, ‖ω₀ x‖ ≤ A :=
    (integral_congr_ae (hω₀.fun_comp norm)).symm.trans_le (hA₁ a ha)
  -- The mean distance of the flows vanishes, by Osgood's lemma.
  obtain ⟨hint, hD⟩ := continuousOn_integral_norm_mul_dist hω₀i hφ₁ hφ₂ hV₁ hV₂
    (fun t ht ↦ (hmp₁ t ht).measurable) (fun t ht ↦ (hmp₂ t ht).measurable)
  have hK : 0 ≤ 14 * (A + M) * (A + 1) := by
    have := (integral_nonneg fun _ ↦ norm_nonneg _).trans hA₀
    positivity
  have hD0 := eqOn_zero_of_le_integral_mul_one_add_posLog_inv
    (C := (14 * (A + M) * (A + 1)).toNNReal) hD (fun s _ ↦ integral_nonneg fun _ ↦ by positivity)
    fun s hs ↦ by
      rw [Real.coe_toNNReal _ hK]
      exact o.integral_norm_mul_dist_le_integral hω₁ hω₂ hA₁ hA₂ hM₁ hM₂ hφ₁ hφ₂ hmp₁ hmp₂ h₁ h₂
        hω₀i hA₀ (hc₁.sub hc₂) hint hD hs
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
  have hM0 : 0 ≤ M := by
    obtain ⟨z, hz⟩ := (hM₁ t ht).exists
    exact (norm_nonneg _).trans hz
  have hmp := (o.isFlowOn_convolution_biotSavartKernel_facts hω₁ hA₁ hM₁ hM0 hcont₁ hφ₁).2.2.1 t ht
  have heq : φ₂ t = φ₁ t := (o.eqOn_of_isFlowOn_convolution_biotSavartKernel hω₁ hω₂ hA₁ hA₂
    hM₁ hM₂ hcont₁ hcont₂ hφ₁ hφ₂ h₁ h₂ ht).symm
  have h₂' : ω₂ t ∘ φ₁ t =ᵐ[volume] ω₀ := heq ▸ h₂ t ht
  -- Pull back along the area-preserving map `φ₁ t`.
  have hf : AEMeasurable fun z ↦ ‖ω₁ t z - ω₂ t z‖ₑ :=
    ((hω₁ t ht).sub (hω₂ t ht)).aestronglyMeasurable.eNorm
  have hmap := lintegral_map' (μ := volume) (by rw [hmp.map_eq]; exact hf) hmp.aemeasurable
  rw [hmp.map_eq, lintegral_congr_ae (f := fun x ↦ ‖ω₁ t (φ₁ t x) - ω₂ t (φ₁ t x)‖ₑ)
    (g := fun _ ↦ 0) ?_, lintegral_zero] at hmap
  · filter_upwards [(lintegral_eq_zero_iff' hf).1 hmap] with z hz
    exact sub_eq_zero.1 (eNorm_eq_zero.1 hz)
  filter_upwards [h₁ t ht, h₂'] with x hx₁ hx₂
  simp only [Function.comp_apply] at hx₁ hx₂
  simp [hx₁, hx₂]

end Orientation
