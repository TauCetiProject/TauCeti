/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Convex.ENNReal
import TauCeti.Analysis.Real.Sqrt
import TauCeti.MeasureTheory.Function.Lp.Integral.Caratheodory
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Lower semicontinuity of convex integral functionals on Lp

For a continuous real-valued integrand `Φ`, the extended integral of its positive part is
lower semicontinuous in the norm topology of `Lp`. If `Φ` is convex, it is also lower
semicontinuous in the weak topology. The integral may be taken against any measure absolutely
continuous with respect to the measure defining `Lp`; this includes weighted potentials.

Using an extended nonnegative integral is essential: a nonlinear potential need not be
integrable at every `Lp` function. The proofs use almost-everywhere subsequence convergence,
Fatou's lemma, and weak lower semicontinuity of lower semicontinuous quasiconvex functions.

In particular the extended integral of the squared norm is weakly lower semicontinuous on `Lp`
(`TauCeti.lowerSemicontinuous_lintegral_norm_sq_comp_toWeakSpace_symm`).

The integrand may also take the value `∞`. Let `r ≤ 0`, and let `k` be an almost everywhere
measurable weight with values in `[0, ∞]`. The functional `u ↦ ∫ k * (u⁺) ^ r` on the real space
`Lp`, where `u⁺` is the positive part and `0 ^ r = ∞` for `r < 0`, is convex
(`TauCeti.convexOn_lintegral_mul_ofReal_rpow_Lp`), and it is weakly lower semicontinuous
(`TauCeti.lowerSemicontinuous_lintegral_mul_ofReal_rpow_comp_toWeakSpace_symm`). Compactness
arguments that select a weight use such functionals.

In the same way, for `ν ≪ μ`, every Lebesgue seminorm `eLpNorm u q ν`, including `q = ∞`, is norm
lower semicontinuous on `Lp`, with the value `∞` allowed (`TauCeti.lowerSemicontinuous_eLpNorm_Lp`).
Consequently, for an almost everywhere strongly measurable family `G` of `Lp` functions and
`ν ≪ μ`, `b ↦ eLpNorm (G b) q ν` is almost everywhere measurable
(`MeasureTheory.AEStronglyMeasurable.aemeasurable_eLpNorm_Lp`), which is what makes mixed norms
such as `L^p_t L^q_x` of an `L²`-valued function of time meaningful. The same holds for the
distances `b ↦ eLpNorm (U b - G b) q μ` to an almost everywhere limit `U` of `G` along a sequence
(`TauCeti.aemeasurable_eLpNorm_sub_of_ae_tendsto`), even though `U b` need not lie in `Lp`.

On `L²`, the integral of the modular `√(1 + v²) - 1` over any set is moreover norm continuous
(`TauCeti.continuous_setIntegral_sqrt_one_add_sq_sub_one`). The modular is at most `v² / 2`, and
its local Lipschitz bound with the Cauchy–Schwarz inequality controls differences.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

namespace TauCeti

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {μ ν : Measure α} {p : ℝ≥0∞} {Φ : F → ℝ}

/-- The positive part of a continuous integrand composed with an `Lp` representative is
almost everywhere measurable for any absolutely continuous measure. -/
theorem aemeasurable_ofReal_comp_Lp (hν : ν ≪ μ) (hΦ : Continuous Φ) (u : Lp F p μ) :
    AEMeasurable (fun x ↦ ENNReal.ofReal (Φ (u x))) ν :=
  hν.aemeasurable_ofReal_apply_Lp u (fun _ ↦ aestronglyMeasurable_const)
    (ae_of_all _ fun _ ↦ hΦ.continuousAt)

/-- The extended integral of the positive part of a continuous integrand is norm lower
semicontinuous on `Lp`. Absolute continuity makes the integral independent of representatives. -/
theorem lowerSemicontinuous_lintegral_ofReal_comp_Lp [Fact (1 ≤ p)]
    (hν : ν ≪ μ) (hΦ : Continuous Φ) :
    LowerSemicontinuous (fun u : Lp F p μ ↦ ∫⁻ x, ENNReal.ofReal (Φ (u x)) ∂ν) :=
  hν.lowerSemicontinuous_lintegral_ofReal_apply_Lp (fun _ ↦ aestronglyMeasurable_const)
    (ae_of_all _ fun _ ↦ hΦ)

/-- Every Lebesgue seminorm, for any exponent `q` and any absolutely continuous measure, is norm
lower semicontinuous on `Lp`. The value `∞` is allowed, so `u ∈ Lp` need not lie in `L^q`. -/
theorem lowerSemicontinuous_eLpNorm_Lp [Fact (1 ≤ p)] (hν : ν ≪ μ) (q : ℝ≥0∞) :
    LowerSemicontinuous (fun u : Lp F p μ ↦ eLpNorm u q ν) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine isSeqClosed_iff_isClosed.mp fun u v hu huv => ?_
  obtain ⟨s, -, hs⟩ := (tendstoInMeasure_of_tendsto_Lp huv).exists_seq_tendsto_ae
  calc eLpNorm v q ν ≤ liminf (fun n ↦ eLpNorm (u (s n)) q ν) atTop :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (Lp.aestronglyMeasurable _).mono_ac hν) _
          ((Lp.aestronglyMeasurable _).mono_ac hν) (hν.ae_le hs)
    _ ≤ c := liminf_le_of_frequently_le (Frequently.of_forall fun n ↦ hu (s n))

variable [NormedSpace ℝ F]

/-- Sublevels of the extended integral of the positive part of a continuous convex integrand
are convex. No integrability assumption on the integrand is required. -/
theorem convex_setOf_lintegral_ofReal_comp_Lp_le
    (hν : ν ≪ μ) (hcont : Continuous Φ) (hΦ : ConvexOn ℝ univ Φ) (c : ℝ≥0∞) :
    Convex ℝ {u : Lp F p μ | ∫⁻ x, ENNReal.ofReal (Φ (u x)) ∂ν ≤ c} :=
  hν.convex_setOf_lintegral_ofReal_apply_Lp_le (Φ := fun _ z ↦ Φ z)
    (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ fun _ ↦ hcont)
    (ae_of_all _ fun _ ↦ hΦ) c

/-- A continuous convex potential has weakly lower semicontinuous extended integral on `Lp`.
The value `∞` is allowed, so this applies before the effective domain of the potential has been
identified. The integrating measure can incorporate a nonnegative weight. -/
theorem lowerSemicontinuous_lintegral_ofReal_comp_toWeakSpace_symm [Fact (1 ≤ p)]
    (hν : ν ≪ μ) (hΦ : Continuous Φ) (hconv : ConvexOn ℝ univ Φ) :
    LowerSemicontinuous (fun u : WeakSpace ℝ (Lp F p μ) ↦
      ∫⁻ x, ENNReal.ofReal (Φ ((toWeakSpace ℝ (Lp F p μ)).symm u x)) ∂ν) :=
  hν.lowerSemicontinuous_lintegral_ofReal_apply_toWeakSpace_symm
    (fun _ ↦ aestronglyMeasurable_const) (ae_of_all _ fun _ ↦ hΦ) (ae_of_all _ fun _ ↦ hconv)

/-- The extended integral of the squared norm is weakly lower semicontinuous on `Lp`. -/
theorem lowerSemicontinuous_lintegral_norm_sq_comp_toWeakSpace_symm [Fact (1 ≤ p)] :
    LowerSemicontinuous (fun u : WeakSpace ℝ (Lp F p μ) ↦
      ∫⁻ x, ENNReal.ofReal (‖(toWeakSpace ℝ (Lp F p μ)).symm u x‖ ^ 2) ∂μ) :=
  lowerSemicontinuous_lintegral_ofReal_comp_toWeakSpace_symm Measure.AbsolutelyContinuous.rfl
    (by fun_prop) (convexOn_univ_norm.pow (fun x _ ↦ norm_nonneg x) 2)

/-- The functional `u ↦ ∫ k * (u⁺) ^ r` as an integral for the measure with density `k`. -/
private theorem lintegral_mul_ofReal_rpow_eq_withDensity (hν : ν ≪ μ) {k : α → ℝ≥0∞}
    (hk : AEMeasurable k ν) (r : ℝ) (u : Lp ℝ p μ) :
    ∫⁻ x, k x * ENNReal.ofReal (u x) ^ r ∂ν =
      ∫⁻ x, ENNReal.ofReal (u x) ^ r ∂(ν.withDensity k) :=
  (lintegral_withDensity_eq_lintegral_mul₀ hk
    (((Lp.aestronglyMeasurable u).mono_ac hν).aemeasurable.ennreal_ofReal.pow_const _)).symm

/-- Let `r ≤ 0`, let `ν ≪ μ`, and let `k` be a `ν`-almost everywhere measurable weight with values
in `[0, ∞]`. The functional `u ↦ ∫ k * (u⁺) ^ r dν`, with `u⁺` the positive part of `u`, is convex
on the real space `Lp`, with coefficients in `ℝ≥0`. For `r < 0` the integrand is `k * ∞` where
`u ≤ 0`. -/
theorem convexOn_lintegral_mul_ofReal_rpow_Lp (hν : ν ≪ μ) {k : α → ℝ≥0∞} (hk : AEMeasurable k ν)
    {r : ℝ} (hr : r ≤ 0) :
    ConvexOn ℝ≥0 univ fun u : Lp ℝ p μ ↦ ∫⁻ x, k x * ENNReal.ofReal (u x) ^ r ∂ν := by
  simp only [lintegral_mul_ofReal_rpow_eq_withDensity hν hk]
  have hac := (withDensity_absolutelyContinuous ν k).trans hν
  exact hac.convexOn_lintegral_apply_Lp (Ψ := fun _ x ↦ ENNReal.ofReal x ^ r)
    (fun u ↦ ((Lp.aestronglyMeasurable u).mono_ac hac).aemeasurable.ennreal_ofReal.pow_const _)
    (.of_forall fun _ ↦ Real.convexOn_ennreal_ofReal_rpow_of_nonpos hr)

/-- Let `r ≤ 0`, let `ν ≪ μ`, and let `k` be a `ν`-almost everywhere measurable weight with values
in `[0, ∞]`. The functional `u ↦ ∫ k * (u⁺) ^ r dν`, with `u⁺` the positive part of `u`, is weakly
lower semicontinuous on the real space `Lp`, `1 ≤ p`. -/
theorem lowerSemicontinuous_lintegral_mul_ofReal_rpow_comp_toWeakSpace_symm [Fact (1 ≤ p)]
    (hν : ν ≪ μ) {k : α → ℝ≥0∞} (hk : AEMeasurable k ν) {r : ℝ} (hr : r ≤ 0) :
    LowerSemicontinuous (fun u : WeakSpace ℝ (Lp ℝ p μ) ↦
      ∫⁻ x, k x * ENNReal.ofReal ((toWeakSpace ℝ (Lp ℝ p μ)).symm u x) ^ r ∂ν) := by
  simp only [lintegral_mul_ofReal_rpow_eq_withDensity hν hk]
  have hac := (withDensity_absolutelyContinuous ν k).trans hν
  exact hac.lowerSemicontinuous_lintegral_apply_toWeakSpace_symm
    (Ψ := fun _ x ↦ ENNReal.ofReal x ^ r)
    (fun u ↦ ((Lp.aestronglyMeasurable u).mono_ac hac).aemeasurable.ennreal_ofReal.pow_const _)
    (.of_forall fun _ ↦
      (ENNReal.continuous_rpow_const.comp ENNReal.continuous_ofReal).lowerSemicontinuous)
    (.of_forall fun _ ↦ Real.convexOn_ennreal_ofReal_rpow_of_nonpos hr)

/-- On `L²`, the integral of the modular `√(1 + v²) - 1` over a set is continuous in `v`. The
modular is at most `v² / 2`, so the integral is finite, and its local Lipschitz bound
`|g(a) - g(b)| ≤ |a - b| (|a| + |b|)` gives `|∫ g(b) - ∫ g(a)| ≤ ‖b - a‖ (‖b‖ + ‖a‖)` by the
Cauchy–Schwarz inequality. -/
theorem continuous_setIntegral_sqrt_one_add_sq_sub_one (t : Set α) :
    Continuous fun v : Lp ℝ 2 ν ↦ ∫ x in t, (√(1 + v x ^ 2) - 1) ∂ν := by
  have hint (v : Lp ℝ 2 ν) : Integrable (fun x ↦ √(1 + v x ^ 2) - 1) ν := by
    refine ((Lp.memLp v).integrable_sq.div_const 2).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.one_le_sqrt_one_add_sq _))]
    exact Real.sqrt_one_add_sq_sub_one_le_sq_div_two _
  have hbound (a b : Lp ℝ 2 ν) :
      dist (∫ x in t, (√(1 + b x ^ 2) - 1) ∂ν) (∫ x in t, (√(1 + a x ^ 2) - 1) ∂ν) ≤
        ‖b - a‖ * ‖b‖ + ‖b - a‖ * ‖a‖ := by
    have hba := (Lp.memLp (b - a)).norm
    have hi1 : Integrable (fun x ↦ ‖(b - a) x‖ * ‖b x‖) ν := hba.integrable_mul (Lp.memLp b).norm
    have hi2 : Integrable (fun x ↦ ‖(b - a) x‖ * ‖a x‖) ν := hba.integrable_mul (Lp.memLp a).norm
    rw [Real.dist_eq, ← integral_sub (hint b).integrableOn
      (hint a).integrableOn]
    calc |∫ x in t, ((√(1 + b x ^ 2) - 1) - (√(1 + a x ^ 2) - 1)) ∂ν|
        ≤ ∫ x in t, (‖(b - a) x‖ * ‖b x‖ + ‖(b - a) x‖ * ‖a x‖) ∂ν := by
          refine abs_integral_le_integral_abs.trans
            (integral_mono_ae ?_ (hi1.add hi2).integrableOn ?_)
          · exact ((hint b).sub
              (hint a)).integrableOn.abs
          · filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub b a)] with x hx
            rw [hx, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
              sub_sub_sub_cancel_right, ← mul_add]
            exact (Real.abs_sqrt_one_add_sq_sub_sqrt_one_add_sq_le _ _).trans
              (half_le_self (by positivity))
      _ ≤ ∫ x, (‖(b - a) x‖ * ‖b x‖ + ‖(b - a) x‖ * ‖a x‖) ∂ν :=
          setIntegral_le_integral (hi1.add hi2) (ae_of_all _ fun x ↦ by positivity)
      _ ≤ ‖b - a‖ * ‖b‖ + ‖b - a‖ * ‖a‖ := by
          rw [integral_add hi1 hi2]
          exact add_le_add (Lp.integral_norm_mul_norm_le _ _) (Lp.integral_norm_mul_norm_le _ _)
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun b ↦ hbound a b) ?_
  have : Tendsto (fun b : Lp ℝ 2 ν ↦ ‖b - a‖ * ‖b‖ + ‖b - a‖ * ‖a‖) (𝓝 a)
      (𝓝 (‖a - a‖ * ‖a‖ + ‖a - a‖ * ‖a‖)) := by
    have hc : Continuous fun b : Lp ℝ 2 ν ↦ ‖b - a‖ * ‖b‖ + ‖b - a‖ * ‖a‖ := by fun_prop
    exact hc.tendsto a
  simpa using this

end TauCeti

namespace MeasureTheory.AEStronglyMeasurable

variable {α β F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
  {μ ν : Measure α} {ρ : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The Lebesgue seminorms, for any exponent `q` and any measure `ν ≪ μ`, of an almost everywhere
strongly measurable family of `Lp` functions form an almost everywhere measurable function of the
parameter. -/
theorem aemeasurable_eLpNorm_Lp {G : β → Lp F p μ} (hG : AEStronglyMeasurable G ρ)
    (hν : ν ≪ μ) (q : ℝ≥0∞) : AEMeasurable (fun b ↦ eLpNorm (G b) q ν) ρ := by
  borelize ↥(Lp F p μ)
  exact (TauCeti.lowerSemicontinuous_eLpNorm_Lp hν q).measurable.comp_aemeasurable
    hG.aemeasurable

end MeasureTheory.AEStronglyMeasurable

namespace TauCeti

variable {α β F ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup F]
  {μ : Measure α} {ρ : Measure β} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `Lʳ` distances from `U b` to the members `A i b` of almost everywhere strongly measurable
`Lp`-valued functions are almost everywhere measurable in `b` when `A (ns k) b → U b` in `Lʳ` at
almost every `b` along some sequence `ns k`. -/
theorem aemeasurable_eLpNorm_sub_of_ae_tendsto {A : ι → β → Lp F p μ}
    (hA : ∀ i, AEStronglyMeasurable (A i) ρ) {r : ℝ≥0∞} {U : β → α → F} {ns : ℕ → ι}
    (hae : ∀ᵐ b ∂ρ, Tendsto (fun k ↦ eLpNorm (U b - ⇑(A (ns k) b)) r μ) atTop (𝓝 0))
    (i : ι) : AEMeasurable (fun b ↦ eLpNorm (U b - ⇑(A i b)) r μ) ρ := by
  refine ENNReal.aemeasurable_of_tendsto
    (f := fun k b ↦ eLpNorm (⇑(A (ns k) b) - ⇑(A i b)) r μ) (fun k ↦ ?_)
    (by filter_upwards [hae] with b hb using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub hb)
  exact (((hA _).sub (hA i)).aemeasurable_eLpNorm_Lp .rfl r).congr
    (.of_forall fun b ↦ eLpNorm_congr_ae (Lp.coeFn_sub _ _))

end TauCeti
