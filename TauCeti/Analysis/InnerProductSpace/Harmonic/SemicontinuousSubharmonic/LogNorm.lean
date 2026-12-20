/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# The logarithm of the norm is subharmonic

Let `E` be a finite-dimensional real inner product space of dimension `n ≥ 2`. Away from the
origin the Laplacian of `x ↦ log ‖x‖` is `(n - 2) / ‖x‖²` (`TauCeti.laplacian_log_norm_of_ne`),
which is nonnegative, so `x ↦ log ‖x - a‖` is a continuous subharmonic function on the complement
of `a`; in the plane it is harmonic there. With the value `-∞` at the pole, that is, as the
extended-real function `x ↦ log ‖x - a‖ₑ` (`ENNReal.log`), it is subharmonic on the whole space in
the sense of `TauCeti.ESubharmonicOn`. The sub-mean-value inequality at the pole holds because the
value there is `-∞`, and elsewhere it holds on the small spheres that avoid the pole; the local
criterion `UpperSemicontinuousOn.eSubharmonicOn_of_frequently_mul_le_erealIntegral_toSphere` turns
this into the inequality on every sphere, including those that enclose the pole.

This function is the basic example of a subharmonic function taking the value `-∞`. Its integral
over the sphere of radius `r` about the pole is the surface measure of the unit sphere times
`log r`: its means there are `log r`, nondecreasing in `r` and tending to its value `-∞` at the
pole as `r → 0`. It is nevertheless locally integrable (`TauCeti.locallyIntegrable_log_norm_sub`),
and over a compact set its extended-real integral is the finite Bochner integral of
`log ‖x - a‖`, the pole being a null set.

In dimension one `log |x|` is concave on each half-line and is not subharmonic, so the hypothesis
`2 ≤ n` is needed.

## Main declarations

* `TauCeti.subharmonicOn_log_norm_sub`: `x ↦ log ‖x - a‖` is subharmonic on the complement of
  `a`.
* `TauCeti.eSubharmonicOn_log_eNorm_sub`: `x ↦ log ‖x - a‖ₑ`, equal to `-∞` at `a`, is
  subharmonic in the sense of functions with values in `[-∞, ∞)`, and so are its nonnegative
  multiples (`TauCeti.eSubharmonicOn_mul_log_eNorm_sub`).
* `TauCeti.erealIntegral_toSphere_log_eNorm_sub`: its integral over the sphere of radius `r`
  about `a` is the surface measure of the unit sphere times `log |r|`.
* `TauCeti.monotoneOn_erealIntegral_toSphere_log_eNorm_sub` and
  `TauCeti.tendsto_erealIntegral_toSphere_log_eNorm_sub`: these sphere integrals are nondecreasing
  in the radius and tend to `-∞` as the radius tends to `0`.
* `TauCeti.erealIntegral_restrict_log_eNorm_sub`: its extended-real integral over a compact set is
  the Bochner integral of `log ‖x - a‖`, which is integrable there by
  `TauCeti.locallyIntegrable_log_norm_sub`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4.
-/

public section

namespace TauCeti

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In dimension at least two, `x ↦ log ‖x - a‖` is subharmonic on the complement of `a`: it is
smooth there, with Laplacian `(dim E - 2) / ‖x - a‖² ≥ 0`. -/
theorem subharmonicOn_log_norm_sub (hE : 2 ≤ Module.finrank ℝ E) (a : E) :
    SubharmonicOn (fun x ↦ Real.log ‖x - a‖) {a}ᶜ := by
  have hcont : ∀ x ∈ ({a}ᶜ : Set E), ContDiffAt ℝ 2 (fun y ↦ Real.log ‖y - a‖) x := fun x hx ↦
    (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))).comp x
      ((contDiffAt_norm ℝ (sub_ne_zero.2 hx)).comp x (contDiffAt_id.sub contDiffAt_const))
  refine ContDiffOn.subharmonicOn_of_laplacian_nonneg (fun x hx ↦ (hcont x hx).contDiffWithinAt)
    isOpen_compl_singleton fun x hx ↦ ?_
  have hshift := congrFun (laplacian_comp_add_right (fun y : E ↦ Real.log ‖y‖) (-a)) x
  simp only [← sub_eq_add_neg] at hshift
  rw [hshift, laplacian_log_norm_of_ne (sub_ne_zero.2 hx)]
  have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hE
  exact div_nonneg (by linarith) (sq_nonneg _)

/-- **Nonnegative multiples of the logarithm of the norm are subharmonic.** In dimension at least
two and for `c ≥ 0`, the function `x ↦ c * log ‖x - a‖ₑ`, equal to `-∞` at `a` when `c > 0`, is
subharmonic on every set in the sense of functions with values in `[-∞, ∞)`, including on the sets
containing the pole. -/
theorem eSubharmonicOn_mul_log_eNorm_sub (hE : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : 0 ≤ c)
    (a : E) {U : Set E} : ESubharmonicOn (fun x ↦ (c : EReal) * ENNReal.log ‖x - a‖ₑ) U := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa only [EReal.coe_zero, zero_mul] using eSubharmonicOn_const (E := E) EReal.zero_ne_top
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  -- Off the pole, the function is the continuous subharmonic function `c * log ‖x - a‖`.
  have hoff : ESubharmonicOn (fun x ↦ (c : EReal) * ENNReal.log ‖x - a‖ₑ) {a}ᶜ :=
    ((subharmonicOn_log_norm_sub hE a).const_smul hc.le).eSubharmonicOn.congr fun x hx ↦ by
      rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx))]
      simp only [Pi.smul_apply, smul_eq_mul, EReal.coe_mul]
  -- Multiplication by the nonzero real `c` is continuous on `[-∞, ∞]`.
  have hmul : Continuous fun y : EReal ↦ (c : EReal) * y := by
    have hc0 : (c : EReal) ≠ 0 := EReal.coe_ne_zero.2 hc.ne'
    refine continuous_iff_continuousAt.2 fun y ↦ ?_
    exact (EReal.continuousAt_mul (.inl hc0) (.inl hc0) (.inl (EReal.coe_ne_bot c))
      (.inl (EReal.coe_ne_top c))).comp (continuous_const.prodMk continuous_id).continuousAt
  have hcont : Continuous fun x ↦ (c : EReal) * ENNReal.log ‖x - a‖ₑ :=
    hmul.comp (ENNReal.continuous_log.comp (continuous_id.sub continuous_const).eNorm)
  refine ESubharmonicOn.mono ?_ (subset_univ U)
  have hbot : (c : EReal) * ENNReal.log ‖a - a‖ₑ = ⊥ := by
    rw [sub_self, eNorm_zero, ENNReal.log_zero, EReal.coe_mul_bot_of_pos hc]
  have hne : ∀ x ∈ univ, (c : EReal) * ENNReal.log ‖x - a‖ₑ ≠ ⊤ := fun x _ ↦ by
    rcases eq_or_ne x a with rfl | hx
    · rw [hbot]
      exact bot_ne_top
    · rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)),
        ← EReal.coe_mul]
      exact EReal.coe_ne_top _
  refine (hcont.upperSemicontinuous.upperSemicontinuousOn univ)
    |>.eSubharmonicOn_of_frequently_mul_le_erealIntegral_toSphere hne fun x _ ↦ ?_
  rcases eq_or_ne x a with rfl | hx
  · -- At the pole the value is `-∞`, below every sphere integral.
    refine Frequently.of_forall fun r ↦ ?_
    rw [hbot,
      EReal.coe_mul_bot_of_pos (volume : Measure E).toSphere_real_univ_pos]
    exact bot_le
  · exact (hoff.eventually_mul_le_erealIntegral_toSphere
      (isOpen_compl_singleton.mem_nhds hx)).frequently

/-- **The logarithm of the norm is subharmonic.** In dimension at least two, the function
`x ↦ log ‖x - a‖ₑ`, equal to `-∞` at `a`, is subharmonic on every set in the sense of functions
with values in `[-∞, ∞)`, including on the sets containing the pole. -/
theorem eSubharmonicOn_log_eNorm_sub (hE : 2 ≤ Module.finrank ℝ E) (a : E) {U : Set E} :
    ESubharmonicOn (fun x ↦ ENNReal.log ‖x - a‖ₑ) U := by
  simpa only [EReal.coe_one, one_mul] using eSubharmonicOn_mul_log_eNorm_sub hE zero_le_one a

/-- **The sphere means of the logarithm of the norm about its pole.** The integral of
`x ↦ log ‖x - a‖ₑ` over the sphere of radius `r` about `a` is the total surface measure of the unit
sphere times `log |r|`: the mean of `log ‖x - a‖` over that sphere is `log |r|`, and `-∞` when
`r = 0`. -/
theorem erealIntegral_toSphere_log_eNorm_sub (a : E) (r : ℝ) :
    erealIntegral (volume : Measure E).toSphere (fun θ ↦ ENNReal.log ‖a + r • (θ : E) - a‖ₑ) =
      ((volume : Measure E).toSphere.real univ : EReal) * ENNReal.log ‖r‖ₑ := by
  have h (θ : sphere (0 : E) 1) : ‖a + r • (θ : E) - a‖ₑ = ‖r‖ₑ := by
    rw [add_sub_cancel_left, eNorm_smul, ← ofReal_norm (θ : E),
      norm_eq_of_mem_sphere θ, ENNReal.ofReal_one, mul_one]
  simp_rw [h]
  exact erealIntegral_const _

/-- The integrals of `x ↦ log ‖x - a‖ₑ` over the spheres about its pole are nondecreasing in the
radius. -/
theorem monotoneOn_erealIntegral_toSphere_log_eNorm_sub (a : E) :
    MonotoneOn (fun r : ℝ ↦
      erealIntegral (volume : Measure E).toSphere fun θ ↦ ENNReal.log ‖a + r • (θ : E) - a‖ₑ)
      (Ici 0) := by
  intro r hr s hs hrs
  simp only [erealIntegral_toSphere_log_eNorm_sub]
  refine mul_le_mul_of_nonneg_left (ENNReal.log_le_log ?_) (EReal.coe_nonneg.2 measureReal_nonneg)
  rw [Real.eNorm_of_nonneg hr, Real.eNorm_of_nonneg hs]
  exact ENNReal.ofReal_le_ofReal hrs

/-- The integrals of `x ↦ log ‖x - a‖ₑ` over the spheres about its pole tend to `-∞`, its value at
the pole, as the radius tends to `0`. -/
theorem tendsto_erealIntegral_toSphere_log_eNorm_sub [Nontrivial E] (a : E) :
    Tendsto (fun r : ℝ ↦
      erealIntegral (volume : Measure E).toSphere fun θ ↦ ENNReal.log ‖a + r • (θ : E) - a‖ₑ)
      (𝓝 0) (𝓝 ⊥) := by
  set σ : ℝ := (volume : Measure E).toSphere.real univ
  have hσ : 0 < σ := (volume : Measure E).toSphere_real_univ_pos
  -- `log |r| → -∞` as `r → 0`, and multiplication by `σ > 0` is continuous at `-∞`.
  have hlog : Tendsto (fun r : ℝ ↦ ENNReal.log ‖r‖ₑ) (𝓝 0) (𝓝 ⊥) := by
    have h := (ENNReal.continuous_log.comp continuous_eNorm).tendsto (0 : ℝ)
    rwa [Function.comp_apply, eNorm_zero, ENNReal.log_zero] at h
  simp_rw [erealIntegral_toSphere_log_eNorm_sub]
  rw [← EReal.coe_mul_bot_of_pos hσ]
  exact EReal.Tendsto.const_mul hlog (.inl (EReal.coe_ne_bot σ)) (.inl (EReal.coe_ne_top σ))

/-- **The extended-real integral of the logarithm of the norm is its Bochner integral.** In
positive dimension, over every compact set `K` the extended-real integral of `x ↦ log ‖x - a‖ₑ` is
the Bochner integral of `log ‖x - a‖`: although the function equals `-∞` at `a`, a single point is
a null set, and `log ‖x - a‖` is integrable on `K` by `TauCeti.locallyIntegrable_log_norm_sub`. -/
theorem erealIntegral_restrict_log_eNorm_sub [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {K : Set E} (hK : IsCompact K) (a : E) :
    erealIntegral (μ.restrict K) (fun x ↦ ENNReal.log ‖x - a‖ₑ) =
      ((∫ x in K, Real.log ‖x - a‖ ∂μ : ℝ) : EReal) := by
  have hint : IntegrableOn (fun x ↦ Real.log ‖x - a‖) K μ := by
    simp_rw [norm_sub_rev _ a]
    exact (locallyIntegrable_log_norm_sub a).integrableOn_isCompact hK
  rw [← erealIntegral_coe hint]
  refine erealIntegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := μ) a)] with x hx
  rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx))]

end TauCeti
