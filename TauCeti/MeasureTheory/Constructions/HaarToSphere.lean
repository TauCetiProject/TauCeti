/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen, Giada Franz
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Module.Ball.Rescale.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.BallRadius
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration in polar coordinates

Let `E` be a nontrivial finite-dimensional real normed space of dimension `d` with an additive
Haar measure `μ`.  Mathlib's `MeasureTheory.Measure.measurePreserving_homeomorphUnitSphereProd`
identifies `μ` on `E \ {0}` with the product of the surface measure `μ.toSphere` on the unit
sphere and the radial measure `r ^ (d - 1) dr` on `(0, ∞)`, but upstream only integrates radial
functions against it (`MeasureTheory.integral_fun_norm_addHaar`).  This file records the
integral formula for an arbitrary integrable function, in both orders of integration,

`∫ x, f x ∂μ = ∫ u ∈ S, ∫ r in (0, ∞), r ^ (d - 1) • f (r • u) ∂μ.toSphere`
`             = ∫ r in (0, ∞), r ^ (d - 1) • ∫ u ∈ S, f (r • u) ∂μ.toSphere`,

and uses the first for a radial fundamental theorem of calculus: for a `C¹` function `f` with
compact support,

`∫ x, ‖x‖ ^ (-d) * f' x x ∂μ = -(d * μ (ball 0 1)) * f 0`.

In the language of distributions the second formula says that the vector field `x / ‖x‖ ^ d`
has divergence `d μ(ball 0 1) δ₀`; it is the flux computation behind the fundamental solution of
the Laplacian.

Measurable sets with null positive-ray slices are Haar-null; radial graphs are a special case.
Haar almost-everywhere predicates also transfer to sphere directions and positive radii.

Public formalization references:
[lean-eval-submissions](https://github.com/frenzymath/lean-eval-submissions) and
[PoincareConjecture](https://github.com/frenzymath/PoincareConjecture).

## Main declarations

* `TauCeti.integral_volumeIoiPow`: integration against Mathlib's radial measure
  `MeasureTheory.Measure.volumeIoiPow k` is integration on `(0, ∞)` against the weight `r ^ k`.
* `TauCeti.integral_eq_integral_toSphere_integral_Ioi`: integration in polar coordinates, with
  the sphere variable outermost.
* `TauCeti.integral_eq_integral_Ioi_integral_toSphere`: integration in polar coordinates, with
  the radial variable outermost.
* `TauCeti.integrable_iff_integrable_prod_toSphere`: a function is integrable if and only if its
  transport to the product of the unit sphere and the positive half-line is integrable.
* `MeasureTheory.Integrable.ae_toSphere_integrableOn_Ioi_pow_smul`: for an integrable function,
  the weighted restriction `r ↦ r ^ (d - 1) • f (r • u)` to almost every ray is integrable.
* `TauCeti.lintegral_volumeIoiPow`, `TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`: the
  analogues of the first two for nonnegative functions, with no integrability hypothesis.
* `TauCeti.setIntegral_eq_integral_toSphere_integral_Ioo` and
  `TauCeti.setLIntegral_eq_lintegral_toSphere_lintegral_Ioo`: polar integration over a measurable
  set whose positive radial sections are intervals, with a direction-dependent upper endpoint.
* `TauCeti.lintegral_fun_norm_addHaar`: the lower integral of a radial function `x ↦ f ‖x‖` is
  `d μ(ball 0 1) ∫⁻ r in (0, ∞), rᵈ⁻¹ f r`; `TauCeti.setLIntegral_preimage_norm_Ioo_le` bounds its
  integral over an annulus.
* `TauCeti.quasiMeasurePreserving_norm`: the norm maps `μ` to a measure absolutely continuous with
  respect to Lebesgue measure on `ℝ`, so almost-everywhere properties of radii hold at almost every
  point; `TauCeti.ae_restrict_preimage_norm` is the restricted form.
* `TauCeti.integral_norm_rpow_neg_finrank_mul_fderiv_apply_self`: the radial fundamental theorem
  of calculus.
* `ContinuousOn.integral_toSphere_smul`: the sphere integrals `r ↦ ∫ u ∈ S, f (r • u)` depend
  continuously on the radius `r ∈ [0, R]` when `f` is continuous on the closed ball of radius
  `R`; `ContinuousOn.integral_toSphere_smul_uncurry` allows the integrand to depend on the
  direction `u` as well, and the radius to range over `[a, R]` for `f` continuous on a shell.
* `ContinuousOn.integrable_toSphere_comp_add_smul`: a function continuous on `closedBall x r` is
  integrable over the sphere of radius `r` about `x`, parametrized by the unit sphere.
* `TauCeti.setIntegral_ball_zero_eq_integral_Ioo`,
  `TauCeti.integral_Ioo_pow_mul_toSphere_real_univ`: integration over a ball about the origin in
  polar coordinates, and the corresponding formula for the measure of the ball.
  `TauCeti.setLIntegral_ball_zero_eq_lintegral_toSphere_lintegral_Ioo` is the `ℝ≥0∞` version,
  requiring measurability only of the ball indicator of the density.
* `TauCeti.mul_le_setIntegral_ball_zero_of_forall_mul_le_integral_toSphere`,
  `TauCeti.setIntegral_ball_zero_le_mul_of_forall_integral_toSphere_le`: a lower or upper bound on
  the sphere integrals at every smaller radius gives the same bound on the ball integral.
* `TauCeti.setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo`: integration over a spherical
  shell about the origin in polar coordinates.
* `TauCeti.integrableOn_fun_norm_sub_addHaar`: a function of the distance to a point `c` is
  integrable on a ball about `c` if and only if its radial integrand is integrable.
* `TauCeti.setIntegral_ball_fun_norm_addHaar`: the integral of a radial function over a ball about
  the origin in polar coordinates; `TauCeti.integral_fun_norm_addHaar_of_forall_lt_eq_zero` is the
  integral over the whole space of a radial function that vanishes outside such a ball.
* `MeasureTheory.LocallyIntegrable.locallyIntegrableOn_Ioi_of_comp_norm`: the profile of a
  locally integrable radial function is locally integrable on `(0, ∞)`.
* `TauCeti.integrable_iff_integrableOn_Ioi_of_radial`,
  `TauCeti.integral_eq_smul_integral_Ioi_of_radial`,
  `TauCeti.integral_eq_mul_integral_Ioi_of_radial`: integrability and polar-coordinate integral of
  a radial function along a unit ray.
* `LinearIsometryEquiv.map_toSphere`: a linear isometric equivalence carries the surface
  measure of `μ` to the surface measure of the image of `μ`.
* `LinearIsometryEquiv.measurePreserving_toSphere`: a linear isometric self-equivalence preserves
  the surface measure of every additive Haar measure.
* `MeasureTheory.Measure.isNegInvariant_toSphere`, `MeasureTheory.Measure.integral_coe_toSphere`,
  `MeasureTheory.Measure.integral_inner_coe_toSphere`: the sphere measure is antipodally
  invariant and has barycentre zero.
* `MeasureTheory.Measure.toSphere_singleton`: points are null in dimension at least two.
* `ContinuousOn.hasDerivAt_setIntegral_ball`: the derivative in the radius of the integral of a
  continuous function over a ball is its integral over the sphere of that radius.
* `TauCeti.hasDerivAt_setIntegral_ball_comp`: Reynolds transport on a ball of moving radius,
  for an integrand `C¹` near the closed ball.
* `ContDiff.hasDerivAt_integral_toSphere_add_smul`: the derivative in the radius of the integral
  of a `C¹` function over a sphere is the integral of its radial derivative.

The antipodal-invariance and singleton lemmas are adapted from Giada Franz's local
formalization of Hersch's balancing lemma. `TauCeti.hasDerivAt_setIntegral_ball_comp` is adapted
from `PDE.Analysis.hasDerivAt_ballIntegral_moving` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Analysis/Calculus/MovingBall.lean`, Apache-2.0, and follows L. C. Evans, *Partial
Differential Equations*, 2nd ed., App. C.4, Theorem 6.
-/

public section

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Reconstruct a nonzero vector from its unit direction and positive radius. -/
theorem homeomorphUnitSphereProd_snd_smul_fst (x : ({0}ᶜ : Set E)) :
    ((homeomorphUnitSphereProd E x).2 : ℝ) •
      ((homeomorphUnitSphereProd E x).1 : E) = (x : E) := by
  simpa only [homeomorphUnitSphereProd_symm_apply_coe] using
    congrArg (fun y : ({0}ᶜ : Set E) ↦ (y : E))
      ((homeomorphUnitSphereProd E).symm_apply_apply x)

end TauCeti

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integration against `MeasureTheory.Measure.volumeIoiPow k` is integration on `(0, ∞)`
against the weight `r ^ k`. -/
theorem integral_volumeIoiPow (k : ℕ) (h : ℝ → F) :
    ∫ r : Ioi (0 : ℝ), h r ∂(Measure.volumeIoiPow k) = ∫ r in Ioi (0 : ℝ), r ^ k • h r := by
  rw [Measure.volumeIoiPow, integral_withDensity_eq_integral_toReal_smul
      (measurable_subtypeVal.pow_const k).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_subtype_comap measurableSet_Ioi fun r ↦ (ENNReal.ofReal (r ^ k)).toReal • h r]
  exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [ENNReal.toReal_ofReal (pow_nonneg (le_of_lt hr) _)]

/-- Lower Lebesgue integration against `MeasureTheory.Measure.volumeIoiPow k` is integration on
`(0, ∞)` against the weight `r ^ k`. No measurability hypothesis is needed. -/
theorem lintegral_volumeIoiPow (k : ℕ) (h : ℝ → ℝ≥0∞) :
    ∫⁻ r : Ioi (0 : ℝ), h r ∂(Measure.volumeIoiPow k) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ k) * h r := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul_non_measurable _
      (measurable_subtypeVal.pow_const k).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← lintegral_subtype_comap measurableSet_Ioi (fun r ↦ ENNReal.ofReal (r ^ k) * h r)]
  simp only [Pi.mul_apply]

/-- Radial-weight almost everywhere agrees with Lebesgue almost everywhere on positive radii. -/
theorem ae_volumeIoiPow_iff (k : ℕ) (P : ℝ → Prop) :
    (∀ᵐ t : Ioi (0 : ℝ) ∂Measure.volumeIoiPow k, P t) ↔
      ∀ᵐ t : ℝ, 0 < t → P t := by
  rw [Measure.volumeIoiPow, ae_withDensity_iff (by fun_prop)]
  -- The density `ENNReal.ofReal (t ^ k)` is positive at every positive radius `t`.
  refine (eventually_congr (ae_of_all _ fun t : Ioi (0 : ℝ) ↦
    imp_iff_right (ENNReal.ofReal_pos.mpr (pow_pos t.property _)).ne')).trans ?_
  exact (ae_restrict_iff_subtype measurableSet_Ioi).symm.trans (ae_restrict_iff' measurableSet_Ioi)

/-- **Integration in polar coordinates**, for nonnegative functions. A measurable function
`f : E → ℝ≥0∞` on a finite-dimensional real normed space is integrated by first integrating along
each ray `r ↦ r • u`, against the radial Jacobian `r ^ (d - 1)`, and then over the unit sphere
against `μ.toSphere`. No integrability hypothesis is needed. -/
theorem lintegral_eq_lintegral_toSphere_lintegral_Ioi {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ u : sphere (0 : E) 1, (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f (r • (u : E))) ∂μ.toSphere := by
  calc ∫⁻ x, f x ∂μ = ∫⁻ x : ({0}ᶜ : Set E), f x ∂(μ.comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
          ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
        rw [← μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (homeomorphUnitSphereProd E).measurableEmbedding]
        refine lintegral_congr fun x ↦ ?_
        exact (congrArg f (homeomorphUnitSphereProd_snd_smul_fst x)).symm
    _ = _ := by
        have hm : Measurable fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ (p.2 : ℝ) • (p.1 : E) := by
          fun_prop
        refine (lintegral_prod _ (hf.comp hm).aemeasurable).trans (lintegral_congr fun u ↦ ?_)
        exact lintegral_volumeIoiPow _ fun r ↦ f (r • (u : E))

/-- **Integration in polar coordinates against a power weight**, for nonnegative functions: for
a measurable `f : E → ℝ≥0∞` and a real `a`, the weight `‖x‖ ^ a` combines with the radial
Jacobian into `r ^ (d - 1 + a)` on each ray. No integrability hypothesis is needed. -/
theorem lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi {f : E → ℝ≥0∞}
    (hf : Measurable f) (a : ℝ) :
    ∫⁻ x, f x * ENNReal.ofReal (‖x‖ ^ a) ∂μ = ∫⁻ u : sphere (0 : E) 1, (∫⁻ r in Ioi (0 : ℝ),
      f (r • (u : E)) * ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - 1 + a))) ∂μ.toSphere := by
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (f := fun x ↦ f x * ENNReal.ofReal (‖x‖ ^ a))
    (hf.mul (measurable_norm.pow_const a).ennreal_ofReal)]
  refine lintegral_congr fun u ↦ setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [norm_smul_of_mem_sphere hr.le u, mul_left_comm, ← Real.rpow_natCast,
    ← ENNReal.ofReal_rpow_add hr, Nat.cast_sub Module.finrank_pos, Nat.cast_one]

/-- **Integration of a radial function in polar coordinates**, for nonnegative functions: for a
measurable `f : ℝ → ℝ≥0∞`,
`∫⁻ x, f ‖x‖ ∂μ = d μ(ball 0 1) ∫⁻ r in (0, ∞), r ^ (d - 1) f r`. This is the lower-integral
analogue of Mathlib's `MeasureTheory.integral_fun_norm_addHaar`, which stays meaningful (possibly
`∞`) when `f ∘ ‖·‖` is not integrable. -/
theorem lintegral_fun_norm_addHaar {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ = Module.finrank ℝ E * μ (ball 0 1) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r := by
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi (f := fun x ↦ f ‖x‖)
    (hf.comp measurable_norm)]
  -- Along every unit ray the integrand is `r ^ (d - 1) f r`, independently of the direction.
  have hray (u : sphere (0 : E) 1) :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f ‖r • (u : E)‖ =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * f r :=
    setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
  simp_rw [hray, lintegral_const, μ.toSphere_apply_univ]
  exact mul_comm _ _

/-- **The polar bound on an annulus.** For measurable `f : ℝ → ℝ≥0∞`, the integral of `f ‖x‖` over
the annulus `a < ‖x‖ < b` is at most `d μ(ball 0 1) bᵈ⁻¹ ∫_a^b f`. -/
theorem setLIntegral_preimage_norm_Ioo_le {a b : ℝ} {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b, f ‖x‖ ∂μ ≤
      Module.finrank ℝ E * μ (ball 0 1) * ENNReal.ofReal (b ^ (Module.finrank ℝ E - 1)) *
        ∫⁻ r in Ioo a b, f r := by
  rw [← lintegral_indicator (measurableSet_Ioo.preimage measurable_norm)]
  simp only [← Function.comp_apply (f := f), indicator_comp_right]
  rw [lintegral_fun_norm_addHaar (hf.indicator measurableSet_Ioo), mul_assoc _ (ENNReal.ofReal _),
    ← lintegral_indicator measurableSet_Ioo, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr _ * ?_
  -- On `(0, ∞)` the weight `rᵈ⁻¹` is at most `bᵈ⁻¹` wherever the integrand is nonzero.
  refine (setLIntegral_mono' measurableSet_Ioi fun r hr ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  by_cases hrab : r ∈ Ioo a b
  · simp only [indicator_of_mem hrab]
    gcongr ?_ * _
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mem_Ioi.1 hr).le hrab.2.le _)
  · simp [indicator_of_notMem hrab]

/-- **The norm is quasi-measure-preserving** from an additive Haar measure on a nontrivial
finite-dimensional space to Lebesgue measure on `ℝ`: the points whose norm lies in a null set of
radii form a `μ`-null set. So an almost-everywhere property of radii holds at almost every point
of `E` through `‖x‖`. -/
theorem quasiMeasurePreserving_norm : QuasiMeasurePreserving (fun x : E ↦ ‖x‖) μ volume := by
  refine ⟨measurable_norm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply measurable_norm hs, ← lintegral_indicator_one (measurable_norm hs)]
  simp only [← Pi.one_comp (fun x : E ↦ ‖x‖), indicator_comp_right]
  rw [lintegral_fun_norm_addHaar (measurable_one.indicator hs)]
  -- The radial integrand vanishes off the null set `s`.
  have h0 : ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) * s.indicator 1 r = 0 :=
    (lintegral_congr_ae ((ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hs0)).mono
      fun r hr ↦ by simp [Set.indicator_of_notMem hr])).trans lintegral_zero
  rw [h0, mul_zero]

/-- **Almost-everywhere properties of radii lift through the norm.** If `P r` holds for almost
every `r ∈ S`, then `P ‖x‖` holds for `μ`-almost every `x` with `‖x‖ ∈ S`. This is the restricted
form of `TauCeti.quasiMeasurePreserving_norm`. -/
theorem ae_restrict_preimage_norm {S : Set ℝ} (hS : MeasurableSet S) {P : ℝ → Prop}
    (hP : ∀ᵐ r ∂volume.restrict S, P r) :
    ∀ᵐ x ∂μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' S), P ‖x‖ :=
  (ae_restrict_iff' (measurable_norm hS)).2
    (quasiMeasurePreserving_norm.ae ((ae_restrict_iff' hS).1 hP))

omit [NormedSpace ℝ F] [Nontrivial E] in
/-- **Polar coordinates for integrability.** A function is integrable for `μ` if and only if its
transport `(u, r) ↦ f (r • u)` is integrable for the product of `μ.toSphere` and the radial
measure. -/
theorem integrable_iff_integrable_prod_toSphere (f : E → F) :
    Integrable f μ ↔
      Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ((p.2 : ℝ) • (p.1 : E)))
        (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : IsEmpty (sphere (0 : E) 1) :=
      ⟨fun θ ↦ by simpa [Subsingleton.elim (θ : E) 0] using norm_eq_of_mem_sphere θ⟩
    exact iff_of_true .of_subsingleton .of_isEmpty
  have hg : (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ((p.2 : ℝ) • (p.1 : E))) ∘
      homeomorphUnitSphereProd E = f ∘ Subtype.val :=
    funext fun x ↦ congrArg f (homeomorphUnitSphereProd_snd_smul_fst x)
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (homeomorphUnitSphereProd E).measurableEmbedding, hg,
    ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl, IntegrableOn,
    restrict_compl_singleton]

omit [Nontrivial E] in
/-- On a finite-dimensional real normed space of dimension `d` with an additive Haar measure, for an
integrable function `f`, the weighted restriction `r ↦ r ^ (d - 1) • f (r • u)` to almost every ray
from the origin is integrable on `(0, ∞)`. -/
theorem _root_.MeasureTheory.Integrable.ae_toSphere_integrableOn_Ioi_pow_smul {f : E → F}
    (hf : Integrable f μ) :
    ∀ᵐ u : sphere (0 : E) 1 ∂μ.toSphere,
      IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • f (r • (u : E))) (Ioi 0) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ae_of_all _ fun u ↦ isEmptyElim u
  filter_upwards [((integrable_iff_integrable_prod_toSphere f).1 hf).prod_right_ae] with u hu
  refine (integrable_fun_norm_addHaar μ).1 ((integrable_iff_integrable_prod_toSphere _).2 ?_)
  refine (hu.comp_snd μ.toSphere).congr (ae_of_all _ fun p ↦ ?_)
  simp only [norm_smul_of_mem_sphere (le_of_lt p.2.property)]

/-- The polar-coordinate identification of `μ` with the product of `μ.toSphere` and the radial
measure, for an integrable function: the transported integrand is integrable for the product
measure, and integrates to `∫ f ∂μ`. -/
theorem integrable_and_integral_eq_integral_prod_toSphere (f : E → F)
    (hf : Integrable f μ) :
    Integrable (fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ f ((p.2 : ℝ) • (p.1 : E)))
        (μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) ∧
      ∫ x, f x ∂μ = ∫ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  set k := Module.finrank ℝ E - 1
  have hmp := μ.measurePreserving_homeomorphUnitSphereProd
  have hemb := (homeomorphUnitSphereProd E).measurableEmbedding
  set g : sphere (0 : E) 1 × Ioi (0 : ℝ) → F := fun p ↦ f ((p.2 : ℝ) • (p.1 : E))
  refine ⟨(integrable_iff_integrable_prod_toSphere f).1 hf, ?_⟩
  calc ∫ x, f x ∂μ = ∫ x : ({0}ᶜ : Set E), f x ∂(μ.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl f,
          restrict_compl_singleton]
    _ = ∫ p, g p ∂(μ.toSphere.prod (Measure.volumeIoiPow k)) := by
        rw [← hmp.integral_comp hemb g]
        exact integral_congr_ae (ae_of_all _ fun x ↦
          (congrArg f (homeomorphUnitSphereProd_snd_smul_fst x)).symm)

/-- **Integration in polar coordinates.** An integrable function on a finite-dimensional real
normed space is integrated by first integrating along each ray `r ↦ r • u`, against the radial
Jacobian `r ^ (d - 1)`, and then over the unit sphere against `μ.toSphere`. -/
theorem integral_eq_integral_toSphere_integral_Ioi (f : E → F) (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ u : sphere (0 : E) 1, (∫ r in Ioi (0 : ℝ),
      r ^ (Module.finrank ℝ E - 1) • f (r • (u : E))) ∂μ.toSphere := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_integral_prod_toSphere f hf
  rw [heq, integral_prod _ hint]
  exact integral_congr_ae (ae_of_all _ fun u ↦
    integral_volumeIoiPow (Module.finrank ℝ E - 1) fun r ↦ f (r • (u : E)))

/-- **Integration in polar coordinates, radial variable outermost.** An integrable function on a
finite-dimensional real normed space is integrated by first integrating over the sphere of radius
`r` (parametrized by the unit sphere against `μ.toSphere`), and then in `r` against the radial
Jacobian `r ^ (d - 1)`. -/
theorem integral_eq_integral_Ioi_integral_toSphere (f : E → F) (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
      ∫ u : sphere (0 : E) 1, f (r • (u : E)) ∂μ.toSphere := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_integral_prod_toSphere f hf
  rw [heq, integral_prod_symm _ hint]
  exact integral_volumeIoiPow (Module.finrank ℝ E - 1)
    fun r ↦ ∫ u : sphere (0 : E) 1, f (r • (u : E)) ∂μ.toSphere

omit [Nontrivial E] in
/-- The integral over the sphere of radius `r` about the origin, parametrized by the unit sphere,
of a function `g (r • u) u` of the point and of the direction depends continuously on
`r ∈ [a, R]`, `0 ≤ a`, when `g` is jointly continuous on
`(closedBall 0 R \ ball 0 a) ×ˢ sphere 0 1`. -/
theorem _root_.ContinuousOn.integral_toSphere_smul_uncurry {g : E → E → F} {a R : ℝ} (ha : 0 ≤ a)
    (hg : ContinuousOn (Function.uncurry g)
      ((closedBall (0 : E) R \ ball 0 a) ×ˢ sphere (0 : E) 1)) :
    ContinuousOn (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, g (r • (u : E)) u ∂μ.toSphere)
      (Icc a R) := by
  obtain ⟨C, hC⟩ := (((isCompact_closedBall (0 : E) R).diff isOpen_ball).prod
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hg
  have hmem : ∀ r ∈ Icc a R, ∀ u : sphere (0 : E) 1,
      (r • (u : E), (u : E)) ∈ (closedBall (0 : E) R \ ball 0 a) ×ˢ sphere (0 : E) 1 := by
    intro r hr u
    have hn : ‖r • (u : E)‖ = r := norm_smul_of_mem_sphere (ha.trans hr.1) u
    exact ⟨⟨mem_closedBall_zero_iff.2 (hn.trans_le hr.2),
      fun h ↦ (mem_ball_zero_iff.1 h).not_ge (hn.symm ▸ hr.1)⟩, u.property⟩
  refine continuousOn_of_dominated (bound := fun _ ↦ C) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    (integrable_const C) (ae_of_all _ fun u ↦ ?_)
  · exact (hg.comp_continuous ((continuous_const.smul continuous_subtypeVal).prodMk
      continuous_subtypeVal) (hmem r hr)).aestronglyMeasurable
  · exact ae_of_all _ fun u ↦ hC _ (hmem r hr u)
  · exact hg.comp ((continuous_id.smul continuous_const).prodMk continuous_const).continuousOn
      fun r hr ↦ hmem r hr u

omit [Nontrivial E] in
/-- The integral of `f` over the sphere of radius `r` about the origin, parametrized by the unit
sphere, depends continuously on `r ∈ [0, R]` when `f` is continuous on the closed ball of radius
`R`. -/
theorem _root_.ContinuousOn.integral_toSphere_smul {f : E → F} {R : ℝ}
    (hf : ContinuousOn f (closedBall (0 : E) R)) :
    ContinuousOn (fun r : ℝ ↦ ∫ u : sphere (0 : E) 1, f (r • (u : E)) ∂μ.toSphere) (Icc 0 R) :=
  ContinuousOn.integral_toSphere_smul_uncurry le_rfl (g := fun x _ ↦ f x)
    (hf.comp continuousOn_fst fun _ hp ↦ hp.1.1)

omit [Nontrivial E] [NormedSpace ℝ F] in
/-- A function continuous on `closedBall x r`, `0 ≤ r`, is integrable over the sphere of radius
`r` about `x`, parametrized by the unit sphere through `θ ↦ x + r • θ`. -/
theorem _root_.ContinuousOn.integrable_toSphere_comp_add_smul {f : E → F} {x : E} {r : ℝ}
    (hf : ContinuousOn f (closedBall x r)) (hr : 0 ≤ r) :
    Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E))) μ.toSphere :=
  (hf.comp_continuous (by fun_prop) fun θ ↦ by
    simp [dist_eq_norm, norm_smul_of_mem_sphere hr θ]).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- **Integration over a ball in polar coordinates.** For `f` integrable on the ball
`ball 0 R`, the integral of `f` over `ball 0 R` is the integral over the radii `s ∈ (0, R)` of
the sphere integrals, against the radial Jacobian `s ^ (d - 1)`. -/
theorem setIntegral_ball_zero_eq_integral_Ioo {f : E → F} {R : ℝ}
    (hf : IntegrableOn f (ball (0 : E) R) μ) :
    ∫ x in ball (0 : E) R, f x ∂μ = ∫ s in Ioo 0 R, s ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere := by
  have hint : Integrable ((ball (0 : E) R).indicator f) μ :=
    hf.integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball, integral_eq_integral_Ioi_integral_toSphere _ hint]
  -- The sphere integrals of the truncation: those of `f` below the radius `R`, zero above.
  have hinner : ∀ s ∈ Ioi (0 : ℝ), s ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, (ball (0 : E) R).indicator f (s • (θ : E)) ∂μ.toSphere =
        (Iio R).indicator (fun s ↦ s ^ (Module.finrank ℝ E - 1) •
          ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere) s := by
    intro s hs
    have hs : 0 < s := hs
    have hmem : ∀ θ : sphere (0 : E) 1, s • (θ : E) ∈ ball (0 : E) R ↔ s < R := fun θ ↦ by
      rw [mem_ball_zero_iff, norm_smul_of_mem_sphere hs.le θ]
    by_cases hsR : s < R
    · rw [indicator_of_mem (mem_Iio.mpr hsR)]
      simp_rw [indicator_of_mem ((hmem _).mpr hsR)]
    · rw [indicator_of_notMem (by simpa using hsR)]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hsR)]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

/-- **Integration over a spherical shell in polar coordinates.** For `0 ≤ r` and `f` integrable
on the open shell `ball 0 R \ closedBall 0 r`, the integral of `f` over the shell is the integral
over the radii `s ∈ (r, R)` of the sphere integrals, against the radial Jacobian `s ^ (d - 1)`. -/
theorem setIntegral_ball_sdiff_closedBall_zero_eq_integral_Ioo {f : E → F} {r R : ℝ} (hr : 0 ≤ r)
    (hf : IntegrableOn f (ball (0 : E) R \ closedBall 0 r) μ) :
    ∫ x in ball (0 : E) R \ closedBall 0 r, f x ∂μ = ∫ s in Ioo r R,
      s ^ (Module.finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere := by
  -- Apply the ball formula to the truncation of `f` outside `closedBall 0 r`.
  have hA : MeasurableSet (closedBall (0 : E) r)ᶜ := measurableSet_closedBall.compl
  have h := setIntegral_ball_zero_eq_integral_Ioo (μ := μ) (R := R)
    (f := (closedBall (0 : E) r)ᶜ.indicator f) <| (integrable_indicator_iff hA).2 <| by
      rwa [IntegrableOn, Measure.restrict_restrict hA, inter_comm, ← sdiff_eq]
  rw [setIntegral_indicator hA, ← sdiff_eq] at h
  rw [h]
  -- The sphere integrals of the truncation: those of `f` above the radius `r`, zero below.
  have hinner : ∀ s ∈ Ioo 0 R, s ^ (Module.finrank ℝ E - 1) •
      ∫ θ : sphere (0 : E) 1, (closedBall (0 : E) r)ᶜ.indicator f (s • (θ : E)) ∂μ.toSphere =
        (Ioi r).indicator (fun s ↦ s ^ (Module.finrank ℝ E - 1) •
          ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere) s := by
    intro s hs
    have hmem : ∀ θ : sphere (0 : E) 1, s • (θ : E) ∈ (closedBall (0 : E) r)ᶜ ↔ r < s := fun θ ↦ by
      rw [mem_compl_iff, mem_closedBall_zero_iff, norm_smul_of_mem_sphere hs.1.le θ, not_le]
    by_cases hrs : r < s
    · rw [indicator_of_mem (mem_Ioi.mpr hrs)]
      simp_rw [indicator_of_mem ((hmem _).mpr hrs)]
    · rw [indicator_of_notMem (by simpa using hrs)]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hrs)]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, setIntegral_indicator measurableSet_Ioi,
    Ioo_inter_Ioi, max_eq_right hr]

/-- The radial Jacobian integrates against the total surface measure to the measure of the ball:
`(∫ s in (0, R), s ^ (d - 1)) * μ.toSphere(S) = μ (ball 0 R)`. -/
theorem integral_Ioo_pow_mul_toSphere_real_univ {R : ℝ} :
    (∫ s in Ioo 0 R, s ^ (Module.finrank ℝ E - 1)) * μ.toSphere.real univ =
      μ.real (ball (0 : E) R) := by
  have h := setIntegral_ball_zero_eq_integral_Ioo (μ := μ) (f := fun _ : E ↦ (1 : ℝ)) (R := R)
    (integrableOn_const measure_ball_lt_top.ne)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  rw [h, ← integral_mul_const]

/-- **From spheres to balls.** If `f` is continuous on `closedBall 0 R` and its integral over the
sphere of every radius `s ∈ (0, R)` about the origin is at least the total surface measure times
`c`, then its integral over `ball 0 R` is at least the measure of the ball times `c`. -/
theorem mul_le_setIntegral_ball_zero_of_forall_mul_le_integral_toSphere {f : E → ℝ} {R c : ℝ}
    (hfc : ContinuousOn f (closedBall (0 : E) R))
    (h : ∀ s ∈ Ioo 0 R,
      μ.toSphere.real univ * c ≤ ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere) :
    μ.real (ball (0 : E) R) * c ≤ ∫ x in ball (0 : E) R, f x ∂μ := by
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1) *
      ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere) (Icc 0 R) :=
    (continuousOn_pow _).mul hfc.integral_toSphere_smul
  rw [setIntegral_ball_zero_eq_integral_Ioo ((hfc.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall),
    ← integral_Ioo_pow_mul_toSphere_real_univ, mul_assoc, ← integral_mul_const]
  have hpow : IntegrableOn (fun s : ℝ ↦ s ^ (Module.finrank ℝ E - 1)) (Ioo 0 R) :=
    (continuous_pow _).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  exact setIntegral_mono_on (hpow.mul_const _)
    ((hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self) measurableSet_Ioo
    fun s hs ↦ mul_le_mul_of_nonneg_left (h s hs) (pow_nonneg hs.1.le _)

/-- **From spheres to balls, upper bound.** If `f` is continuous on `closedBall 0 R` and its
integral over the sphere of every radius `s ∈ (0, R)` about the origin is at most the total
surface measure times `c`, then its integral over `ball 0 R` is at most the measure of the ball
times `c`. -/
theorem setIntegral_ball_zero_le_mul_of_forall_integral_toSphere_le {f : E → ℝ} {R c : ℝ}
    (hfc : ContinuousOn f (closedBall (0 : E) R))
    (h : ∀ s ∈ Ioo 0 R,
      ∫ θ : sphere (0 : E) 1, f (s • (θ : E)) ∂μ.toSphere ≤ μ.toSphere.real univ * c) :
    ∫ x in ball (0 : E) R, f x ∂μ ≤ μ.real (ball (0 : E) R) * c := by
  -- Apply the lower bound to `-f` and `-c`.
  have h' := mul_le_setIntegral_ball_zero_of_forall_mul_le_integral_toSphere (μ := μ) (c := -c)
    hfc.neg fun s hs ↦ by
      simpa only [Pi.neg_apply, integral_neg, mul_neg, neg_le_neg_iff] using h s hs
  simpa only [Pi.neg_apply, integral_neg, mul_neg, neg_le_neg_iff] using h'

/-- **Integrability of a radial function about a point.** A function `x ↦ f ‖x - c‖` of the
distance to `c` is integrable on `ball c r` if and only if `y ↦ y ^ (d - 1) • f y` is integrable
on `(0, r)`. This translates Mathlib's `MeasureTheory.integrableOn_fun_norm_addHaar` from the
origin to an arbitrary center. -/
theorem integrableOn_fun_norm_sub_addHaar {f : ℝ → F} {c : E} {r : ℝ} :
    IntegrableOn (fun x ↦ f ‖x - c‖) (ball c r) μ ↔
      IntegrableOn (fun y ↦ y ^ (Module.finrank ℝ E - 1) • f y) (Ioo 0 r) := by
  rw [← integrableOn_fun_norm_addHaar μ,
    ← (measurePreserving_add_right μ c).integrableOn_comp_preimage
      (measurableEmbedding_addRight c), preimage_add_right_ball, sub_self]
  simp only [Function.comp_def, add_sub_cancel_right]

/-- **A radial function over a ball in polar coordinates.** The integral of `x ↦ f ‖x‖` over
`ball 0 R` is `d μ(ball 0 1) ∫_{(0, R)} r ^ (d - 1) f r dr`. No integrability is assumed. This
restricts Mathlib's `MeasureTheory.integral_fun_norm_addHaar` to a ball. -/
theorem setIntegral_ball_fun_norm_addHaar (f : ℝ → F) (R : ℝ) :
    ∫ x in ball (0 : E) R, f ‖x‖ ∂μ = Module.finrank ℝ E • μ.real (ball (0 : E) 1) •
      ∫ r in Ioo 0 R, r ^ (Module.finrank ℝ E - 1) • f r := by
  have hind : (ball (0 : E) R).indicator (fun x ↦ f ‖x‖) = fun x ↦ (Iio R).indicator f ‖x‖ := by
    ext x
    simp only [indicator, mem_ball_zero_iff, mem_Iio]
  rw [← integral_indicator measurableSet_ball, hind, integral_fun_norm_addHaar μ]
  simp_rw [← indicator_smul_apply (Iio R) (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1)) f]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]

/-- **A radial function vanishing outside a ball in polar coordinates.** If `f r = 0` for `r > R`,
the integral of `x ↦ f ‖x‖` is `d μ(ball 0 1) ∫_0^R r ^ (d - 1) f r dr`. No integrability is
assumed. -/
theorem integral_fun_norm_addHaar_of_forall_lt_eq_zero {f : ℝ → F} {R : ℝ}
    (hf : ∀ r, R < r → f r = 0) :
    ∫ x, f ‖x‖ ∂μ = Module.finrank ℝ E • μ.real (ball (0 : E) 1) •
      ∫ r in 0..R, r ^ (Module.finrank ℝ E - 1) • f r := by
  rw [integral_fun_norm_addHaar μ]
  congr 2
  rcases le_total 0 R with hR | hR
  · rw [intervalIntegral.integral_of_le hR,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self]
    intro r hr
    rw [hf r (by simpa [hr.1.out] using hr.2), smul_zero]
  · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hR,
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by rw [hf r (hR.trans_lt hr), smul_zero],
      setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by rw [hf r hr.1, smul_zero], neg_zero]

/-- The profile of a locally integrable radial function is locally integrable on `(0, ∞)`. -/
theorem _root_.MeasureTheory.LocallyIntegrable.locallyIntegrableOn_Ioi_of_comp_norm {V : ℝ → F}
    (hw : LocallyIntegrable (fun x : E ↦ V ‖x‖) μ) : LocallyIntegrableOn V (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hK hKc ↦ ?_
  obtain ⟨b, hb⟩ := hKc.bddAbove
  have hKb : K ⊆ Ioo 0 (b + 1) := fun r hr ↦ ⟨hK hr, (hb hr).trans_lt (lt_add_one b)⟩
  -- By polar integration, `r ^ (n - 1) • V r` is integrable on `(0, b + 1)`.
  have hball : IntegrableOn (fun r ↦ r ^ (Module.finrank ℝ E - 1) • V r) K :=
    ((integrableOn_fun_norm_addHaar μ).1
      ((hw.integrableOn_isCompact (isCompact_closedBall (0 : E) (b + 1))).mono_set
        ball_subset_closedBall)).mono_set hKb
  refine (hball.continuousOn_smul (((continuous_pow (Module.finrank ℝ E - 1)).continuousOn).inv₀
    fun r hr ↦ pow_ne_zero _ (hK hr).ne') hKc).congr_fun (fun r hr ↦ ?_) hKc.measurableSet
  simp only [Pi.inv_apply, inv_smul_smul₀ (pow_ne_zero _ (hK hr).ne')]

omit [Nontrivial E] in
/-- A radial function `g : E → F` is Haar-integrable if and only if its restriction along a unit
ray `r ↦ r ^ (d - 1) • g (r • e₀)` is integrable on `(0, ∞)`. -/
theorem integrable_iff_integrableOn_Ioi_of_radial (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → F} (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    Integrable g μ ↔
      IntegrableOn (fun r : ℝ ↦ r ^ (Module.finrank ℝ E - 1) • g (r • e₀)) (Ioi 0) := by
  have : Nontrivial E := ⟨⟨e₀, 0, fun h ↦ by simp [h] at he₀⟩⟩
  have hgx : g = fun x ↦ g (‖x‖ • e₀) := funext fun x ↦
    hg x (‖x‖ • e₀) (by rw [norm_smul, Real.norm_eq_abs, abs_norm, he₀, mul_one])
  conv_lhs => rw [hgx]
  exact integrable_fun_norm_addHaar μ (f := fun r : ℝ ↦ g (r • e₀))

omit [Nontrivial E] in
/-- **Polar-coordinate integral of a radial function along a unit ray.** For a radial function
`g : E → F` and a unit vector `e₀ : E`,
`∫ x, g x ∂μ = d • μ.real (ball 0 1) • ∫ r in Ioi 0, r ^ (d - 1) • g (r • e₀)`. -/
theorem integral_eq_smul_integral_Ioi_of_radial (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → F} (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    ∫ x, g x ∂μ = Module.finrank ℝ E • μ.real (ball (0 : E) 1) •
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) • g (r • e₀) := by
  have : Nontrivial E := ⟨⟨e₀, 0, fun h ↦ by simp [h] at he₀⟩⟩
  have hgx : g = fun x ↦ g (‖x‖ • e₀) := funext fun x ↦
    hg x (‖x‖ • e₀) (by rw [norm_smul, Real.norm_eq_abs, abs_norm, he₀, mul_one])
  conv_lhs => rw [hgx]
  exact integral_fun_norm_addHaar μ (f := fun r : ℝ ↦ g (r • e₀))

omit [Nontrivial E] in
/-- **Polar-coordinate integral of a real radial function along a unit ray.** For a radial function
`g : E → ℝ` and a unit vector `e₀ : E`,
`∫ x, g x ∂μ = d * (μ.real (ball 0 1) * ∫ r in Ioi 0, r ^ (d - 1) * g (r • e₀))`. -/
theorem integral_eq_mul_integral_Ioi_of_radial (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → ℝ} (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) {e₀ : E} (he₀ : ‖e₀‖ = 1) :
    ∫ x, g x ∂μ = (Module.finrank ℝ E : ℝ) * (μ.real (ball (0 : E) 1) *
      ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) * g (r • e₀)) := by
  simpa only [nsmul_eq_mul, smul_eq_mul] using integral_eq_smul_integral_Ioi_of_radial μ hg he₀

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
/-- Along the ray through a point `u` of the unit sphere, the radially weighted integrand of the
radial fundamental theorem of calculus is the derivative of `r ↦ f (r • u)`, so its integral over
`(0, ∞)` is `-f 0`. -/
theorem integral_Ioi_ray_fderiv_apply_smul_eq_neg
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (u : sphere (0 : E) 1) :
    ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ E - 1) •
      (‖r • (u : E)‖ ^ (-(Module.finrank ℝ E : ℝ)) *
        fderiv ℝ f (r • (u : E)) (r • (u : E))) = -f 0 := by
  set d := Module.finrank ℝ E
  have hu : ‖(u : E)‖ = 1 := norm_eq_of_mem_sphere u
  have hu0 : (u : E) ≠ 0 := fun h ↦ by simp [h] at hu
  have : Nontrivial E := ⟨⟨u, 0, hu0⟩⟩
  have hd : 1 ≤ d := Module.finrank_pos
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun r ↦ fderiv ℝ f (r • (u : E)) u)
    fun r (hr : 0 < r) ↦ ?_]
  · simpa only [zero_add] using hc.integral_Ioi_fderiv_apply_ray hf 0 hu0
  · have hpow : r ^ (d - 1) * r ^ (-(d : ℝ)) * r = 1 := by
      rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hd, ← Real.rpow_natCast,
        ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hr.le, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, hpow, one_mul]

/-- **Radial fundamental theorem of calculus.** For a `C¹` function `f` with compact support on a
nontrivial finite-dimensional real normed space of dimension `d`,
`∫ ‖x‖ ^ (-d) * f' x x ∂μ = -(d * μ (ball 0 1)) * f 0`.

In the language of distributions, `div (x / ‖x‖ ^ d) = d μ(ball 0 1) δ₀`. -/
theorem integral_norm_rpow_neg_finrank_mul_fderiv_apply_self {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) :
    ∫ x, ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) * fderiv ℝ f x x ∂μ =
      -((Module.finrank ℝ E : ℝ) * μ.real (ball (0 : E) 1)) * f 0 := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  -- The integrand is dominated by `‖x‖ ^ (1 - d) * ‖f' x‖`, a locally integrable singularity
  -- against a compactly supported continuous function.
  have hint : Integrable (fun x ↦ ‖x‖ ^ (-(d : ℝ)) * fderiv ℝ f x x) μ := by
    have hsing : LocallyIntegrable (fun x : E ↦ ‖x‖ ^ (1 - (d : ℝ))) μ := by
      refine locallyIntegrable_of_norm_le_rpow (μ := μ) hd (C := 1) (α := (d : ℝ) - 1)
        (by linarith) (ae_of_all _ fun x ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul, neg_sub]
      · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    refine (hsing.integrable_smul_right_of_hasCompactSupport hf'.norm
      (hc.fderiv ℝ).norm).mono' ?_ (ae_of_all _ fun x ↦ ?_)
    · exact ((continuous_norm.measurable.pow_const _).aestronglyMeasurable).mul
        (hf'.clm_apply continuous_id).aestronglyMeasurable
    · rcases eq_or_ne x 0 with rfl | hx
      · simp only [map_zero, mul_zero, norm_zero, smul_eq_mul]
        positivity
      have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _),
        show 1 - (d : ℝ) = -(d : ℝ) + 1 by ring, Real.rpow_add_one hx'.ne', mul_assoc]
      gcongr
      rw [mul_comm]
      exact (fderiv ℝ f x).le_opNorm x
  rw [integral_eq_integral_toSphere_integral_Ioi _ hint]
  -- Along each ray, the weighted integrand is the derivative of `r ↦ f (r • u)`.
  have hray := integral_Ioi_ray_fderiv_apply_smul_eq_neg hf hc
  rw [integral_congr_ae (ae_of_all _ hray), integral_const, smul_eq_mul,
    Measure.toSphere_real_apply_univ]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem indicator_smul_eq_indicator_Ioo {G : Type*} [Zero G]
    {s : Set E} {τ : sphere (0 : E) 1 → ℝ}
    (hray : ∀ u : sphere (0 : E) 1, ∀ t > 0, t • (u : E) ∈ s ↔ t < τ u)
    (g : E → G) (u : sphere (0 : E) 1) {t : ℝ} (ht : 0 < t) :
    s.indicator g (t • (u : E)) = (Ioo 0 (τ u)).indicator (fun r ↦ g (r • (u : E))) t := by
  simp only [indicator, hray u t ht, mem_Ioo, ht, true_and]

/-- Polar integration of an integrable function over a measurable set whose positive radial
sections are the intervals `(0, τ u)`. -/
theorem setIntegral_eq_integral_toSphere_integral_Ioo {s : Set E} (hs : MeasurableSet s)
    {τ : sphere (0 : E) 1 → ℝ}
    (hray : ∀ u : sphere (0 : E) 1, ∀ t > 0, t • (u : E) ∈ s ↔ t < τ u)
    {g : E → F} (hg : IntegrableOn g s μ) :
    ∫ x in s, g x ∂μ = ∫ u : sphere (0 : E) 1, (∫ t in Ioo 0 (τ u),
      t ^ (Module.finrank ℝ E - 1) • g (t • (u : E))) ∂μ.toSphere := by
  rw [← integral_indicator hs, integral_eq_integral_toSphere_integral_Ioi _
    (hg.integrable_indicator hs)]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [← show Ioi 0 ∩ Ioo 0 (τ u) = Ioo 0 (τ u) from inter_eq_right.mpr fun _ h ↦ h.1,
    ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [indicator_smul_apply (Ioo 0 (τ u)), indicator_smul_eq_indicator_Ioo hray g u ht]

/-- Polar integration of a nonnegative function over a measurable set whose positive radial
sections are the intervals `(0, τ u)`. The integral may be infinite. -/
theorem setLIntegral_eq_lintegral_toSphere_lintegral_Ioo {s : Set E} (hs : MeasurableSet s)
    {τ : sphere (0 : E) 1 → ℝ}
    (hray : ∀ u : sphere (0 : E) 1, ∀ t > 0, t • (u : E) ∈ s ↔ t < τ u)
    {g : E → ℝ≥0∞} (hg : Measurable (s.indicator g)) :
    ∫⁻ x in s, g x ∂μ = ∫⁻ u : sphere (0 : E) 1, (∫⁻ t in Ioo 0 (τ u),
      ENNReal.ofReal (t ^ (Module.finrank ℝ E - 1)) * g (t • (u : E))) ∂μ.toSphere := by
  rw [← lintegral_indicator hs, lintegral_eq_lintegral_toSphere_lintegral_Ioi hg]
  apply lintegral_congr
  intro u
  rw [← show Ioo 0 (τ u) ∩ Ioi 0 = Ioo 0 (τ u) from inter_eq_left.mpr fun _ h ↦ h.1,
    ← setLIntegral_indicator measurableSet_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [indicator_mul_right (Ioo 0 (τ u)), indicator_smul_eq_indicator_Ioo hray g u ht]

/-- Polar integration on a ball for a density measurable on that ball. -/
theorem setLIntegral_ball_zero_eq_lintegral_toSphere_lintegral_Ioo {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
    {μ : Measure F} [μ.IsAddHaarMeasure] {g : F → ℝ≥0∞} {r : ℝ}
    (hg : Measurable ((Metric.ball (0 : F) r).indicator g)) :
    ∫⁻ x in Metric.ball (0 : F) r, g x ∂μ =
      ∫⁻ u : Metric.sphere (0 : F) 1, (∫⁻ t in Ioo (0 : ℝ) r,
        ENNReal.ofReal (t ^ (Module.finrank ℝ F - 1)) * g (t • (u : F)))
          ∂μ.toSphere := by
  refine setLIntegral_eq_lintegral_toSphere_lintegral_Ioo measurableSet_ball
    (τ := fun _ ↦ r) (fun u t ht ↦ ?_) hg
  rw [mem_ball_zero_iff, norm_smul_of_mem_sphere ht.le u]


end TauCeti

namespace LinearIsometryEquiv

open MeasureTheory Metric Set
open scoped Pointwise

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- A linear isometric equivalence `f` carries the surface measure `μ.toSphere` to the surface
measure of the image measure `μ.map f`, through the restriction of `f` to the unit spheres. -/
theorem map_toSphere (f : E ≃ₗᵢ[ℝ] F) (μ : Measure E) :
    μ.toSphere.map (Subtype.map f fun x hx ↦ by simpa using hx) = (μ.map f).toSphere := by
  set g : sphere (0 : E) 1 → sphere (0 : F) 1 := Subtype.map f fun x hx ↦ by simpa using hx
  have hg : Measurable g := f.continuous.measurable.subtype_map _
  ext s hs
  -- The cone over `g ⁻¹' s` is the preimage under `f` of the cone over `s`.
  have hcone : Ioo (0 : ℝ) 1 • ((↑) '' (g ⁻¹' s) : Set E) =
      f ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s : Set F)) := by
    ext x
    simp only [mem_preimage, Set.mem_smul, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨r, hr, u, hu, rfl⟩
      exact ⟨r, hr, g u, hu, by simp [g]⟩
    · rintro ⟨r, hr, v, hv, hx⟩
      refine ⟨r, hr, ⟨f.symm v, by simp⟩, ?_, ?_⟩
      · simpa [g, Subtype.map] using hv
      · simpa using congrArg f.symm hx
  -- Pushing forward along `f` evaluates any set through its preimage, measurable or not.
  have hmap : ∀ t : Set F, μ.map f t = μ (f ⁻¹' t) := fun t ↦ by
    simpa using f.toHomeomorph.toMeasurableEquiv.map_apply (μ := μ) t
  rw [Measure.map_apply hg hs, Measure.toSphere_apply' _ (hg hs), Measure.toSphere_apply' _ hs,
    hmap, hcone, f.toLinearEquiv.finrank_eq]

/-- A linear isometric self-equivalence of a real normed space preserves the surface measure
`μ.toSphere` of every additive Haar measure `μ`. In infinite dimension the surface measure is zero
by convention. -/
theorem measurePreserving_toSphere (f : E ≃ₗᵢ[ℝ] E) (μ : Measure E) [μ.IsAddHaarMeasure] :
    MeasurePreserving (Subtype.map f fun x hx ↦ by simpa using hx :
      sphere (0 : E) 1 → sphere (0 : E) 1) μ.toSphere μ.toSphere := by
  refine ⟨f.continuous.measurable.subtype_map _, ?_⟩
  rw [f.map_toSphere]
  by_cases hE : FiniteDimensional ℝ E
  · rw [f.map_addHaar]
  · have h0 (ν : Measure E) : ν.toSphere = 0 := by
      rw [← Measure.measure_univ_eq_zero, ν.toSphere_apply_univ', Module.finrank_of_not_finite hE,
        Nat.cast_zero, zero_mul]
    rw [h0, h0]

end Isometry

end LinearIsometryEquiv

namespace MeasureTheory.Measure

open Metric Set Module
open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- The sphere measure of a negation-invariant measure is invariant under `x ↦ -x`. -/
instance isNegInvariant_toSphere [μ.IsNegInvariant] : μ.toSphere.IsNegInvariant := by
  constructor
  rw [Measure.neg_def]
  have hneg :
      (Subtype.map (LinearIsometryEquiv.neg ℝ (E := E)) (fun x hx ↦ by simpa using hx) :
        sphere (0 : E) 1 → sphere (0 : E) 1) = Neg.neg :=
    funext fun x ↦ Subtype.ext (by simp)
  have h := (LinearIsometryEquiv.neg ℝ (E := E)).map_toSphere μ
  rw [hneg] at h
  simpa using h

/-- The sphere measure of a negation-invariant measure has barycentre zero. -/
theorem integral_coe_toSphere [μ.IsNegInvariant] :
    ∫ x : sphere (0 : E) 1, (x : E) ∂μ.toSphere = 0 := by
  exact integral_eq_zero_of_odd (Filter.Eventually.of_forall coe_neg_sphere)

/-- In dimension at least two, the points of the sphere are null for the sphere measure. -/
theorem toSphere_singleton [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    (hE : 1 < finrank ℝ E) (p : sphere (0 : E) 1) :
    μ.toSphere {p} = 0 := by
  rw [μ.toSphere_apply' (measurableSet_singleton p), image_singleton]
  have hp : (p : E) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hspan : (ℝ ∙ (p : E)) ≠ ⊤ := by
    intro htop
    have h1 := finrank_span_singleton (K := ℝ) hp
    rw [htop, finrank_top] at h1
    omega
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (Measure.addHaar_submodule μ _ hspan))
  rw [Set.smul_singleton]
  rintro _ ⟨r, -, rfl⟩
  exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)

/-- In a nontrivial space, the unit sphere has positive surface measure. -/
theorem toSphere_real_univ_pos [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [Nontrivial E] :
    0 < μ.toSphere.real univ := by
  have : NeZero μ.toSphere := ⟨μ.toSphere_ne_zero⟩
  exact measureReal_univ_pos

end MeasureTheory.Measure

namespace MeasureTheory.Measure

open Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

/-- The sphere measure of a negation-invariant measure on an inner product space has vanishing
first moments: `∫ ⟪v, x⟫ dμ.toSphere = 0` for every `v`. -/
theorem integral_inner_coe_toSphere [μ.IsNegInvariant] (v : E) :
    ∫ x : sphere (0 : E) 1, ⟪v, (x : E)⟫ ∂μ.toSphere = 0 :=
  integral_eq_zero_of_odd (Filter.Eventually.of_forall fun x ↦ by
    rw [coe_neg_sphere, inner_neg_right])

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory Measure Metric Set Module Filter
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A set meets each positive unit ray in at most one point. This imposes no condition at the
origin. -/
def IsRadialGraph (A : Set E) : Prop :=
  ∀ u ∈ sphere (0 : E) 1, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
    r₁ • u ∈ A → r₂ • u ∈ A → r₁ = r₂

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Characterize radial graphs by uniqueness of positive ray parameters. -/
theorem isRadialGraph_iff {A : Set E} : IsRadialGraph A ↔
    ∀ u ∈ sphere (0 : E) 1, ∀ r₁ r₂ : ℝ, 0 < r₁ → 0 < r₂ →
      r₁ • u ∈ A → r₂ • u ∈ A → r₁ = r₂ := Iff.rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A subset of a radial graph is a radial graph. -/
theorem IsRadialGraph.mono {A B : Set E} (hA : IsRadialGraph A) (h : B ⊆ A) :
    IsRadialGraph B :=
  fun u hu r₁ r₂ h₁ h₂ hr₁ hr₂ ↦ hA u hu r₁ r₂ h₁ h₂ (h hr₁) (h hr₂)

/-- In a nontrivial space, a measurable set with almost-everywhere volume-null positive-ray
slices is Haar-null. -/
theorem _root_.MeasureTheory.Measure.addHaar_eq_zero_of_ae_ray_notMem
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : Set E} (hAmeas : MeasurableSet A)
    (hslice : ∀ᵐ ω : sphere (0 : E) 1 ∂μ.toSphere,
      volume {t : ℝ | 0 < t ∧ t • (ω : E) ∈ A} = 0) :
    μ A = 0 := by
  rw [← lintegral_indicator_one hAmeas,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi (measurable_one.indicator hAmeas)]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [hslice] with ω hω
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp hω),
    ae_restrict_mem measurableSet_Ioi] with t ht htpos
  simp only [indicator_of_notMem fun h ↦ ht ⟨htpos, h⟩, mul_zero, Pi.zero_apply]

/-- In a nontrivial space, a measurable radial graph has zero additive Haar measure. -/
theorem _root_.MeasureTheory.Measure.addHaar_eq_zero_of_isRadialGraph
    [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {A : Set E} (hAmeas : MeasurableSet A) (hray : IsRadialGraph A) :
    μ A = 0 := by
  refine μ.addHaar_eq_zero_of_ae_ray_notMem hAmeas (.of_forall fun ω ↦ ?_)
  -- Each positive-ray slice of a radial graph has at most one point.
  have hslice : {t : ℝ | 0 < t ∧ t • (ω : E) ∈ A}.Subsingleton :=
    fun s hs t ht ↦ hray ω ω.property s t hs.1 ht.1 hs.2 ht.2
  exact hslice.measure_zero volume

/-- An arbitrary Haar almost-everywhere predicate transports to the polar product measure; no
measurability of its truth set is required. -/
theorem _root_.MeasureTheory.Measure.ae_toSphere_prod_volumeIoiPow_of_ae
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ)
      ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)),
      P ((p.2 : ℝ) • (p.1 : E)) := by
  rw [← μ.measurePreserving_homeomorphUnitSphereProd.map_eq,
    (Homeomorph.measurableEmbedding _).ae_map_iff]
  simpa only [homeomorphUnitSphereProd_snd_smul_fst] using
    (ae_restrict_iff_subtype (measurableSet_singleton (0 : E)).compl).mp
      (ae_restrict_of_ae hP)

/-- Almost every unit direction and almost every positive radius inherit an arbitrary Haar
almost-everywhere predicate. -/
theorem _root_.MeasureTheory.Measure.ae_toSphere_ae_Ioi_of_ae (μ : Measure E) [μ.IsAddHaarMeasure]
    {P : E → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ θ : Metric.sphere (0 : E) 1 ∂μ.toSphere,
      ∀ᵐ t : ℝ, 0 < t → P (t • (θ : E)) := by
  have hp := Measure.ae_ae_of_ae_prod (μ.ae_toSphere_prod_volumeIoiPow_of_ae hP)
  filter_upwards [hp] with θ hθ
  exact (ae_volumeIoiPow_iff _ (fun t ↦ P (t • (θ : E)))).mp hθ

/-! ### The radial derivative of ball integrals -/

section Radial

variable {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The derivative of a ball integral in the radius.** If `f` is continuous on the closed ball
`closedBall c R` and `0 < σ < R`, the integral of `f` over `ball c s` has derivative
`σ ^ (d - 1) ∫ f (c + σ θ) dμ.toSphere` in `s` at `σ`, where `d = finrank ℝ E`: the integral of
`f` over the sphere of radius `σ` about `c`. -/
theorem _root_.ContinuousOn.hasDerivAt_setIntegral_ball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : E → F} {c : E} {R σ : ℝ}
    (hf : ContinuousOn f (closedBall c R)) (hσ : σ ∈ Ioo 0 R) :
    HasDerivAt (fun s ↦ ∫ x in ball c s, f x ∂μ)
      (σ ^ (finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1, f (c + σ • (θ : E)) ∂μ.toSphere) σ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In the trivial space the sphere is empty, and every ball of positive radius is `univ`.
    simp only [integral_of_isEmpty, smul_zero]
    refine (hasDerivAt_const σ (∫ x, f x ∂μ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hσ.1] with s hs
    rw [show ball c s = univ from eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x c, hs],
      Measure.restrict_univ]
  -- Translate to the origin and integrate in polar coordinates.
  set g : ℝ → F := fun t ↦
    t ^ (finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1, f (c + t • (θ : E)) ∂μ.toSphere
  have hf₀ : ContinuousOn (fun y ↦ f (y + c)) (closedBall (0 : E) R) :=
    hf.comp (continuous_id.add continuous_const).continuousOn fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy
  have hg : ContinuousOn g (Icc 0 R) := by
    refine ((continuous_pow _).continuousOn).smul ?_
    simpa [add_comm] using hf₀.integral_toSphere_smul (μ := μ)
  -- The ball integrals are the primitive of `g` on `[0, R]`.
  have heq : ∀ s ∈ Icc 0 R, ∫ x in ball c s, f x ∂μ = ∫ t in (0 : ℝ)..s, g t := fun s hs ↦ by
    rw [setIntegral_ball_eq_setIntegral_ball_zero_add,
      setIntegral_ball_zero_eq_integral_Ioo (((hf₀.mono (closedBall_subset_closedBall hs.2))
        |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall),
      intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo]
    simp [g, add_comm]
  refine (hg.integral_hasDerivAt_of_mem_Ioo hσ).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hσ] with s hs
  exact heq s (Ioo_subset_Icc_self hs)

/-- Reynolds transport on a ball of moving radius, for an integrand `C¹` on all of space-time. -/
private theorem hasDerivAt_setIntegral_ball_comp_of_contDiff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → E → F} (hf : ContDiff ℝ 1 (Function.uncurry f))
    (c : E) {ρ : ℝ → ℝ} {t ρ' : ℝ} (hρ : HasDerivAt ρ ρ' t) (hρt : 0 < ρ t) :
    HasDerivAt (fun s ↦ ∫ x in ball c (ρ s), f s x ∂μ)
      ((∫ x in ball c (ρ t), deriv (fun s ↦ f s x) t ∂μ) + ρ' • (ρ t ^ (finrank ℝ E - 1) •
        ∫ θ : sphere (0 : E) 1, f t (c + ρ t • (θ : E)) ∂μ.toSphere)) t := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF, hasDerivAt_const]
  have hft : Continuous fun p : ℝ × E ↦ fderiv ℝ (fun τ ↦ f τ p.2) p.1 :=
    (continuous_fderiv_slice_right (f := fun x τ ↦ f τ x)
      (hf.comp (contDiff_snd.prodMk contDiff_fst))).comp continuous_swap
  let Φ : ℝ → ℝ → F := fun s r ↦ ∫ x in ball c r, f s x ∂μ
  let L₁ : ℝ → ℝ → ℝ →L[ℝ] F := fun s r ↦ ∫ x in ball c r, fderiv ℝ (fun τ ↦ f τ x) s ∂μ
  let L₂ : ℝ → ℝ → ℝ →L[ℝ] F := fun s r ↦ ContinuousLinearMap.toSpanSingleton ℝ
    (r ^ (finrank ℝ E - 1) • ∫ θ : sphere (0 : E) 1, f s (c + r • (θ : E)) ∂μ.toSphere)
  -- The partial derivatives of `Φ` in time and radius, and their continuity at `(t, ρ t)`.
  have h₁ : ∀ᶠ q in 𝓝 (t, ρ t), HasFDerivAt (Φ · q.2) (Function.uncurry L₁ q) q.1 :=
    .of_forall fun q ↦ hasFDerivAt_integral_of_contDiffOn (u := univ) univ_mem
      (isCompact_closedBall c q.2) measure_ball_lt_top.ne ball_subset_closedBall
      (hf.contDiffOn (s := univ ×ˢ closedBall c q.2))
  have h₂ : ∀ᶠ q in 𝓝 (t, ρ t), HasFDerivAt (Φ q.1 ·) (Function.uncurry L₂ q) q.2 := by
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hρt)] with q hq
    have hq1 : Continuous (f q.1) := hf.continuous.uncurry_left q.1
    exact ((hq1.continuousOn (s := closedBall c (q.2 + 1))).hasDerivAt_setIntegral_ball (μ := μ)
      ⟨hq, by linarith⟩).hasFDerivAt
  have hc₁ : ContinuousAt (Function.uncurry L₁) (t, ρ t) :=
    (hft.comp (continuous_fst.fst.prodMk continuous_snd)).continuousAt_setIntegral_ball
      (g := fun (q : ℝ × ℝ) x ↦ fderiv ℝ (fun τ ↦ f τ x) q.1)
      (c := fun _ ↦ c) (r := Prod.snd)
      continuousAt_const continuousAt_snd (Measure.addHaar_sphere_of_ne_zero μ c hρt.ne')
  have hc₂ : ContinuousAt (Function.uncurry L₂) (t, ρ t) := by
    have hspan : Continuous fun a : F ↦ ContinuousLinearMap.toSpanSingleton ℝ a :=
      (ContinuousLinearMap.toSpanSingletonLIE ℝ F).continuous
    refine (hspan.comp ((continuous_snd.pow _).smul ?_)).continuousAt
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := μ.toSphere) (f := fun (q : ℝ × ℝ) (θ : sphere (0 : E) 1) ↦ f q.1 (c + q.2 • (θ : E)))
      (hf.continuous.comp (f := fun p : (ℝ × ℝ) × sphere (0 : E) 1 ↦
        (p.1.1, c + p.1.2 • (p.2 : E))) (by fun_prop)) isCompact_univ
  have h := (hasStrictFDerivAt_uncurry_coprod (f₁ := L₁) (f₂ := L₂) h₁ h₂ hc₁ hc₂).hasFDerivAt
    |>.comp_hasDerivAt (f := fun s ↦ (s, ρ s)) t ((hasDerivAt_id' t).prodMk hρ)
  refine h.congr_deriv ?_
  simp only [ContinuousLinearMap.coprod_apply, L₁, L₂, Function.HasUncurry.uncurry, id_eq,
    ContinuousLinearMap.toSpanSingleton_apply]
  congr 1
  have hint : IntegrableOn (fun x ↦ fderiv ℝ (fun τ ↦ f τ x) t) (ball c (ρ t)) μ :=
    (hft.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_ball
  rw [ContinuousLinearMap.integral_apply hint]
  simp only [fderiv_eq_smul_deriv, one_smul]

/-- **Reynolds transport on a ball of moving radius.** Let `f : ℝ → E → F` be `C¹` jointly in
`(t, x)` at every point of `{t} × closedBall c (ρ t)`, and let the radius `ρ` have derivative `ρ'`
at `t`, with `ρ t > 0`. Then `t ↦ ∫_{B(c, ρ t)} f t` has derivative
`∫_{B(c, ρ t)} ∂ₜf t + ρ' • ρ(t) ^ (d - 1) • ∫_S f t (c + ρ(t) θ) dθ` at `t`, where `d` is the
dimension of `E` and `S` the unit sphere with the surface measure `μ.toSphere`. -/
theorem hasDerivAt_setIntegral_ball_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → E → F} (c : E) {ρ : ℝ → ℝ} {t ρ' : ℝ}
    (hf : ∀ x ∈ closedBall c (ρ t), ContDiffAt ℝ 1 (Function.uncurry f) (t, x))
    (hρ : HasDerivAt ρ ρ' t) (hρt : 0 < ρ t) :
    HasDerivAt (fun s ↦ ∫ x in ball c (ρ s), f s x ∂μ)
      ((∫ x in ball c (ρ t), deriv (fun s ↦ f s x) t ∂μ) + ρ' • (ρ t ^ (finrank ℝ E - 1) •
        ∫ θ : sphere (0 : E) 1, f t (c + ρ t • (θ : E)) ∂μ.toSphere)) t := by
  -- Replace `f` by a globally `C¹` function agreeing with it near `{t} × closedBall c (ρ t)`.
  have hK : IsCompact ({t} ×ˢ closedBall c (ρ t) : Set (ℝ × E)) :=
    isCompact_singleton.prod (isCompact_closedBall c (ρ t))
  obtain ⟨g, δ, hδ, hg, -, hgf⟩ := hK.exists_contDiff_hasCompactSupport_eqOn_thickening 1
    (f := Function.uncurry f) fun p hp ↦ by
      obtain ⟨t', x⟩ := p
      obtain ⟨rfl, hx⟩ := hp
      exact hf x hx
  have hgf' (x : E) (hx : x ∈ closedBall c (ρ t)) : g =ᶠ[𝓝 (t, x)] Function.uncurry f :=
    hgf.eventuallyEq_of_mem (isOpen_thickening.mem_nhds (self_subset_thickening hδ _ ⟨rfl, hx⟩))
  have h := hasDerivAt_setIntegral_ball_comp_of_contDiff (μ := μ) (f := Function.curry g)
    (by simpa using hg) c hρ hρt
  have hd : ∫ x in ball c (ρ t), deriv (fun s ↦ Function.curry g s x) t ∂μ =
      ∫ x in ball c (ρ t), deriv (fun s ↦ f s x) t ∂μ :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦
      (Filter.EventuallyEq.comp_tendsto (hgf' x (ball_subset_closedBall hx))
        ((continuous_id.prodMk continuous_const).tendsto' t (t, x) rfl)).deriv_eq
  have hS : ∫ θ : sphere (0 : E) 1, Function.curry g t (c + ρ t • (θ : E)) ∂μ.toSphere =
      ∫ θ : sphere (0 : E) 1, f t (c + ρ t • (θ : E)) ∂μ.toSphere :=
    integral_congr_ae (.of_forall fun θ ↦ (hgf' _ (sphere_subset_closedBall
      (add_smul_mem_sphere_one hρt.le θ.property))).eq_of_nhds)
  rw [hd, hS] at h
  -- The two ball integrals agree for times near `t`.
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t hδ,
    hρ.continuousAt.eventually (gt_mem_nhds (lt_add_of_pos_right (ρ t) hδ))] with s hs hρs
  refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ (hgf (x := (s, x)) ?_).symm
  have hx' : x ∈ thickening δ (closedBall c (ρ t)) := by
    rw [thickening_closedBall hδ hρt.le, add_comm]; exact ball_subset_ball hρs.le hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 hx'
  exact mem_thickening_iff.2 ⟨(t, y), ⟨rfl, hy⟩, by rw [Prod.dist_eq]; exact max_lt hs hxy⟩

/-- **The radial derivative of sphere integrals.** For `u` of class `C¹`, the integral of `u` over
the sphere of radius `r` about `c`, parametrized by the unit sphere with the surface measure
`μ.toSphere`, has derivative `∫_S Du(c + R θ) θ dθ` in `r` at every `R`. -/
theorem _root_.ContDiff.hasDerivAt_integral_toSphere_add_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} (hu : ContDiff ℝ 1 u) (c : E) (R : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ∫ θ : sphere (0 : E) 1, u (c + r • (θ : E)) ∂μ.toSphere)
      (∫ θ : sphere (0 : E) 1, fderiv ℝ u (c + R • (θ : E)) θ ∂μ.toSphere) R := by
  have hu' : Continuous (fderiv ℝ u) := hu.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_closedBall c (|R| + 1)).exists_bound_of_continuousOn
    hu'.continuousOn
  have hmem : ∀ r ∈ ball R 1, ∀ θ : sphere (0 : E) 1, c + r • (θ : E) ∈ closedBall c (|R| + 1) :=
    fun r hr θ ↦ by
      simp only [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul,
        norm_eq_of_mem_sphere θ, mul_one, Real.norm_eq_abs]
      linarith [abs_sub_abs_le_abs_sub r R, Real.dist_eq r R ▸ mem_ball.1 hr]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C)
    (F' := fun r (θ : sphere (0 : E) 1) ↦ fderiv ℝ u (c + r • (θ : E)) θ) (ball_mem_nhds R one_pos)
    (Eventually.of_forall fun r ↦ (hu.continuous.comp (by fun_prop)).aestronglyMeasurable)
    ((hu.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hu'.comp (f := fun θ : sphere (0 : E) 1 ↦ c + R • (θ : E)) (by fun_prop)).clm_apply
      (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun θ r hr ↦ ?_) (integrable_const C)
    (ae_of_all _ fun θ r _ ↦ ?_)).2
  · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_eq_of_mem_sphere θ, mul_one]
    exact hC _ (hmem r hr θ)
  · simpa [Function.comp_def] using
      ((hu.differentiable one_ne_zero (c + r • (θ : E))).hasFDerivAt.comp_hasDerivAt r
        (((hasDerivAt_id r).smul_const (θ : E)).const_add c))

end Radial

end TauCeti
