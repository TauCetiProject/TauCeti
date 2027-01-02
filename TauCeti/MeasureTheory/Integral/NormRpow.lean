/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.Lebesgue.Semicontinuity
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integrals of a weakly singular norm power

Let `E` be a finite-dimensional real normed space of dimension `d`.  This file
computes the integral of the kernel `x ↦ ‖x‖ ^ s` on a ball centred at the origin, for every
exponent `s > -d`.  The singularity is locally integrable because the radial Jacobian is
`r ^ (d - 1)`.  For an additive Haar measure `μ` and `R ≥ 0`,

`\int x in ball 0 R, ‖x‖ ^ s ∂μ = d * μ.real (ball 0 1) * (R ^ (d + s) / (d + s))`.

Outside a ball of radius `R > 0` the kernel is integrable exactly when `s < -d`, with
`\int x in (closedBall 0 R)ᶜ, ‖x‖ ^ s ∂μ = d * μ.real (ball 0 1) * (R ^ (d + s) / -(d + s))`.
At the borderline exponent `s = -d` the integral over an annulus `a < ‖x‖ < b` is logarithmic,
`d * μ.real (ball 0 1) * log (b / a)`.

The weakly singular exponent `s = 1 - d` gives the value `d * μ.real (ball 0 1) * R`; this is
the kernel bound used when the straight-segment estimate is averaged over a ball in the proof of
the Poincaré--Wirtinger inequality.  When `d > 1`, the exponents `s = (1 - d) q` with
`q < d / (d - 1)` are the ones met in Hölder's inequality against the Riesz potential in Morrey's
inequality.  When `d = 1`, the kernel is constant and imposes no upper bound on `q`.
For `s > 1 - d` the integral over `ball x r` is `o(r)`, so a function `f` dominated by
`C ‖x - y‖ ^ s` near `x` has `∫_{B(x, r)} ‖f‖ = o(r)`, i.e. `r⁻¹ ∫_{B(x, r)} ‖f‖` tends to `0`: the
smallness at a point under which the point is removable for weak derivatives.

The truncated kernel `min (K ‖h‖, 2 M) ^ q / ‖h‖ ^ (d + s q)` has finite Haar integral over `E` for
`0 < s < 1` and `q > 0`. This is the kernel estimate behind the bound on the Gagliardo–Slobodeckij
energy of a product with a bounded Lipschitz multiplier.

On the real line, a pole may also sit off the line: for `e ∈ ℂ` and `s > -1`, the kernel
`x ↦ |x - e| ^ s` has finite lower integral over every closed interval, since for `s ≤ 0` it is
at most `|x - Re e| ^ s`.

## Main declarations

* `TauCeti.integrableOn_norm_rpow_ball`: integrability on a centred ball, and
  `TauCeti.integrableOn_norm_rpow_ball_iff`: its converse on a nontrivial space.
* `TauCeti.integrable_norm_rpow_mul_of_support_subset_ball`: the kernel times a bounded cutoff
  supported in a centred ball is integrable on the whole space.
* `TauCeti.integral_norm_rpow_ball`: the exact radial integral.
* `TauCeti.tendsto_inv_mul_setIntegral_norm_ball_of_ae_norm_le_mul_norm_sub_rpow`: a function
  dominated by `C ‖x - y‖ ^ s`, `s > 1 - d`, has `∫_{B(x, r)} ‖f‖ = o(r)`, i.e.
  `r⁻¹ ∫_{B(x, r)} ‖f‖ → 0`.
* `TauCeti.integrableOn_norm_rpow_compl_closedBall_iff`,
  `TauCeti.memLp_norm_rpow_compl_closedBall_iff`: integrability and `Lᵖ` membership outside a
  ball, `TauCeti.integrableAtFilter_norm_rpow_cobounded`: integrability at infinity for
  `s < -d`, and `TauCeti.integral_norm_rpow_compl_closedBall`: the exact integral there for
  `s < -d` and `R > 0`; the statement assumes only `s ≤ -d` and `0 ≤ R`, and in the extra
  degenerate cases `R = 0` or `s = -d` both sides are `0`.
* `TauCeti.integrableOn_norm_sub_rpow_compl_closedBall_iff`,
  `TauCeti.integrableOn_norm_sub_rpow_compl_closedBall`,
  `TauCeti.integral_norm_sub_rpow_compl_closedBall`: the translated counterparts for
  `x ↦ ‖x₀ - x‖ ^ s` outside a closed ball centred at `x₀`.
* `TauCeti.setLIntegral_compl_ball_inv_enorm_rpow_lt_top`: for `r > d`, the kernel
  `‖x‖ ^ -r` has finite lower Haar integral outside a ball of positive radius.
* `TauCeti.lintegral_min_rpow_div_lt_top`: for `0 < s < 1` and `q > 0`, the truncated kernel
  `min (K ‖h‖, L) ^ q / ‖h‖ ^ (d + s q)` has finite Haar integral.
* `TauCeti.integrable_norm_rpow_mul_min_one_mul_norm` and
  `TauCeti.integral_norm_rpow_mul_min_one_mul_norm`: for `-(d + 1) < s < -d` and `r ≥ 0`, the
  kernel `‖x‖ ^ s * min 1 (r ‖x‖)` is integrable, and its integral is homogeneous of degree
  `-(d + s)` in `r`.
* `MeasureTheory.Measure.not_integrable_norm_sub_rpow`: a power of the distance to a point is
  never integrable over the whole space, for an additive Haar measure on a nontrivial space.
* `TauCeti.integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball`,
  `TauCeti.integrableOn_norm_sub_rpow_ball`: translation equivalence and integrability after
  translation.
* `TauCeti.integral_norm_sub_rpow_ball`: the exact integral with any centre.
* `TauCeti.integral_norm_sub_inv_ball`: the exact integral of `‖x - y‖⁻¹` over a ball centred
  at `x`, in dimension at least two.
* `TauCeti.integrable_norm_sub_rpow_mul_norm_and_integral_le`: for `-d < s ≤ 0`, the potential
  `∫ ‖x - t‖ ^ s ‖κ t‖ dt` of a bounded integrable function `κ` is bounded uniformly in the pole
  `x`.
* `TauCeti.integrableOn_annulus_norm_sub_rpow`: every power of the distance to the centre is
  integrable on an annulus.
* `TauCeti.integral_annulus_norm_rpow_neg_finrank`,
  `TauCeti.integral_annulus_norm_sub_rpow_neg_finrank`: at the critical exponent `s = -d` and for
  `0 < a ≤ b`, the integral over the annulus `a < ‖x‖ < b` is `d * μ.real (ball 0 1) * log (b / a)`,
  with any centre; `TauCeti.setLIntegral_enorm_sub_rpow_neg_finrank_le_of_subset_annulus`: the same
  bound for the lower integral over any subset of the annulus.
* `TauCeti.locallyIntegrable_norm_sub_rpow`: local integrability after translation.
* `ContinuousOn.locallyIntegrable_of_isBoundedUnder_norm_rpow_mul_norm`: local integrability
  from a power bound near zero and continuity away from zero.
* `ContinuousOn.locallyIntegrable_of_smul_eq_rpow_smul`: a function continuous away from zero
  and homogeneous of degree `s > -d` is locally integrable, and
  `ContinuousOn.locallyIntegrable_norm_pow_smul_of_smul_eq_rpow_smul`: so is `‖x‖ ^ m f` for `f`
  homogeneous of degree `s` with `s + m > -d`.
* `TauCeti.integrable_norm_rpow_smul`: for `s > -d`, `‖x‖ ^ s ψ(x)` is integrable for every
  continuous compactly supported `ψ`; `TauCeti.integrable_div_norm_pow`: so is `g(x) / ‖x‖ ^ m`
  for a natural number `m < d` and a continuous compactly supported real `g`, and
  `TauCeti.lintegral_ofReal_div_enorm_pow_eq` identifies its extended integral for `g ≥ 0`.
* `TauCeti.setLIntegral_closedBall_enorm_sub_rpow`: the lower integral with any centre, over a
  closed ball.
* `TauCeti.lintegral_setLIntegral_enorm_sub_rpow_le`: an upper bound
  `n μ(B(0, 1)) D ^ (n + s) / (n + s) · ν A` for the integral over a set of centres `p` of the
  potential `∫ x in A, ‖x - p‖ ^ s dν` of an s-finite measure `ν`.
* `TauCeti.measurable_enorm_sub_rpow`: every real power of `‖x - y‖ₑ` is jointly measurable in
  `(x, y)`, in any second-countable seminormed group.
* `TauCeti.ae_enorm_le_ofReal_mul_enorm_sub_rpow_of_norm_le`: off-diagonal real-norm domination
  `‖f y‖ ≤ C * ‖x - y‖ ^ s` on a measurable set implies `∀ᵐ y, ‖f y‖ₑ ≤ ofReal C * ‖x - y‖ₑ ^ s`
  under any null-singleton measure.
* `TauCeti.setLIntegral_enorm_sub_rpow_le_of_mem_closure`,
  `TauCeti.setIntegral_norm_sub_rpow_le_of_mem_closure`: diameter bounds on any bounded set for
  poles in its closure and exponents `s > -d`, together with divergence `= ∞` at interior poles for
  `s ≤ -d` (`TauCeti.setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior`).
* `TauCeti.setLAverage_ball_enorm_sub_rpow_lt_top`,
  `TauCeti.setLAverage_ball_enorm_sub_rpow_eq_top`: the average over a ball about the pole is
  finite for `s > -d` and infinite for `s ≤ -d`.
* `TauCeti.setLAverage_ball_enorm_sub_rpow_le`: for `-d < s ≤ 0`, the average of `‖x - z‖ ^ s` over
  `B(y, ρ)` is at most `d 4ᵈ / (d + s) · (‖x - y‖ + 2ρ) ^ s`, uniformly in the pole `x`.
* `LowerSemicontinuousAt.lintegral_enorm_sub_rpow_mul_eq_top`: for `s ≤ -d` nonzero,
  `∫ ‖x - y‖ ^ s g(y) dy = ∞` when `g ≥ 0` is lower semicontinuous and nonzero at `x`, and
  `LowerSemicontinuousAt.lintegral_div_enorm_pow_eq_top`: `∫ g(x) / ‖x‖ ^ m = ∞` for a natural
  number `m ≥ 1` with `d ≤ m` when `g ≥ 0` is lower semicontinuous and nonzero at the origin.
* `TauCeti.integral_norm_sub_rpow_one_sub_finrank_le`: the translated-ball bound, for `s = 1 - d`.
* `TauCeti.memLp_div_pow_compl_closedBall_iff` and
  `TauCeti.memLp_div_sub_pow_compl_closedBall_iff`: `a / (z - c) ^ m` is in `Lᵖ` off a disc
  centred at `c` exactly when `2 < m p`.
* `Bornology.IsBounded.memLp_of_ae_norm_le_mul_norm_sub_rpow`: on a bounded set, a function
  dominated almost everywhere by `C ‖x - y‖ ^ s` is `Lʳ` for every finite `r` with `-d < s r`.
* `Bornology.IsBounded.memLp_norm_inv_restrict`, `TauCeti.not_memLp_norm_inv_closedBall`:
  `‖x‖⁻¹` is `Lʳ` on bounded sets for `r < dim E`, and not near the origin for `r ≥ dim E`.
* `TauCeti.not_memLp_norm_rpow_neg_smul`: if `‖χ‖ = 1` near the origin, `‖x‖ ^ (-b) χ(x)` is not
  `L^q` when `dim E ≤ b q`.
* `Bornology.IsBounded.memLp_norm_rpow_restrict`,
  `Bornology.IsBounded.memLp_norm_rpow_restrict_iff`: `‖x‖ ^ s` is `Lᵖ` on a bounded
  neighbourhood of the origin exactly when `-d < s p`.
* `TauCeti.not_memLp_id`: on a nontrivial finite-dimensional space with an additive Haar measure,
  the identity map does not belong to global `Lᵖ` for any nonzero exponent `p`.
* `Complex.setLIntegral_closedBall_enorm_ofReal_sub_rpow_lt_top`: for `e ∈ ℂ` and `s > -1`,
  `∫⁻ x in closedBall c R, ‖(x : ℂ) - e‖ₑ ^ s < ∞` over the real line.

## References

The statements and radial proof are adapted from Scott Armstrong and Julia Kempe's Apache-2.0
`scottnarmstrong/DeGiorgi/DeGiorgi/Poincare.lean`, commit
`4c1b3077d3782b24065184df4ba59501b2e56fc7`, lines 750--870.  The formulation here uses an
arbitrary additive Haar measure and Mathlib's `MeasureTheory.integral_fun_norm_addHaar`.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

/-- For every real exponent `s`, the kernel `‖x - y‖ₑ ^ s` is jointly measurable in `(x, y)`. -/
theorem measurable_enorm_sub_rpow {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] (s : ℝ) :
    Measurable fun z : E × E ↦ ‖z.1 - z.2‖ₑ ^ s := by
  simpa only [eDist_eq_eNorm_sub] using
    (measurable_edist : Measurable fun z : E × E ↦ edist z.1 z.2).pow_const s

/-- Off-diagonal real-norm domination `‖f y‖ ≤ C * ‖x - y‖ ^ s` on a measurable set `Ω` implies
almost-everywhere extended-norm domination `‖f y‖ₑ ≤ ENNReal.ofReal C * ‖x - y‖ₑ ^ s` under
`μ.restrict Ω` whenever singletons have `μ`-measure zero. -/
theorem ae_enorm_le_ofReal_mul_enorm_sub_rpow_of_norm_le {E F : Type*} [SeminormedAddGroup E]
    [MeasurableSpace E] {μ : Measure E} [NullSingletonClass μ] [SeminormedAddGroup F]
    {Ω : Set E} (hΩ : MeasurableSet Ω) {f : E → F} {x : E} {s C : ℝ}
    (hf : ∀ y ∈ Ω, x ≠ y → ‖f y‖ ≤ C * ‖x - y‖ ^ s) :
    ∀ᵐ y ∂μ.restrict Ω, ‖f y‖ₑ ≤ ENNReal.ofReal C * ‖x - y‖ₑ ^ s := by
  filter_upwards [ae_restrict_mem hΩ,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := μ) x))] with y hy hyx
  calc ‖f y‖ₑ = ENNReal.ofReal ‖f y‖ := (ofReal_norm _).symm
    _ ≤ ENNReal.ofReal (C * ‖x - y‖ ^ s) := ENNReal.ofReal_le_ofReal (hf y hy (Ne.symm hyx))
    _ = ENNReal.ofReal C * ENNReal.ofReal (‖x - y‖ ^ s) :=
        ENNReal.ofReal_mul' (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal ‖x - y‖ ^ s :=
        mul_le_mul_right (ENNReal.ofReal_rpow_le (norm_nonneg _)) _
    _ = ENNReal.ofReal C * ‖x - y‖ₑ ^ s := by rw [ofReal_norm]

/-- Translation invariance reducing integrability of `y ↦ ‖x - y‖ ^ s` on `ball x R` to
integrability of `z ↦ ‖z‖ ^ s` on `ball 0 R`. -/
theorem integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball {E : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E}
    [μ.IsAddLeftInvariant] {s R : ℝ} (x : E) :
    IntegrableOn (fun y : E => ‖x - y‖ ^ s) (ball x R) μ ↔
      IntegrableOn (fun z : E => ‖z‖ ^ s) (ball 0 R) μ := by
  have hpre : (fun z : E => x + z) ⁻¹' ball x R = ball (0 : E) R := by ext z; simp [mem_ball]
  rw [← (measurePreserving_add_left μ x).integrableOn_comp_preimage
    (measurableEmbedding_addLeft x), hpre]
  simp only [Function.comp_def, sub_add_cancel_left, norm_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {mu : Measure E} [mu.IsAddHaarMeasure]

/-- The kernel `x ↦ ‖x‖ ^ s` is integrable on every ball centred at the origin when
`-dim E < s`. -/
theorem integrableOn_norm_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) {R : ℝ} :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (ball 0 R) mu := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hs0 : 0 < s := by simpa [Module.finrank_zero_of_subsingleton] using hs
    simp only [norm_of_subsingleton, Real.zero_rpow hs0.ne']
    exact integrableOn_zero
  refine integrableOn_ball_of_norm_le_rpow (μ := mu) Module.finrank_pos
    (C := 1) (α := -s) (by linarith) ?_ ?_
  · filter_upwards with x
    rw [neg_neg, one_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _)]
  · exact (by fun_prop : Measurable fun x : E => ‖x‖ ^ s).aestronglyMeasurable

/-- When `-dim E < s`, the kernel `x ↦ ‖x‖ ^ s` times an almost everywhere bounded cutoff `c`
supported in a centred ball is integrable on the whole space. -/
theorem integrable_norm_rpow_mul_of_support_subset_ball {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) {R C : ℝ} {c : E → ℝ} (hc : AEStronglyMeasurable c mu)
    (hcC : ∀ᵐ x ∂mu, ‖c x‖ ≤ C) (hcR : Function.support c ⊆ ball 0 R) :
    Integrable (fun x : E => ‖x‖ ^ s * c x) mu :=
  (integrableOn_iff_integrable_of_support_subset ((Function.support_mul_subset_right _ _).trans
    hcR)).1 ((integrableOn_norm_rpow_ball hs).mul_bdd hc.restrict (ae_restrict_of_ae hcC))

/-- On a nontrivial space, the kernel `x ↦ ‖x‖ ^ s` is integrable on a ball of positive radius
centred at the origin exactly when `-dim E < s`. -/
theorem integrableOn_norm_rpow_ball_iff [Nontrivial E] {s R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (ball 0 R) mu ↔ -(Module.finrank ℝ E : ℝ) < s := by
  have hd : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
  have hcongr : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • y ^ s) (Ioo 0 R) ↔
      IntegrableOn (fun y : ℝ => y ^ ((Module.finrank ℝ E : ℝ) - 1 + s)) (Ioo 0 R) :=
    integrableOn_congr_fun (fun y hy => by
      rw [smul_eq_mul, Real.rpow_add hy.1, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one])
      measurableSet_Ioo
  rw [integrableOn_fun_norm_addHaar mu (f := fun r : ℝ => r ^ s), hcongr,
    intervalIntegral.integrableOn_Ioo_rpow_iff hR]
  constructor <;> intro h <;> linarith

/-- The radial profile of `‖x‖ ^ s` outside the closed ball of radius `R`, multiplied by the
polar Jacobian `r ^ (d - 1)`, is the single power `r ^ (d - 1 + s)` for `r > R`. -/
private theorem radial_indicator_rpow_eqOn {d : ℕ} (hd : 1 ≤ d) (s R : ℝ) :
    EqOn (fun r : ℝ => r ^ (d - 1) • (Ioi R).indicator (fun r => r ^ s) r)
      ((Ioi R).indicator fun r => r ^ ((d : ℝ) - 1 + s)) (Ioi 0) := by
  intro r hr
  by_cases h : R < r
  · simp only [indicator_of_mem (show r ∈ Ioi R from h), smul_eq_mul]
    rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
  · simp [h]

/-- A norm power is integrable outside a positive-radius closed ball exactly below the
negative dimension. This includes divergence at the logarithmic borderline. -/
theorem integrableOn_norm_rpow_compl_closedBall_iff [Nontrivial E] {s R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (closedBall 0 R)ᶜ mu ↔
      s < -(Module.finrank ℝ E : ℝ) := by
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  let f : ℝ → ℝ := (Ioi R).indicator (fun r => r ^ s)
  have hnorm : (fun x : E => f ‖x‖) =
      (closedBall (0 : E) R)ᶜ.indicator (fun x => ‖x‖ ^ s) := by
    funext x
    simp [f, Set.indicator, mem_closedBall, not_le]
  have hrad := integrable_fun_norm_addHaar mu (f := f)
  rw [hnorm, integrable_indicator_iff isClosed_closedBall.measurableSet.compl] at hrad
  have heq : EqOn (fun r : ℝ => r ^ (d-1) • f r)
      ((Ioi R).indicator (fun r => r ^ ((d : ℝ)-1+s))) (Ioi 0) :=
    radial_indicator_rpow_eqOn hd s R
  have hsupp : Function.support ((Ioi R).indicator (fun r : ℝ => r ^ ((d : ℝ)-1+s))) ⊆ Ioi 0 :=
    (support_indicator_subset).trans (Ioi_subset_Ioi hR.le)
  rw [integrableOn_congr_fun heq measurableSet_Ioi,
    integrableOn_iff_integrable_of_support_subset hsupp,
    integrable_indicator_iff measurableSet_Ioi, integrableOn_Ioi_rpow_iff hR] at hrad
  exact hrad.trans (by dsimp [d]; constructor <;> intro h <;> linarith)

/-- Outside a ball of positive radius, the kernel `‖x‖ₑ ^ -r` has finite lower Haar integral
when `r` exceeds the dimension. This is the tail of a Gagliardo–Slobodeckij kernel
`‖x - y‖ ^ -(d + s p)`, `s p > 0`, away from the diagonal. -/
theorem setLIntegral_compl_ball_inv_enorm_rpow_lt_top {r R : ℝ}
    (hr : (Module.finrank ℝ E : ℝ) < r) (hR : 0 < R) :
    ∫⁻ x in (ball (0 : E) R)ᶜ, (‖x‖ₑ ^ r)⁻¹ ∂mu < ∞ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the trivial space, the exterior of a ball of positive radius is empty.
    have hempty : (ball (0 : E) R)ᶜ = ∅ :=
      compl_empty_iff.2 (eq_univ_of_forall fun x => by simp [Subsingleton.elim x 0, hR])
    simp [hempty]
  calc ∫⁻ x in (ball (0 : E) R)ᶜ, (‖x‖ₑ ^ r)⁻¹ ∂mu
      = ∫⁻ x in (ball (0 : E) R)ᶜ, ENNReal.ofReal (‖x‖ ^ (-r)) ∂mu := by
        refine setLIntegral_congr_fun measurableSet_ball.compl fun x hx => ?_
        have hx0 : 0 < ‖x‖ := hR.trans_le (by simpa using hx)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hx0,
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hx0 r), Real.rpow_neg (norm_nonneg x)]
    _ ≤ ∫⁻ x in (closedBall (0 : E) (R / 2))ᶜ, ENNReal.ofReal (‖x‖ ^ (-r)) ∂mu :=
        lintegral_mono_set (compl_subset_compl.2 (closedBall_subset_ball (half_lt_self hR)))
    _ < ∞ := ((integrableOn_norm_rpow_compl_closedBall_iff (half_pos hR)).2
        (by linarith)).setLIntegral_lt_top

open Module in
open scoped NNReal in
/-- On a space `E` of dimension `d`, the kernel
`min (K ‖h‖, L) ^ q / ‖h‖ ^ (d + s q)` has finite Haar integral for `0 < s < 1` and `q > 0`. -/
theorem lintegral_min_rpow_div_lt_top {s q : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hq : 0 < q) (K L : ℝ≥0) :
    ∫⁻ h, min ((K : ℝ≥0∞) * ‖h‖ₑ) L ^ q / ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * q) ∂mu < ∞ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero the kernel vanishes, since its numerator does.
    simp [Subsingleton.elim _ (0 : E), ENNReal.zero_rpow_of_pos hq]
  -- Use the integrable bounds K ^ q ‖h‖ ^ (q - d - s q) near zero and
  -- L ^ q ‖h‖ ^ (-d - s q) at infinity.
  have hne : ∀ᵐ h ∂mu, h ≠ 0 := (Set.countable_singleton (0 : E)).ae_notMem _
  -- off the origin, a constant times `‖h‖ₑ ^ r / ‖h‖ₑ ^ (d + s q)` is a real power of the norm
  have hdiv {h : E} (hh : h ≠ 0) (c : ℝ≥0∞) (r : ℝ) :
      c * ‖h‖ₑ ^ r / ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * q) =
        c * ENNReal.ofReal (‖h‖ ^ (r - ((finrank ℝ E : ℝ) + s * q))) := by
    rw [mul_div_assoc, ← ENNReal.rpow_sub _ _ (eNorm_ne_zero.2 hh) eNorm_ne_top,
      ← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hh)]
  have hc {c : ℝ≥0∞} (h : c ≠ ∞) : c ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq.le h
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : E)) (ε := 1))]
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · calc _ ≤ ∫⁻ h in ball (0 : E) 1, (K : ℝ≥0∞) ^ q *
          ENNReal.ofReal (‖h‖ ^ (q - ((finrank ℝ E : ℝ) + s * q))) ∂mu := by
          refine lintegral_mono_ae (ae_restrict_of_ae (hne.mono fun h hh ↦ ?_))
          calc _ ≤ ((K : ℝ≥0∞) * ‖h‖ₑ) ^ q / ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * q) := by
                gcongr; exact min_le_left _ _
            _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, hdiv hh]
      _ < ∞ := by
        rw [lintegral_const_mul' _ _ (hc ENNReal.coe_ne_top)]
        exact ENNReal.mul_lt_top (hc ENNReal.coe_ne_top).lt_top
          (integrableOn_norm_rpow_ball (by nlinarith)).setLIntegral_lt_top
  · calc _ ≤ ∫⁻ h in (ball (0 : E) 1)ᶜ, (L : ℝ≥0∞) ^ q *
          ENNReal.ofReal (‖h‖ ^ (0 - ((finrank ℝ E : ℝ) + s * q))) ∂mu := by
          refine lintegral_mono_ae (ae_restrict_of_ae (hne.mono fun h hh ↦ ?_))
          calc _ ≤ (L : ℝ≥0∞) ^ q * ‖h‖ₑ ^ (0 : ℝ) /
                ‖h‖ₑ ^ ((finrank ℝ E : ℝ) + s * q) := by
                rw [ENNReal.rpow_zero, mul_one]; gcongr; exact min_le_right _ _
            _ = _ := hdiv hh _ _
      _ ≤ ∫⁻ h in (closedBall (0 : E) 2⁻¹)ᶜ, (L : ℝ≥0∞) ^ q *
          ENNReal.ofReal (‖h‖ ^ (0 - ((finrank ℝ E : ℝ) + s * q))) ∂mu :=
        lintegral_mono_set (Set.compl_subset_compl.2 (closedBall_subset_ball (by norm_num)))
      _ < ∞ := by
        rw [lintegral_const_mul' _ _ (hc ENNReal.coe_ne_top)]
        exact ENNReal.mul_lt_top (hc ENNReal.coe_ne_top).lt_top
          (((integrableOn_norm_rpow_compl_closedBall_iff (by norm_num)).2
            (by nlinarith)).setLIntegral_lt_top)

/-- For `-(d + 1) < s < -d`, where `d = dim E`, and `0 ≤ r`, the function
`‖x‖ ^ s * min 1 (r * ‖x‖)` is integrable: the factor `min 1 (r * ‖x‖)` gains one power of `‖x‖`
at the origin and is bounded at infinity. -/
theorem integrable_norm_rpow_mul_min_one_mul_norm {s r : ℝ}
    (hs0 : -(Module.finrank ℝ E + 1 : ℝ) < s) (hs1 : s < -(Module.finrank ℝ E : ℝ))
    (hr : 0 ≤ r) : Integrable (fun x : E => ‖x‖ ^ s * min 1 (r * ‖x‖)) mu := by
  have hmeas : Measurable fun x : E => ‖x‖ ^ s * min 1 (r * ‖x‖) := by fun_prop
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => by positivity)]
  refine (lintegral_mono fun x => le_of_eq ?_).trans_lt (lintegral_min_rpow_div_lt_top (mu := mu)
    (s := -(Module.finrank ℝ E + s)) (by linarith) (by linarith) one_pos r.toNNReal 1)
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hexp : (Module.finrank ℝ E : ℝ) + -(Module.finrank ℝ E + s) * 1 = -s := by ring
  have hpow : ENNReal.ofReal (‖x‖ ^ s) = ‖x‖ₑ ^ s := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.2 hx)]
  have hmin : ENNReal.ofReal (min 1 (r * ‖x‖)) = min (ENNReal.ofReal r * ‖x‖ₑ) 1 := by
    rw [min_comm 1 (r * ‖x‖), ENNReal.ofReal_min, ENNReal.ofReal_mul hr, ofReal_norm,
      ENNReal.ofReal_one]
  calc ENNReal.ofReal (‖x‖ ^ s * min 1 (r * ‖x‖))
      = ‖x‖ₑ ^ s * min (ENNReal.ofReal r * ‖x‖ₑ) 1 := by
        rw [ENNReal.ofReal_mul (by positivity), hpow, hmin]
    _ = min (ENNReal.ofReal r * ‖x‖ₑ) 1 / ‖x‖ₑ ^ (-s) := by
        rw [ENNReal.rpow_neg, div_eq_mul_inv, inv_inv, mul_comm (‖x‖ₑ ^ s)]
    _ = _ := by
        rw [hexp, ENNReal.rpow_one, ENNReal.ofNNReal_toNNReal, ENNReal.coe_one]

/-- The integral `∫ ‖x‖ ^ s * min 1 (r * ‖x‖)` is homogeneous of degree `-(d + s)` in `r ≥ 0`,
where `d = dim E`. No integrability is assumed: both sides are `0`
if `‖x‖ ^ s * min 1 ‖x‖` is not integrable. -/
theorem integral_norm_rpow_mul_min_one_mul_norm {s r : ℝ} (hr : 0 ≤ r) :
    ∫ x : E, ‖x‖ ^ s * min 1 (r * ‖x‖) ∂mu =
      r ^ (-(Module.finrank ℝ E + s)) * ∫ x : E, ‖x‖ ^ s * min 1 ‖x‖ ∂mu := by
  rcases hr.eq_or_lt with rfl | hr
  · -- At `r = 0` the left side is `0`; so is the right side, where for `s = -d` the integral
    -- vanishes because the integrand is not integrable at infinity.
    rcases eq_or_ne (-(Module.finrank ℝ E + s)) 0 with h0 | h0
    · have hJ : ∫ x : E, ‖x‖ ^ s * min 1 ‖x‖ ∂mu = 0 := by
        rcases subsingleton_or_nontrivial E with hE | hE
        · simp [norm_of_subsingleton]
        refine integral_undef fun hint => ?_
        have h1 : IntegrableOn (fun x : E => ‖x‖ ^ s) (closedBall 0 1)ᶜ mu :=
          hint.integrableOn.congr_fun (fun x hx => by
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
            simp [min_eq_left hx.le]) isClosed_closedBall.measurableSet.compl
        linarith [(integrableOn_norm_rpow_compl_closedBall_iff one_pos).1 h1]
      simp [hJ]
    · rw [Real.zero_rpow h0]
      simp
  have h := Measure.integral_comp_smul_of_nonneg mu
    (fun x : E => ‖x‖ ^ s * min 1 ‖x‖) r (hR := hr.le)
  simp only [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _), mul_assoc,
    integral_const_mul, smul_eq_mul] at h
  rw [neg_add_rev, Real.rpow_add hr, Real.rpow_neg hr.le, Real.rpow_neg hr.le, Real.rpow_natCast,
    mul_assoc, ← h, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr s).ne']

/-- On a nontrivial space, the translated kernel `x ↦ ‖x₀ - x‖ ^ s` is integrable outside a
positive-radius closed ball centred at `x₀` exactly when the exponent is below the negative
dimension. -/
theorem integrableOn_norm_sub_rpow_compl_closedBall_iff [Nontrivial E] {s R : ℝ} (hR : 0 < R)
    (x₀ : E) :
    IntegrableOn (fun x : E => ‖x₀ - x‖ ^ s) (closedBall x₀ R)ᶜ mu ↔
      s < -(Module.finrank ℝ E : ℝ) := by
  have hpre : (fun z : E => x₀ + z) ⁻¹' (closedBall x₀ R)ᶜ = (closedBall (0 : E) R)ᶜ := by
    ext z; simp [mem_closedBall]
  rw [← integrableOn_norm_rpow_compl_closedBall_iff (mu := mu) hR,
    ← (measurePreserving_add_left mu x₀).integrableOn_comp_preimage
      (measurableEmbedding_addLeft x₀), hpre]
  simp only [Function.comp_def, sub_add_cancel_left, norm_neg]

/-- The translated kernel `x ↦ ‖x₀ - x‖ ^ s` is integrable outside a positive-radius closed ball
centred at `x₀` when the exponent is below the negative dimension. -/
theorem integrableOn_norm_sub_rpow_compl_closedBall {s : ℝ}
    (hs : s < -(Module.finrank ℝ E : ℝ)) {R : ℝ} (hR : 0 < R) (x₀ : E) :
    IntegrableOn (fun x : E => ‖x₀ - x‖ ^ s) (closedBall x₀ R)ᶜ mu := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact integrableOn_empty.mono_set fun x hx => hx (by simp [Subsingleton.elim x x₀, hR.le])
  · exact (integrableOn_norm_sub_rpow_compl_closedBall_iff (mu := mu) hR x₀).2 hs

/-- A norm power is integrable at infinity when its exponent is below the negative dimension. -/
theorem integrableAtFilter_norm_rpow_cobounded {s : ℝ} (hs : s < -(Module.finrank ℝ E : ℝ)) :
    IntegrableAtFilter (fun x : E => ‖x‖ ^ s) (Bornology.cobounded E) mu := by
  refine ⟨(closedBall 0 1)ᶜ, (hasBasis_cobounded_compl_closedBall 0).mem_of_mem trivial, ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- On the trivial space, the exterior of the unit ball is empty.
    exact integrableOn_empty.mono_set fun x hx => hx (by simp [Subsingleton.elim x 0])
  · exact (integrableOn_norm_rpow_compl_closedBall_iff one_pos).2 hs

/-- For a finite exponent `p`, a norm power lies in `Lᵖ` outside a positive-radius closed ball
exactly when `s p < -dim E`. At `p = 0` both sides are false: the function has no zero there and
the region has infinite measure. -/
theorem memLp_norm_rpow_compl_closedBall_iff [Nontrivial E] {s R : ℝ} (hR : 0 < R)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun x : E => ‖x‖ ^ s) p (mu.restrict (closedBall 0 R)ᶜ) ↔
      s * p.toReal < -(Module.finrank ℝ E : ℝ) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · have := NormedSpace.noncompactSpace ℝ E
    refine iff_of_false (fun h ↦ (memLp_zero_iff.1 h).2.ne (top_unique ?_)) (by simp)
    calc ∞ = mu.restrict (closedBall 0 R)ᶜ (closedBall 0 R)ᶜ := by
          rw [Measure.restrict_apply_self,
            Measure.measure_compl_eq_top_of_isCompact_closure_of_isAddLeftInvariant _
              isBounded_closedBall.isCompact_closure]
      _ ≤ _ := measure_mono fun x hx ↦ by
          have hx0 : x ≠ 0 := fun h ↦ hx (by simp [h, hR.le])
          exact eNorm_ne_zero.2 (Real.rpow_pos_of_pos (norm_pos_iff.2 hx0) s).ne'
  rw [← integrable_norm_rpow_iff
    (by fun_prop : Measurable fun x : E => ‖x‖ ^ s).aestronglyMeasurable hp0 hp, ← IntegrableOn,
    ← integrableOn_norm_rpow_compl_closedBall_iff (mu := mu) hR]
  refine integrableOn_congr_fun (fun x _ => ?_) isClosed_closedBall.measurableSet.compl
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s),
    ← Real.rpow_mul (norm_nonneg x)]

/-- A power of the distance to a point is not integrable for an additive Haar measure on a
nontrivial finite-dimensional space, for every real exponent: integrability near the point needs
`-finrank < p` and integrability away from it needs `p < -finrank`. -/
theorem _root_.MeasureTheory.Measure.not_integrable_norm_sub_rpow [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ) (b : E) :
    ¬ Integrable (fun x ↦ ‖x - b‖ ^ p) μ := fun hint ↦ by
  have h0 : Integrable (fun x : E ↦ ‖x‖ ^ p) μ :=
    ((measurePreserving_sub_right μ b).integrable_comp_emb
      (MeasurableEquiv.subRight b).measurableEmbedding).1 hint
  have h1 := (integrableOn_norm_rpow_ball_iff (E := E) (mu := μ) (s := p)
    (R := 1) one_pos).1 h0.integrableOn
  have h2 := (integrableOn_norm_rpow_compl_closedBall_iff (E := E) (mu := μ) (s := p)
    (R := 1) one_pos).1 h0.integrableOn
  linarith

/-- The exact integral of the kernel `x ↦ ‖x‖ ^ s` outside a closed ball of nonnegative radius
centred at the origin, for `s ≤ -dim E`. At the degenerate boundaries `R = 0` or `s = -dim E`
both sides vanish (the left-hand side by non-integrability or an empty domain, and the right-hand
side by `0 ^ x = 0` or division by zero). -/
theorem integral_norm_rpow_compl_closedBall {s : ℝ} (hs : s ≤ -(Module.finrank ℝ E : ℝ))
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ s ∂mu =
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / -((Module.finrank ℝ E : ℝ) + s)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [closedBall_eq_singleton_of_subsingleton hR, eq_of_nonempty_of_subsingleton {0} univ,
      compl_univ]
    simp [Module.finrank_zero_of_subsingleton]
  rcases hR.eq_or_lt with rfl | hR'
  · rw [show (0 : ℝ) ^ ((Module.finrank ℝ E : ℝ) + s) / -((Module.finrank ℝ E : ℝ) + s) = 0 by
      rcases hs.eq_or_lt with rfl | hs'
      · simp
      · rw [Real.zero_rpow (by linarith), zero_div], mul_zero, closedBall_zero,
      restrict_compl_singleton]
    exact integral_undef (by simpa only [sub_zero] using mu.not_integrable_norm_sub_rpow s (0 : E))
  rcases hs.eq_or_lt with rfl | hs'
  · rw [add_neg_cancel, neg_zero, div_zero, mul_zero]
    exact integral_undef fun h =>
      (lt_irrefl _) ((integrableOn_norm_rpow_compl_closedBall_iff (mu := mu) hR').1 h)
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  let f : ℝ → ℝ := (Ioi R).indicator fun r => r ^ s
  have hconv : ∫ x in (closedBall (0 : E) R)ᶜ, ‖x‖ ^ s ∂mu = ∫ x : E, f ‖x‖ ∂mu := by
    rw [← integral_indicator isClosed_closedBall.measurableSet.compl]
    congr 1; funext x; simp [f, Set.indicator, mem_closedBall, not_le]
  have heq : EqOn (fun r : ℝ => r ^ (d - 1) • f r)
      ((Ioi R).indicator fun r => r ^ ((d : ℝ) - 1 + s)) (Ioi 0) :=
    radial_indicator_rpow_eqOn hd s R
  have hradial : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
      -R ^ ((d : ℝ) + s) / ((d : ℝ) + s) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi hR'.le),
      integral_Ioi_rpow_of_lt (by linarith) hR']
    ring_nf
  rw [hconv, integral_fun_norm_addHaar mu f, hradial, nsmul_eq_mul, smul_eq_mul, div_neg,
    neg_div]
  ring

/-- The exact integral of the translated kernel `x ↦ ‖x₀ - x‖ ^ s` outside a closed ball of
nonnegative radius centred at `x₀`, for `s ≤ -dim E`. At the degenerate boundaries `R = 0` or
`s = -dim E` both sides vanish (the left-hand side by non-integrability or an empty domain,
and the right-hand side by `0 ^ x = 0` or division by zero). -/
theorem integral_norm_sub_rpow_compl_closedBall {s : ℝ} (hs : s ≤ -(Module.finrank ℝ E : ℝ))
    {R : ℝ} (hR : 0 ≤ R) (x₀ : E) :
    ∫ x in (closedBall x₀ R)ᶜ, ‖x₀ - x‖ ^ s ∂mu =
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / -((Module.finrank ℝ E : ℝ) + s)) := by
  have hpre : (fun z : E => x₀ + z) ⁻¹' (closedBall x₀ R)ᶜ = (closedBall (0 : E) R)ᶜ := by
    ext z; simp [mem_closedBall]
  rw [← (measurePreserving_add_left mu x₀).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x₀), hpre]
  simpa only [sub_add_cancel_left, norm_neg] using
    integral_norm_rpow_compl_closedBall (mu := mu) hs hR

/-- The exact integral of the kernel `x ↦ ‖x‖ ^ s` on a ball centred at the origin, for
`-dim E < s`. The coefficient is stated using the chosen additive Haar measure, so the result
applies to both Lebesgue volume and its scalar multiples. -/
theorem integral_norm_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) {R : ℝ}
    (hR : 0 ≤ R) :
    ∫ x in ball (0 : E) R, ‖x‖ ^ s ∂mu =
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hs0 : 0 < s := by simpa [Module.finrank_zero_of_subsingleton] using hs
    simp [norm_of_subsingleton, Real.zero_rpow hs0.ne', Module.finrank_zero_of_subsingleton]
  let d := Module.finrank ℝ E
  let f : ℝ → ℝ := fun r => if 0 < r ∧ r < R then r ^ s else 0
  have hconv : ∫ x in ball (0 : E) R, ‖x‖ ^ s ∂mu = ∫ x : E, f ‖x‖ ∂mu := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    have hzero : mu ({0} : Set E) = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr hzero] with x hx
    simp only [f, indicator, mem_ball, dist_zero_right]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    simp only [and_iff_right hxpos]
  have hradial : ∫ x : E, f ‖x‖ ∂mu =
      d • mu.real (ball (0 : E) 1) • ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r :=
    integral_fun_norm_addHaar mu f
  have hd : 1 ≤ d := Module.finrank_pos
  have hds : -1 < (d : ℝ) - 1 + s := by linarith
  have hradialIntegral : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
      R ^ ((d : ℝ) + s) / ((d : ℝ) + s) := by
    have heq : Set.EqOn (fun r : ℝ => r ^ (d - 1) • f r)
        ((Ioo (0 : ℝ) R).indicator fun r => r ^ ((d : ℝ) - 1 + s)) (Ioi 0) := by
      intro r hr
      simp only [mem_Ioi] at hr
      simp only [f, smul_eq_mul, indicator, mem_Ioo]
      split_ifs with h
      · rw [← Real.rpow_natCast r (d - 1), Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr]
      · simp
    have hsupport : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r =
        ∫ r in Ioo (0 : ℝ) R, r ^ ((d : ℝ) - 1 + s) := by
      rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self]
    have hpower : ∫ r in Ioo (0 : ℝ) R, r ^ ((d : ℝ) - 1 + s) =
        R ^ ((d : ℝ) + s) / ((d : ℝ) + s) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR,
        integral_rpow (Or.inl hds), Real.zero_rpow (by linarith), sub_zero]
      congr 1 <;> ring_nf
    exact hsupport.trans hpower
  rw [hconv, hradial, hradialIntegral]
  simp only [nsmul_eq_mul, smul_eq_mul]
  simp [d, mul_assoc]

/-- The kernel with pole `x` and exponent `s > -dim E` is integrable on every ball centred
at `x`. -/
theorem integrableOn_norm_sub_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) (x : E)
    {R : ℝ} : IntegrableOn (fun y : E => ‖x - y‖ ^ s) (ball x R) mu :=
  (integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball x).2
    (integrableOn_norm_rpow_ball hs)

/-- The kernel with pole `x` and exponent `s > -dim E` is locally integrable. -/
theorem locallyIntegrable_norm_sub_rpow {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) (x : E) :
    LocallyIntegrable (fun y : E => ‖x - y‖ ^ s) mu := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball x
  exact (integrableOn_norm_sub_rpow_ball (mu := mu) hs x).mono_set hKR

open Filter Topology in
/-- If `f` is continuous away from zero and `‖x‖^s ‖f x‖` is bounded near zero, with `s` less
than the dimension, then `f` is locally integrable against Haar measure. -/
theorem _root_.ContinuousOn.locallyIntegrable_of_isBoundedUnder_norm_rpow_mul_norm {F : Type*}
    [NormedAddCommGroup F] {μ : Measure E} [μ.IsAddHaarMeasure]
    {f : E → F} (hf : ContinuousOn f {0}ᶜ) {s : ℝ} (hs : s < Module.finrank ℝ E)
    (h : IsBoundedUnder (· ≤ ·) (𝓝[≠] 0) fun x ↦ ‖x‖ ^ s * ‖f x‖) : LocallyIntegrable f μ := by
  cases subsingleton_or_nontrivial E with
  | inl hE => exact (continuous_of_const fun x y ↦ congrArg f (hE.elim x y)).locallyIntegrable
  | inr hE =>
    intro x
    by_cases hx : x = 0
    · subst x
      obtain ⟨C, hC⟩ := h
      rw [eventually_map] at hC
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 hC
      have hm := hf.aestronglyMeasurable (μ := μ) (measurableSet_singleton 0).compl
      rw [restrict_compl_singleton] at hm
      refine ⟨ball 0 r, ball_mem_nhds _ hr, integrableOn_ball_of_norm_le_rpow
        (C := C) (Module.finrank_pos (R := ℝ) (M := E)) hs ?_ hm⟩
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae (μ.ae_ne 0)]
        with y hy hy0
      rw [Real.rpow_neg (norm_nonneg y), ← div_eq_mul_inv,
        le_div_iff₀' (Real.rpow_pos_of_pos (norm_pos_iff.2 hy0) s)]
      exact hball ⟨hy, hy0⟩
    · simpa only [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hx)] using
        hf.locallyIntegrableOn (μ := μ) (measurableSet_singleton 0).compl x hx

open Filter in
/-- **Local integrability of homogeneous functions.** A function continuous away from the origin of
a space of dimension `d` and homogeneous of degree `s > -d` is locally integrable. -/
theorem _root_.ContinuousOn.locallyIntegrable_of_smul_eq_rpow_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F}
    {s : ℝ} (hfc : ContinuousOn f {0}ᶜ) (hs : -(Module.finrank ℝ E : ℝ) < s)
    (hf : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ s • f x) : LocallyIntegrable f μ := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : E) 1).exists_bound_of_continuousOn
    (hfc.mono fun x hx ↦ ne_zero_of_mem_unit_sphere ⟨x, hx⟩)
  refine hfc.locallyIntegrable_of_isBoundedUnder_norm_rpow_mul_norm (s := -s) (by linarith)
    ⟨C, eventually_map.2 ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ 0)
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h := hf ‖x‖ hx' _ (smul_ne_zero (inv_ne_zero hx'.ne') hx)
  rw [smul_inv_smul₀ hx'.ne'] at h
  rw [h, norm_smul, Real.norm_of_nonneg (by positivity), ← mul_assoc, ← Real.rpow_add hx',
    neg_add_cancel, Real.rpow_zero, one_mul]
  exact hC (‖x‖⁻¹ • x) (by simp [norm_smul, hx'.ne'])

/-- If `f` is continuous away from the origin of a space of dimension `d` and homogeneous of degree
`s`, then `‖x‖ ^ m f` is locally integrable as soon as `s + m > -d`. -/
theorem _root_.ContinuousOn.locallyIntegrable_norm_pow_smul_of_smul_eq_rpow_smul {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → F}
    {s : ℝ} {m : ℕ} (hfc : ContinuousOn f {0}ᶜ) (hs : -(Module.finrank ℝ E : ℝ) < s + m)
    (hf : ∀ r : ℝ, 0 < r → ∀ x ≠ 0, f (r • x) = r ^ s • f x) :
    LocallyIntegrable (fun x ↦ ‖x‖ ^ m • f x) μ := by
  refine ContinuousOn.locallyIntegrable_of_smul_eq_rpow_smul (s := s + m)
    (ContinuousOn.smul (by fun_prop) hfc) hs fun r hr x hx ↦ ?_
  rw [hf r hr x hx, norm_smul, Real.norm_of_nonneg hr.le, smul_smul, smul_smul,
    Real.rpow_add_natCast hr.ne', mul_pow]
  congr 1
  ring

/-- For `s > -dim E` and a continuous compactly supported `ψ`, the cut-off power
`x ↦ ‖x‖ ^ s ψ(x)` is integrable. -/
theorem integrable_norm_rpow_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) {ψ : E → F} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : Integrable (fun x : E ↦ ‖x‖ ^ s • ψ x) mu := by
  have := locallyIntegrable_norm_sub_rpow (mu := mu) hs 0
  simp only [zero_sub, norm_neg] at this
  exact this.integrable_smul_right_of_hasCompactSupport hψ hψc

/-- A continuous compactly supported real function divided by `‖x‖ ^ m` is integrable when the
natural number `m` is less than the dimension. -/
theorem integrable_div_norm_pow {m : ℕ} (hm : m < Module.finrank ℝ E) {g : E → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun x : E ↦ g x / ‖x‖ ^ m) mu := by
  refine (integrable_norm_rpow_smul (mu := mu) (s := -(m : ℝ))
    (neg_lt_neg (by exact_mod_cast hm)) hg hgc).congr (.of_forall fun x ↦ ?_)
  simp [Real.rpow_neg, div_eq_inv_mul]

/-- For a nonnegative continuous compactly supported `g` and a natural number `m` less than the
dimension, the extended integral of `g x / ‖x‖ ^ m` is the Bochner integral. -/
theorem lintegral_ofReal_div_enorm_pow_eq {m : ℕ} (hm : m < Module.finrank ℝ E) {g : E → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hg0 : 0 ≤ g) :
    ∫⁻ x, ENNReal.ofReal (g x) / ‖x‖ₑ ^ m ∂mu = ENNReal.ofReal (∫ x, g x / ‖x‖ ^ m ∂mu) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_div_norm_pow hm hg hgc)
    (.of_forall fun x ↦ div_nonneg (hg0 x) (by positivity))]
  refine lintegral_congr_ae ?_
  filter_upwards [mu.ae_ne 0] with x hx
  rw [ENNReal.ofReal_div_of_pos (by positivity), ← ofReal_norm x,
    ENNReal.ofReal_pow (norm_nonneg x)]

/-- The kernel with pole `x` and exponent `s > -dim E` is integrable on every bounded set. -/
theorem integrableOn_norm_sub_rpow_of_isBounded {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s)
    {Ω : Set E} (hb : Bornology.IsBounded Ω) (x : E) :
    IntegrableOn (fun y : E => ‖x - y‖ ^ s) Ω mu := by
  obtain ⟨R, hΩR⟩ := hb.subset_ball x
  exact (integrableOn_norm_sub_rpow_ball (mu := mu) hs x).mono_set hΩR

/-- The integral of the kernel with pole `x` and exponent `s > -dim E` over a ball centred at `x`
does not depend on the centre and has the same exact value as the radial integral at the
origin. -/
theorem integral_norm_sub_rpow_ball {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) {R : ℝ}
    (hR : 0 ≤ R) (x : E) :
    ∫ y in ball x R, ‖x - y‖ ^ s ∂mu =
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s)) := by
  have hpres := measurePreserving_add_right mu x
  have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
  have hpre : (fun z : E => z + x) ⁻¹' ball x R = ball (0 : E) R := by
    ext z
    simp [mem_ball]
  rw [← hpres.setIntegral_preimage_emb hemb, hpre]
  have hfun : (fun z : E => ‖x - (z + x)‖ ^ s) = fun z => ‖z‖ ^ s := by
    funext z
    simp [norm_neg]
  rw [hfun, integral_norm_rpow_ball hs hR]

/-- In dimension `d ≥ 2`, the integral of `‖x - y‖⁻¹` over the ball of radius `R` centred at `x`
is `d * μ.real (ball 0 1) * (R ^ (d - 1) / (d - 1))`. -/
theorem integral_norm_sub_inv_ball (hd : 1 < Module.finrank ℝ E) {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ∫ y in ball x R, ‖x - y‖⁻¹ ∂mu =
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
        (R ^ (Module.finrank ℝ E - 1) / ((Module.finrank ℝ E : ℝ) - 1)) := by
  have hs : -(Module.finrank ℝ E : ℝ) < -1 := neg_lt_neg (by exact_mod_cast hd)
  have h := integral_norm_sub_rpow_ball (mu := mu) hs hR x
  simp only [Real.rpow_neg_one, ← sub_eq_add_neg] at h
  rw [h, ← Real.rpow_natCast, Nat.cast_sub hd.le, Nat.cast_one]

open Filter Topology in
/-- **Integral decay at a mild pole.** If `‖f y‖ ≤ C ‖x - y‖ ^ s` almost everywhere on a ball about
`x`, with `1 - dim E < s`, then `∫_{B(x, r)} ‖f‖ = o(r)`: the quotient `r⁻¹ ∫_{B(x, r)} ‖f‖`
tends to `0` as `r → 0⁺`, being at most a multiple of `r ^ (dim E + s - 1)`. This is the smallness
under which a point is removable for weak derivatives (`TauCeti.HasWeakFDerivOn.of_diff_singleton`).
-/
theorem tendsto_inv_mul_setIntegral_norm_ball_of_ae_norm_le_mul_norm_sub_rpow {F : Type*}
    [NormedAddCommGroup F] {f : E → F} {s C ρ : ℝ} (hs : 1 - (Module.finrank ℝ E : ℝ) < s)
    (x : E) (hρ : 0 < ρ) (hle : ∀ᵐ y ∂mu.restrict (ball x ρ), ‖f y‖ ≤ C * ‖x - y‖ ^ s) :
    Tendsto (fun r ↦ r⁻¹ * ∫ y in ball x r, ‖f y‖ ∂mu) (𝓝[>] 0) (𝓝 0) := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hs' : -d < s := by linarith
  have hds : 0 < d + s := by linarith
  set K : ℝ := C * (d * mu.real (ball (0 : E) 1) / (d + s))
  have hbound : ∀ r ∈ Ioc (0 : ℝ) ρ,
      r⁻¹ * ∫ y in ball x r, ‖f y‖ ∂mu ≤ K * r ^ (d + s - 1) := by
    rintro r ⟨hr0, hrρ⟩
    -- Compare with `∫_{B(x, r)} C ‖x - y‖ ^ s = C d |B(0, 1)| r ^ (d + s) / (d + s)`.
    have hint := integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg (f y))
      ((integrableOn_norm_sub_rpow_ball (mu := mu) hs' x (R := r)).const_mul C)
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrρ) hle)
    rw [integral_const_mul, integral_norm_sub_rpow_ball hs' hr0.le] at hint
    calc r⁻¹ * ∫ y in ball x r, ‖f y‖ ∂mu
        ≤ r⁻¹ * (C * (d * mu.real (ball (0 : E) 1) * (r ^ (d + s) / (d + s)))) := by gcongr
      _ = K * r ^ (d + s - 1) := by
          rw [Real.rpow_sub_one hr0.ne']
          simp only [K]
          field_simp
  have hlim : Tendsto (fun r : ℝ => K * r ^ (d + s - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun r : ℝ => K * r ^ (d + s - 1) :=
      continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith))
    simpa [Real.zero_rpow (by linarith : d + s - 1 ≠ 0)] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (inv_nonneg.2 (le_of_lt hr)) (integral_nonneg fun _ => norm_nonneg _)
  · filter_upwards [Ioc_mem_nhdsGT hρ] with r hr using hbound r hr

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Where `‖κ t‖ ≤ A` and `s ≤ 0`, the integrand `‖x - t‖ ^ s * ‖κ t‖` is at most `A` times the
kernel cut off to the unit ball about `x`, plus `‖κ t‖`. -/
private theorem norm_sub_rpow_mul_norm_le_indicator_add {F : Type*} [NormedAddCommGroup F]
    {κ : E → F} {A s : ℝ} (hs₀ : s ≤ 0) (x t : E) (hκ : ‖κ t‖ ≤ A) :
    ‖x - t‖ ^ s * ‖κ t‖ ≤ A * (ball x 1).indicator (fun y ↦ ‖x - y‖ ^ s) t + ‖κ t‖ := by
  by_cases ht : t ∈ ball x 1
  · rw [indicator_of_mem ht]
    nlinarith [Real.rpow_nonneg (norm_nonneg (x - t)) s, norm_nonneg (κ t)]
  · rw [indicator_of_notMem ht, mul_zero, zero_add]
    rw [mem_ball, dist_eq_norm, not_lt, norm_sub_rev] at ht
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos ht hs₀)

/-- **The potential of a bounded integrable function against a singular power.** If `κ` is
integrable and bounded by `A` almost everywhere, and `-dim E < s ≤ 0`, then for every pole `x` the
function `t ↦ ‖x - t‖ ^ s * ‖κ t‖` is integrable, with integral at most
`A * (d * μ.real (ball 0 1) / (d + s)) + ∫ ‖κ‖` in dimension `d`. The bound does not depend on
the pole. -/
theorem integrable_norm_sub_rpow_mul_norm_and_integral_le {F : Type*} [NormedAddCommGroup F]
    {κ : E → F} (hκ : Integrable κ mu) {A : ℝ} (hA : ∀ᵐ t ∂mu, ‖κ t‖ ≤ A) {s : ℝ}
    (hs₀ : s ≤ 0) (hs : -(Module.finrank ℝ E : ℝ) < s) (x : E) :
    Integrable (fun t ↦ ‖x - t‖ ^ s * ‖κ t‖) mu ∧
      ∫ t, ‖x - t‖ ^ s * ‖κ t‖ ∂mu ≤
        A * ((Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) /
          ((Module.finrank ℝ E : ℝ) + s)) + ∫ t, ‖κ t‖ ∂mu := by
  have hind : Integrable ((ball x 1).indicator fun y ↦ ‖x - y‖ ^ s) mu :=
    (integrableOn_norm_sub_rpow_ball hs x).integrable_indicator measurableSet_ball
  have hdom : Integrable
      (fun t ↦ A * (ball x 1).indicator (fun y ↦ ‖x - y‖ ^ s) t + ‖κ t‖) mu :=
    (hind.const_mul A).add hκ.norm
  have hle : ∀ᵐ t ∂mu, ‖x - t‖ ^ s * ‖κ t‖ ≤
      A * (ball x 1).indicator (fun y ↦ ‖x - y‖ ^ s) t + ‖κ t‖ :=
    hA.mono fun t ht ↦ norm_sub_rpow_mul_norm_le_indicator_add hs₀ x t ht
  have hint : Integrable (fun t ↦ ‖x - t‖ ^ s * ‖κ t‖) mu :=
    hdom.mono' ((by fun_prop : Measurable fun t : E ↦ ‖x - t‖ ^ s).aestronglyMeasurable.mul
      hκ.aestronglyMeasurable.norm) (hle.mono fun t ht ↦ by
        rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨hint, (integral_mono_ae hint hdom hle).trans_eq ?_⟩
  rw [integral_add (hind.const_mul A) hκ.norm, integral_const_mul,
    integral_indicator measurableSet_ball, integral_norm_sub_rpow_ball hs zero_le_one x,
    Real.one_rpow]
  ring

/-- Every real power of the distance to `x` is integrable on the open annulus `a < ‖x - y‖ < b`
with inner radius `a > 0` for a measure finite on compact sets in a proper seminormed group. -/
theorem integrableOn_annulus_norm_sub_rpow {E : Type*} [SeminormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {mu : Measure E} [IsFiniteMeasureOnCompacts mu]
    (s : ℝ) (x : E) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun y : E => ‖x - y‖ ^ s) (ball x b \ closedBall x a) mu := by
  have hcont : ContinuousOn (fun y : E => ‖x - y‖ ^ s) (closedBall x b \ ball x a) := by
    refine (by fun_prop : Continuous fun y : E => ‖x - y‖).continuousOn.rpow_const
      fun y hy => Or.inl ?_
    have hy : a ≤ ‖x - y‖ := by simpa [dist_eq_norm, norm_sub_rev] using hy.2
    exact (ha.trans_le hy).ne'
  exact (hcont.integrableOn_compact' ((isCompact_closedBall x b).diff isOpen_ball)
    (measurableSet_closedBall.diff measurableSet_ball)).mono_set
    (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)

/-- The integral of the critical kernel `x ↦ ‖x‖ ^ (-dim E)` over the open annulus
`a < ‖x‖ < b` is logarithmic in the ratio of the radii:
`∫ x in ball 0 b \ closedBall 0 a, ‖x‖ ^ (-d) ∂μ = d * μ.real (ball 0 1) * log (b / a)`. -/
theorem integral_annulus_norm_rpow_neg_finrank {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in ball (0 : E) b \ closedBall 0 a, ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) ∂mu =
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) * Real.log (b / a) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hempty : ball (0 : E) b \ closedBall 0 a = ∅ := by
      ext x
      simp [Subsingleton.elim x 0, ha.le]
    simp [hempty, Module.finrank_zero_of_subsingleton]
  let d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  let f : ℝ → ℝ := (Ioo a b).indicator fun r => r ^ (-(d : ℝ))
  have hconv : ∫ x in ball (0 : E) b \ closedBall 0 a, ‖x‖ ^ (-(d : ℝ)) ∂mu =
      ∫ x : E, f ‖x‖ ∂mu := by
    rw [← integral_indicator (measurableSet_ball.diff measurableSet_closedBall)]
    congr 1
    funext x
    simp [f, Set.indicator, mem_closedBall, not_le, and_comm]
  have heq : EqOn (fun r : ℝ => r ^ (d - 1) • f r) ((Ioo a b).indicator fun r => r⁻¹)
      (Ioi 0) := by
    intro r hr
    by_cases h : r ∈ Ioo a b
    · have hexp : (d : ℝ) - 1 + -(d : ℝ) = -1 := by ring
      simp only [f, indicator_of_mem h, smul_eq_mul]
      rw [← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_add hr, hexp,
        Real.rpow_neg_one]
    · simp [f, h]
  have hradial : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r = Real.log (b / a) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi ha.le)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha (ha.trans_le hab)]
  rw [hconv, integral_fun_norm_addHaar mu f, hradial, nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- The integral of the critical kernel with pole `x` over the open annulus
`a < ‖x - y‖ < b` around `x` does not depend on the centre:
`∫ y in ball x b \ closedBall x a, ‖x - y‖ ^ (-d) ∂μ = d * μ.real (ball 0 1) * log (b / a)`. -/
theorem integral_annulus_norm_sub_rpow_neg_finrank (x : E) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    ∫ y in ball x b \ closedBall x a, ‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ)) ∂mu =
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) * Real.log (b / a) := by
  have hpres := measurePreserving_add_right mu x
  have hemb := (MeasurableEquiv.addRight x : E ≃ᵐ E).measurableEmbedding
  have hpre : (fun z : E => z + x) ⁻¹' (ball x b \ closedBall x a) =
      ball (0 : E) b \ closedBall 0 a := by
    ext z
    simp [mem_ball, mem_closedBall]
  rw [← hpres.setIntegral_preimage_emb hemb, hpre]
  have hfun : (fun z : E => ‖x - (z + x)‖ ^ (-(Module.finrank ℝ E : ℝ))) =
      fun z => ‖z‖ ^ (-(Module.finrank ℝ E : ℝ)) := by
    funext z
    simp [norm_neg]
  rw [hfun, integral_annulus_norm_rpow_neg_finrank ha hab]

/-- The lower integral of the critical kernel `y ↦ ‖x - y‖ ^ (-dim E)` over a subset `A` of the
annulus `a < ‖x - y‖ ≤ b`, `a > 0`, is at most
`ENNReal.ofReal (d * μ.real (ball 0 1) * log (b / a))`. For `a ≤ b` the real number inside is
nonnegative; for `b < a` the annulus is empty and the integral is `0`. The set `A` need not be
measurable. -/
theorem setLIntegral_enorm_sub_rpow_neg_finrank_le_of_subset_annulus {A : Set E} {x : E} {a b : ℝ}
    (ha : 0 < a) (hA : A ⊆ closedBall x b \ closedBall x a) :
    ∫⁻ y in A, ‖x - y‖ₑ ^ (-(Module.finrank ℝ E : ℝ)) ∂mu ≤
      ENNReal.ofReal (Module.finrank ℝ E * mu.real (ball (0 : E) 1) * Real.log (b / a)) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have hy₀' := hA hy₀
  simp only [mem_sdiff, mem_closedBall, not_le] at hy₀'
  have : Nontrivial E := ⟨y₀, x, dist_pos.1 (ha.trans hy₀'.2)⟩
  calc
    _ ≤ ∫⁻ y in closedBall x b \ closedBall x a, ‖x - y‖ₑ ^ (-(Module.finrank ℝ E : ℝ)) ∂mu :=
        lintegral_mono_set hA
    _ = ∫⁻ y in ball x b \ closedBall x a, ‖x - y‖ₑ ^ (-(Module.finrank ℝ E : ℝ)) ∂mu := by
        rw [Measure.restrict_congr_set
          ((mu.addHaar_closedBall_ae_eq_ball x b).diff Filter.EventuallyEqSet.rfl)]
    _ = ∫⁻ y in ball x b \ closedBall x a,
          ENNReal.ofReal (‖x - y‖ ^ (-(Module.finrank ℝ E : ℝ))) ∂mu := by
        refine setLIntegral_congr_fun (measurableSet_ball.diff measurableSet_closedBall)
          fun y hy => ?_
        have hy' : 0 < ‖x - y‖ := ha.trans (by simpa [dist_eq_norm, norm_sub_rev] using hy.2)
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy']
    _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_annulus_norm_sub_rpow _ x ha b)
          (ae_of_all _ fun y => by positivity),
          integral_annulus_norm_sub_rpow_neg_finrank x ha (hy₀'.2.le.trans hy₀'.1)]

/-- The integral of `‖x - x₀‖ ^ 2` over the ball of radius `R` about `x₀` in dimension `n` is
`n / (n + 2) * R ^ 2` times the measure of the ball. -/
theorem integral_norm_sub_sq_ball {R : ℝ} (x₀ : E) :
    ∫ x in ball x₀ R, ‖x - x₀‖ ^ 2 ∂mu =
      Module.finrank ℝ E / (Module.finrank ℝ E + 2) * R ^ 2 * mu.real (ball x₀ R) := by
  rcases le_or_gt R 0 with hR | hR
  · simp [Metric.ball_eq_empty.2 hR]
  have h := integral_norm_sub_rpow_ball (mu := mu) (s := 2) (by linarith) hR.le x₀
  simp_rw [norm_sub_rev x₀, Real.rpow_two] at h
  have hball : mu.real (ball x₀ R) = R ^ Module.finrank ℝ E * mu.real (ball (0 : E) 1) := by
    exact mu.addHaar_real_ball_of_pos x₀ hR
  rw [h, hball, Real.rpow_add hR, Real.rpow_two, Real.rpow_natCast]
  field_simp

/-- If `x` lies in `closedBall z R`, then the integral over `ball z R` of the kernel with pole
`x` is bounded by the exact integral on `ball 0 (2R)`. -/
theorem integral_norm_sub_rpow_one_sub_finrank_le {R : ℝ} (x : E) {z : E}
    (hx : x ∈ closedBall z R) :
    ∫ y in ball z R, ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂mu ≤
      (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) * (2 * R) := by
  have hxR : dist x z ≤ R := mem_closedBall.mp hx
  have hR : 0 ≤ R := dist_nonneg.trans hxR
  have hsub : ball z R ⊆ ball x (2 * R) := by
    intro y hy
    rw [mem_ball] at hy ⊢
    calc
      dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ < R + R := by rw [dist_comm] at hxR; exact add_lt_add_of_lt_of_le hy hxR
      _ = 2 * R := by ring
  have htwoR : 0 ≤ 2 * R := by positivity
  have hintegrable :
      IntegrableOn (fun y : E => ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)))
        (ball x (2 * R)) mu :=
    integrableOn_norm_sub_rpow_ball (by linarith) x
  calc
    ∫ y in ball z R, ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂mu ≤
        ∫ y in ball x (2 * R), ‖x - y‖ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂mu := by
      apply setIntegral_mono_set hintegrable
      · exact ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _
      · exact hsub.eventuallySubset
    _ = (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) * (2 * R) :=
      by rw [integral_norm_sub_rpow_ball (by linarith) htwoR, add_sub_cancel, Real.rpow_one,
        div_one]

/-- The lower integral of the kernel with pole `x` and exponent `s > -dim E` over the closed
ball of radius `R` about `x`. Unlike its Bochner counterpart `TauCeti.integral_norm_sub_rpow_ball`,
the kernel takes the value `∞` at the pole when `s < 0`; this does not change the integral, since
the pole is a null set. -/
theorem setLIntegral_closedBall_enorm_sub_rpow {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s)
    {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ∫⁻ y in closedBall x R, ‖x - y‖ₑ ^ s ∂mu =
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
        (R ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s))) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- In dimension zero the exponent is positive, so the kernel vanishes identically.
    have hs0 : 0 < s := by simpa [Module.finrank_zero_of_subsingleton] using hs
    have h0 : (fun y : E => ‖x - y‖ₑ ^ s) = 0 := funext fun y => by
      rw [Subsingleton.elim (x - y) 0, eNorm_zero, ENNReal.zero_rpow_of_pos hs0, Pi.zero_apply]
    simp [h0, lintegral_zero_fun, Module.finrank_zero_of_subsingleton]
  rw [mu.restrict_closedBall_eq_restrict_ball x R, ← integral_norm_sub_rpow_ball hs hR x,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_sub_rpow_ball hs x)
      (ae_of_all _ fun y => Real.rpow_nonneg (norm_nonneg _) _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (μ := mu) x))]
    with y hy
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hy (h ▸ rfl))
  rw [← ENNReal.ofReal_rpow_of_pos hxy, ofReal_norm]

/-- On a bounded set `Ω` with `x ∈ closure Ω`, the lower integral over `Ω` of `y ↦ ‖x - y‖ₑ ^ s`
with `s > -dim E` is at most its exact integral over `closedBall x (diam Ω)`, namely
`n μ(B(0, 1)) (diam Ω) ^ (n + s) / (n + s)`. -/
theorem setLIntegral_enorm_sub_rpow_le_of_mem_closure {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) {Ω : Set E} {x : E}
    (hb : Bornology.IsBounded Ω) (hx : x ∈ closure Ω) :
    ∫⁻ y in Ω, ‖x - y‖ₑ ^ s ∂mu ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * mu.real (ball 0 1) *
        (diam Ω ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s))) := by
  calc
    _ ≤ ∫⁻ y in closedBall x (diam Ω), ‖x - y‖ₑ ^ s ∂mu :=
      lintegral_mono_set fun _ hy => mem_closedBall.2
        ((dist_le_diam_of_mem hb.closure (subset_closure hy) hx).trans_eq (diam_closure Ω))
    _ = _ := setLIntegral_closedBall_enorm_sub_rpow hs diam_nonneg x

/-- Bochner integral form of `TauCeti.setLIntegral_enorm_sub_rpow_le_of_mem_closure`. -/
theorem setIntegral_norm_sub_rpow_le_of_mem_closure {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) {Ω : Set E} {x : E}
    (hb : Bornology.IsBounded Ω) (hx : x ∈ closure Ω) :
    ∫ y in Ω, ‖x - y‖ ^ s ∂mu ≤
      (Module.finrank ℝ E : ℝ) * mu.real (ball 0 1) *
        (diam Ω ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s)) := by
  have hpos : 0 < (Module.finrank ℝ E : ℝ) + s := by linarith
  have hrhs : 0 ≤ (Module.finrank ℝ E : ℝ) * mu.real (ball (0 : E) 1) *
      (diam Ω ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg)
      (div_nonneg (Real.rpow_nonneg diam_nonneg _) hpos.le)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_sub_rpow_of_isBounded hs hb x)
      (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  exact (lintegral_mono fun y => by
    rw [← ofReal_norm]; exact ENNReal.ofReal_rpow_le (norm_nonneg _)).trans
    (setLIntegral_enorm_sub_rpow_le_of_mem_closure hs hb hx)

/-- On a nontrivial space, if `s ≤ -dim E` and `x ∈ interior Ω`, the lower integral of
`y ↦ ‖x - y‖ₑ ^ s` over `Ω` is infinite. -/
theorem setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior [Nontrivial E] {s : ℝ}
    (hs : s ≤ -(Module.finrank ℝ E : ℝ)) {Ω : Set E} {x : E} (hx : x ∈ interior Ω) :
    ∫⁻ y in Ω, ‖x - y‖ₑ ^ s ∂mu = ⊤ := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  by_contra hne
  have hball_ne : ∫⁻ y in ball x r, ENNReal.ofReal (‖x - y‖ ^ s) ∂mu ≠ ⊤ :=
    ne_top_of_le_ne_top hne
      ((lintegral_mono fun y => by
        rw [← ofReal_norm]; exact ENNReal.ofReal_rpow_le (norm_nonneg _)).trans
        (lintegral_mono_set hball))
  have hint : IntegrableOn (fun y : E => ‖x - y‖ ^ s) (ball x r) mu :=
    (lintegral_ofReal_ne_top_iff_integrable
      (by fun_prop : Measurable fun y : E => ‖x - y‖ ^ s).aestronglyMeasurable
      (ae_of_all _ fun _ => Real.rpow_nonneg (norm_nonneg _) _)).1 hball_ne
  exact (((integrableOn_norm_sub_rpow_ball_iff_integrableOn_norm_rpow_ball x).trans
    (integrableOn_norm_rpow_ball_iff hr)).1 hint).not_ge hs

/-- **Divergence against a nonintegrable power of the distance.** If `s ≤ -dim E` is nonzero and
`g` is lower semicontinuous at `x` with `g x ≠ 0`, then `∫ ‖x - y‖ ^ s * g y dy = ∞`. In dimension
zero this is `0 ^ s * g x = ∞`, which needs `s ≠ 0`. -/
theorem _root_.LowerSemicontinuousAt.lintegral_enorm_sub_rpow_mul_eq_top {g : E → ℝ≥0∞} {x : E}
    (hg : LowerSemicontinuousAt g x) (h0 : g x ≠ 0) {s : ℝ} (hs0 : s ≠ 0)
    (hs : s ≤ -(Module.finrank ℝ E : ℝ)) : ∫⁻ y, ‖x - y‖ₑ ^ s * g y ∂mu = ∞ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hs' : s < 0 := (hs.trans (by simp)).lt_of_ne hs0
    have h (y : E) : ‖x - y‖ₑ ^ s * g y = ∞ := by
      simp [Subsingleton.elim y x, ENNReal.zero_rpow_of_neg hs', ENNReal.top_mul h0]
    simp [h, ENNReal.top_mul, NeZero.ne mu]
  exact hg.lintegral_mul_eq_top h0 fun S hS ↦
    setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior hs (mem_interior_iff_mem_nhds.2 hS)

/-- **Divergence against a nonintegrable inverse power of the norm.** If `m ≥ 1` is at least the
dimension and `g` is lower semicontinuous at the origin with `g 0 ≠ 0`, then
`∫ g x / ‖x‖ ^ m = ∞`. This is the case `x = 0`, `s = -m` of
`LowerSemicontinuousAt.lintegral_enorm_sub_rpow_mul_eq_top`. -/
theorem _root_.LowerSemicontinuousAt.lintegral_div_enorm_pow_eq_top {g : E → ℝ≥0∞}
    (hg : LowerSemicontinuousAt g 0) (h0 : g 0 ≠ 0) {m : ℕ} (hm0 : m ≠ 0)
    (hm : Module.finrank ℝ E ≤ m) : ∫⁻ x, g x / ‖x‖ₑ ^ m ∂mu = ∞ := by
  have hs : -(m : ℝ) ≤ -(Module.finrank ℝ E : ℝ) := neg_le_neg (by exact_mod_cast hm)
  simpa [ENNReal.rpow_neg, div_eq_mul_inv, mul_comm] using
    hg.lintegral_enorm_sub_rpow_mul_eq_top (mu := mu) h0 (by simpa using hm0) hs

/-- If `-dim E < s`, the average of `y ↦ ‖x - y‖ₑ ^ s` over a ball about `x` is finite. -/
theorem setLAverage_ball_enorm_sub_rpow_lt_top {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s)
    (x : E) (r : ℝ) : ⨍⁻ y in ball x r, ‖x - y‖ₑ ^ s ∂mu < ⊤ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [ball_eq_empty.2 hr]
  refine setLAverage_lt_top (ne_top_of_le_ne_top ?_ (lintegral_mono_set ball_subset_closedBall))
  rw [setLIntegral_closedBall_enorm_sub_rpow hs hr.le x]
  exact ENNReal.ofReal_ne_top

/-- On a nontrivial space, if `s ≤ -dim E`, the average of `y ↦ ‖x - y‖ₑ ^ s` over a ball of
positive radius about `x` is infinite. -/
theorem setLAverage_ball_enorm_sub_rpow_eq_top [Nontrivial E] {s : ℝ}
    (hs : s ≤ -(Module.finrank ℝ E : ℝ)) (x : E) {r : ℝ} (hr : 0 < r) :
    ⨍⁻ y in ball x r, ‖x - y‖ₑ ^ s ∂mu = ⊤ := by
  rw [setLAverage_eq, setLIntegral_enorm_sub_rpow_eq_top_of_mem_interior hs
    (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr),
    ENNReal.top_div_of_ne_top measure_ball_lt_top.ne]

omit [FiniteDimensional ℝ E] [mu.IsAddHaarMeasure] in
/-- The case `2ρ ≤ ‖x - y‖` of `TauCeti.setLAverage_ball_enorm_sub_rpow_le`: the ball `B(y, ρ)`
stays away from the pole `x`. -/
private theorem setLAverage_ball_enorm_sub_rpow_le_of_le_norm {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) (hs0 : s ≤ 0) {x y : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hxy : 2 * ρ ≤ ‖x - y‖) :
    ⨍⁻ z in ball y ρ, ‖x - z‖ₑ ^ s ∂mu ≤
      ENNReal.ofReal (Module.finrank ℝ E * 4 ^ Module.finrank ℝ E / (Module.finrank ℝ E + s) *
        (‖x - y‖ + 2 * ρ) ^ s) := by
  set d := Module.finrank ℝ E
  set D : ℝ := (d : ℝ)
  have ht : 0 < D + s := by linarith
  set L := ‖x - y‖ + 2 * ρ
  have hL : 0 < L := by positivity
  -- Far from the pole the kernel is at most `(L / 4) ^ s = 4 ^ (-s) L ^ s`.
  have hpt : ∀ z ∈ ball y ρ, ‖x - z‖ₑ ^ s ≤ ENNReal.ofReal ((L / 4) ^ s) := fun z hz => by
    rw [← ENNReal.ofReal_rpow_of_pos (by positivity), ← ofReal_norm]
    exact ENNReal.rpow_le_rpow_of_nonpos (ENNReal.ofReal_le_ofReal
      (by linarith [norm_sub_le_norm_sub_add_norm_sub x z y, mem_ball_iff_norm.1 hz])) hs0
  refine ((laverage_le_essSup _).trans (essSup_le_of_ae_le _
    ((ae_restrict_mem measurableSet_ball).mono hpt))).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_eq_mul_inv, Real.mul_rpow hL.le (by norm_num), Real.inv_rpow (by norm_num),
    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL.le _)
  calc (4 : ℝ) ^ (-s) ≤ 4 ^ D := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = 4 ^ d := Real.rpow_natCast 4 d
    _ ≤ D * 4 ^ d / (D + s) := by
      rw [le_div_iff₀ ht]
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) d]

/-- The real inequality closing the case `‖x - y‖ < 2ρ` of
`TauCeti.setLAverage_ball_enorm_sub_rpow_le`: for `-d < s ≤ 0` and `0 < L ≤ 4ρ`,
`d / (d + s) · (3ρ) ^ (d + s) / ρ ^ d ≤ d 4ᵈ / (d + s) · L ^ s`. -/
private theorem div_mul_rpow_three_mul_div_le {s ρ L : ℝ} {d : ℕ} (hs0 : s ≤ 0)
    (ht : 0 < (d : ℝ) + s) (hρ : 0 < ρ) (hL : 0 < L) (hL4 : L ≤ 4 * ρ) :
    (d : ℝ) / (d + s) * ((3 * ρ) ^ ((d : ℝ) + s) / ρ ^ d) ≤
      d * 4 ^ d / (d + s) * L ^ s := by
  have hpow : (3 * ρ) ^ ((d : ℝ) + s) / ρ ^ d = 3 ^ ((d : ℝ) + s) * ρ ^ s := by
    rw [Real.mul_rpow (by norm_num) hρ.le, mul_div_assoc, ← Real.rpow_natCast,
      ← Real.rpow_sub hρ, add_sub_cancel_left]
  have h44 : (4 : ℝ) ^ d * (4 * ρ) ^ s = 4 ^ ((d : ℝ) + s) * ρ ^ s := by
    rw [Real.mul_rpow (by norm_num) hρ.le, ← mul_assoc, ← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num)]
  have h34 : (3 : ℝ) ^ ((d : ℝ) + s) ≤ 4 ^ ((d : ℝ) + s) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) ht.le
  rw [hpow]
  calc (d : ℝ) / (d + s) * (3 ^ ((d : ℝ) + s) * ρ ^ s)
      ≤ d / (d + s) * (4 ^ ((d : ℝ) + s) * ρ ^ s) := by
        gcongr
    _ = d * 4 ^ d / (d + s) * (4 * ρ) ^ s := by
        rw [← h44]
        ring
    _ ≤ d * 4 ^ d / (d + s) * L ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL hL4 hs0)
          (div_nonneg (by positivity) ht.le)

/-- The case `‖x - y‖ < 2ρ` of `TauCeti.setLAverage_ball_enorm_sub_rpow_le`: the ball `B(y, ρ)`
lies in `closedBall x (3ρ)`. -/
private theorem setLAverage_ball_enorm_sub_rpow_le_of_norm_lt {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) (hs0 : s ≤ 0) {x y : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hxy : ‖x - y‖ < 2 * ρ) :
    ⨍⁻ z in ball y ρ, ‖x - z‖ₑ ^ s ∂mu ≤
      ENNReal.ofReal (Module.finrank ℝ E * 4 ^ Module.finrank ℝ E / (Module.finrank ℝ E + s) *
        (‖x - y‖ + 2 * ρ) ^ s) := by
  set d := Module.finrank ℝ E
  set D : ℝ := (d : ℝ)
  have ht : 0 < D + s := by linarith
  have hsub : ball y ρ ⊆ closedBall x (3 * ρ) := fun z hz => by
    rw [mem_closedBall_iff_norm']
    linarith [norm_sub_le_norm_sub_add_norm_sub x y z, mem_ball_iff_norm'.1 hz]
  have hint := (lintegral_mono_set (μ := mu) (f := fun z => ‖x - z‖ₑ ^ s) hsub).trans_eq
    (setLIntegral_closedBall_enorm_sub_rpow hs (by positivity) x)
  have hm : 0 < mu.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos mu 0 one_pos).ne' measure_ball_lt_top.ne
  have hvol : mu (ball y ρ) = ENNReal.ofReal (ρ ^ d * mu.real (ball (0 : E) 1)) := by
    rw [Measure.addHaar_ball_of_pos mu y hρ, ENNReal.ofReal_mul (by positivity), measureReal_def,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [setLAverage_eq, hvol]
  refine (ENNReal.div_le_div_right hint _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlhs : D * mu.real (ball (0 : E) 1) * ((3 * ρ) ^ (D + s) / (D + s)) /
      (ρ ^ d * mu.real (ball (0 : E) 1)) = D / (D + s) * ((3 * ρ) ^ (D + s) / ρ ^ d) := by
    field_simp
  rw [hlhs]
  exact div_mul_rpow_three_mul_div_le hs0 ht hρ (by positivity) (by linarith)

omit [FiniteDimensional ℝ E] in
/-- For `-d < s ≤ 0`, where `d = dim E`, the average of the kernel `z ↦ ‖x - z‖ₑ ^ s` over the
ball `B(y, ρ)` is at most `d 4ᵈ / (d + s) · (‖x - y‖ + 2ρ) ^ s`, for every position of the pole
`x`. -/
theorem setLAverage_ball_enorm_sub_rpow_le {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s)
    (hs0 : s ≤ 0) (x y : E) (ρ : ℝ) :
    ⨍⁻ z in ball y ρ, ‖x - z‖ₑ ^ s ∂mu ≤
      ENNReal.ofReal (Module.finrank ℝ E * 4 ^ Module.finrank ℝ E / (Module.finrank ℝ E + s) *
        (‖x - y‖ + 2 * ρ) ^ s) := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by exact_mod_cast neg_lt_zero.1 (hs.trans_le hs0))
  rcases le_or_gt ρ 0 with hρ | hρ
  · simp [ball_eq_empty.2 hρ]
  rcases le_or_gt (2 * ρ) ‖x - y‖ with hxy | hxy
  · exact setLAverage_ball_enorm_sub_rpow_le_of_le_norm hs hs0 hρ hxy
  · exact setLAverage_ball_enorm_sub_rpow_le_of_norm_lt hs hs0 hρ hxy

/-- On a bounded set `Ω` containing `x`, the Riesz kernel `‖x - y‖ ^ (1 - n)` has integral over
`Ω` at most `n μ(B(0, 1)) diam Ω`, since `Ω` lies in the closed ball of radius `diam Ω` about
`x`. -/
theorem lintegral_enorm_sub_rpow_le_of_mem {Ω : Set E} {x : E}
    (hb : Bornology.IsBounded Ω) (hx : x ∈ Ω) :
    ∫⁻ y in Ω, ‖x - y‖ₑ ^ (1 - (Module.finrank ℝ E : ℝ)) ∂mu ≤
      ENNReal.ofReal (Module.finrank ℝ E * mu.real (ball 0 1) * diam Ω) := by
  simpa only [add_sub_cancel, Real.rpow_one, div_one] using
    setLIntegral_enorm_sub_rpow_le_of_mem_closure
      (s := 1 - (Module.finrank ℝ E : ℝ)) (by linarith) hb (subset_closure hx)

/-- **Averaging the potential of a measure.** Let `ν` be an s-finite measure and suppose that
every point of `A` lies within distance `D` of every point of `P`. For `s > -dim E`, the potential
`p ↦ ∫ x in A, ‖x - p‖ ^ s dν` of `ν` restricted to `A` has integral over `P` at most
`n μ(B(0, 1)) D ^ (n + s) / (n + s)` times `ν A`. For `s = -k` with `k < n`, the kernel
`‖x - p‖ ^ (-k)` is, up to a constant, the `k`-th power of the local Lipschitz constant at `x` of a
radial projection from `p` (`TauCeti.lipschitzOnWith_frontierRadialProjection_ball`), so this
averages that power over the centre. -/
theorem lintegral_setLIntegral_enorm_sub_rpow_le {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) (ν : Measure E) [SFinite ν] {A P : Set E} {D : ℝ}
    (hAP : ∀ x ∈ A, P ⊆ closedBall x D) :
    ∫⁻ p in P, ∫⁻ x in A, ‖x - p‖ₑ ^ s ∂ν ∂mu ≤
      ENNReal.ofReal ((Module.finrank ℝ E : ℝ) * mu.real (ball 0 1) *
        (D ^ ((Module.finrank ℝ E : ℝ) + s) / ((Module.finrank ℝ E : ℝ) + s))) * ν A := by
  rw [lintegral_lintegral_swap (by fun_prop), ← setLIntegral_const]
  refine setLIntegral_mono measurable_const fun x hx ↦ ?_
  rcases lt_or_ge D 0 with hD | hD
  · simp [subset_empty_iff.1 ((hAP x hx).trans (closedBall_eq_empty.2 hD).subset)]
  · exact (lintegral_mono_set (hAP x hx)).trans_eq (setLIntegral_closedBall_enorm_sub_rpow hs hD x)

section Inverse

open scoped ENNReal Topology

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `‖‖x‖ ^ s‖ ^ r = ‖x‖ ^ (s r)`: the `r`-th power of the norm of a norm power. -/
private theorem norm_norm_rpow_rpow (s r : ℝ) :
    (fun x : E => ‖‖x‖ ^ s‖ ^ r) = fun x => ‖x‖ ^ (s * r) := by
  funext x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), ← Real.rpow_mul (norm_nonneg x)]

/-- On a bounded set, `‖x‖ ^ s` is `Lʳ` for every finite exponent `r` with `-dim E < s r`. -/
theorem _root_.Bornology.IsBounded.memLp_norm_rpow_restrict {K : Set E}
    (hK : Bornology.IsBounded K) {s : ℝ} {r : ℝ≥0∞} (hr : r ≠ ∞)
    (hs : -(Module.finrank ℝ E : ℝ) < s * r.toReal) :
    MemLp (fun x : E => ‖x‖ ^ s) r (mu.restrict K) := by
  have hm : Measurable fun x : E => ‖x‖ ^ s := by fun_prop
  rcases eq_or_ne r 0 with rfl | hr0
  · exact memLp_zero_iff.2 ⟨hm.aestronglyMeasurable,
      (measure_mono (Set.subset_univ _)).trans_lt (by simpa using hK.measure_lt_top)⟩
  obtain ⟨R, hR⟩ := hK.subset_ball 0
  refine MemLp.mono_measure (Measure.restrict_mono hR le_rfl) ?_
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hr0 hr, norm_norm_rpow_rpow]
  exact integrableOn_norm_rpow_ball hs

/-- **`Lᵖ` membership of a norm power.** On a nontrivial space, for `p < ∞` and a bounded
neighbourhood `U` of the origin, `x ↦ ‖x‖ ^ s` is `Lᵖ` on `U` exactly when `-dim E < s p`. -/
theorem _root_.Bornology.IsBounded.memLp_norm_rpow_restrict_iff [Nontrivial E] {U : Set E}
    (hb : Bornology.IsBounded U) (hU : U ∈ 𝓝 (0 : E)) {p : ℝ≥0∞} (hp : p ≠ ∞) {s : ℝ} :
    MemLp (fun x : E => ‖x‖ ^ s) p (mu.restrict U) ↔
      -(Module.finrank ℝ E : ℝ) < s * p.toReal := by
  refine ⟨fun h => ?_, hb.memLp_norm_rpow_restrict hp⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [ENNReal.toReal_zero, mul_zero, neg_lt_zero]
    exact_mod_cast Module.finrank_pos
  obtain ⟨r, hr, hrU⟩ := nhds_basis_ball.mem_iff.1 hU
  have h' := h.mono_measure (Measure.restrict_mono hrU le_rfl)
  rw [← integrable_norm_rpow_iff (measurable_norm.pow_const s).aestronglyMeasurable hp0 hp,
    norm_norm_rpow_rpow] at h'
  exact (integrableOn_norm_rpow_ball_iff hr).1 h'

/-- On a bounded set `K`, a function dominated almost everywhere on `K` by `C ‖x - y‖ ^ s`, a
power of the distance to a pole `x`, is `Lʳ` on `K` for every finite exponent `r` with
`-dim E < s r`. -/
theorem _root_.Bornology.IsBounded.memLp_of_ae_norm_le_mul_norm_sub_rpow {F : Type*}
    [NormedAddCommGroup F] {K : Set E} (hK : Bornology.IsBounded K) {f : E → F} {s C : ℝ}
    {r : ℝ≥0∞} (hr : r ≠ ∞) (hs : -(Module.finrank ℝ E : ℝ) < s * r.toReal) (x : E)
    (hf : AEStronglyMeasurable f (mu.restrict K))
    (hle : ∀ᵐ y ∂mu.restrict K, ‖f y‖ ≤ C * ‖x - y‖ ^ s) :
    MemLp f r (mu.restrict K) := by
  have hm : Measurable fun y : E => C * ‖x - y‖ ^ s := by fun_prop
  refine MemLp.of_le ?_ hf (hle.mono fun y hy => hy.trans (Real.le_norm_self _))
  rcases eq_or_ne r 0 with rfl | hr0
  · exact memLp_zero_iff.2 ⟨hm.aestronglyMeasurable,
      (measure_mono (Set.subset_univ _)).trans_lt (by simpa using hK.measure_lt_top)⟩
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hr0 hr]
  refine ((integrableOn_norm_sub_rpow_of_isBounded (mu := mu) hs hK x).const_mul
    (|C| ^ r.toReal)).congr (Filter.Eventually.of_forall fun y => ?_)
  have hy : 0 ≤ ‖x - y‖ ^ s := Real.rpow_nonneg (norm_nonneg _) _
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy, Real.mul_rpow (abs_nonneg C) hy,
    ← Real.rpow_mul (norm_nonneg (x - y))]

/-- On a bounded set, a function dominated by `C ‖x‖ ^ s` is `Lʳ` for every finite exponent `r`
with `-dim E < s r`. -/
theorem _root_.Bornology.IsBounded.memLp_of_norm_le_mul_norm_rpow {F : Type*}
    [NormedAddCommGroup F] {K : Set E} (hK : Bornology.IsBounded K) {f : E → F} {s C : ℝ}
    {r : ℝ≥0∞} (hr : r ≠ ∞) (hs : -(Module.finrank ℝ E : ℝ) < s * r.toReal)
    (hf : AEStronglyMeasurable f (mu.restrict K)) (hle : ∀ x, ‖f x‖ ≤ C * ‖x‖ ^ s) :
    MemLp f r (mu.restrict K) :=
  hK.memLp_of_ae_norm_le_mul_norm_sub_rpow hr hs 0 hf <|
    Filter.Eventually.of_forall fun y => by simpa using hle y

/-- On a bounded set, `‖x‖⁻¹` is `Lʳ` for every exponent `r < dim E`. -/
theorem _root_.Bornology.IsBounded.memLp_norm_inv_restrict {K : Set E}
    (hK : Bornology.IsBounded K) {r : ℝ≥0∞}
    (hr : r < Module.finrank ℝ E) : MemLp (fun x : E => ‖x‖⁻¹) r (mu.restrict K) := by
  have hrtop : r ≠ ∞ := (hr.trans_le le_top).ne
  have hlt : r.toReal < Module.finrank ℝ E := by
    simpa using (ENNReal.toReal_lt_toReal hrtop (by simp)).2 hr
  simpa only [Real.rpow_neg_one] using
    hK.memLp_norm_rpow_restrict (mu := mu) (s := -1) hrtop (by linarith)

/-- On a nontrivial space, `‖x‖⁻¹` is not `Lʳ` on a closed ball of positive radius about the
origin when `dim E ≤ r`. -/
theorem not_memLp_norm_inv_closedBall [Nontrivial E] {ε : ℝ} (hε : 0 < ε) {r : ℝ≥0∞}
    (hr : Module.finrank ℝ E ≤ r) :
    ¬ MemLp (fun x : E => ‖x‖⁻¹) r (mu.restrict (closedBall 0 ε)) := by
  intro h
  have : IsFiniteMeasure (mu.restrict (closedBall (0 : E) ε)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have h2 := h.mono_exponent hr
  -- `‖x‖⁻¹ = ‖x‖ ^ (-1)`, and `-1 * dim E > -dim E` fails.
  simp only [← Real.rpow_neg_one] at h2
  exact lt_irrefl _ (((isBounded_closedBall.memLp_norm_rpow_restrict_iff
    (closedBall_mem_nhds 0 hε) (by simp)).1 h2).trans_eq (by simp))

/-- A power singularity `‖x‖ ^ (-b)` with `b q ≥ dim E` is not in `L^q` near the origin: if
`‖χ‖ = 1` near `0`, the function `‖x‖ ^ (-b) χ(x)` is not in `L^q`. -/
theorem not_memLp_norm_rpow_neg_smul [Nontrivial E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {b : ℝ} {q : ℝ≥0∞} (hbq : Module.finrank ℝ E ≤ b * q.toReal) {χ : E → F}
    (hχ : ∀ᶠ x in 𝓝 0, ‖χ x‖ = 1) :
    ¬ MemLp (fun x : E ↦ ‖x‖ ^ (-b) • χ x) q mu := by
  intro hmem
  have hd : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.2 Module.finrank_pos
  -- `q = ∞` would force `dim E ≤ 0`.
  have hq : q ≠ ∞ := by
    rintro rfl
    rw [ENNReal.toReal_top, mul_zero] at hbq
    linarith
  obtain ⟨r, hr, hχr⟩ := Metric.eventually_nhds_iff_ball.1 hχ
  -- On the ball where `χ = 1`, `‖f x‖ = ‖x‖ ^ (-b)`, which is `L^q` there only if
  -- `-dim E < -b q`.
  have h := (isBounded_ball.memLp_norm_rpow_restrict_iff (ball_mem_nhds (0 : E) hr) hq
    (mu := mu) (s := -b)).1 <| (hmem.norm.restrict (ball 0 r)).ae_eq <|
      (ae_restrict_mem measurableSet_ball).mono fun x hx ↦ by
        rw [norm_smul, hχr x hx, mul_one, Real.norm_of_nonneg
          (Real.rpow_nonneg (norm_nonneg x) _)]
  linarith

end Inverse

end TauCeti

namespace Complex

open MeasureTheory

/-- For a complex point `e` and an exponent `s > -1`, the kernel `x ↦ |x - e| ^ s` on the real line
has finite lower integral over every closed interval. For `s ≤ 0` it is at most `|x - Re e| ^ s`,
whose pole is integrable; for `s ≥ 0` it is bounded on the interval. -/
theorem setLIntegral_closedBall_enorm_ofReal_sub_rpow_lt_top (e : ℂ) {s : ℝ} (hs : -1 < s)
    (c R : ℝ) : ∫⁻ x in Metric.closedBall c R, ‖(x : ℂ) - e‖ₑ ^ s < ⊤ := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Metric.closedBall_eq_empty.mpr hR]
  rcases le_total s 0 with hs0 | hs0
  · calc ∫⁻ x in Metric.closedBall c R, ‖(x : ℂ) - e‖ₑ ^ s
        ≤ ∫⁻ x in Metric.closedBall e.re (R + |c - e.re|), ‖e.re - x‖ₑ ^ s := by
          refine (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow_of_nonpos ?_ hs0).trans
            (lintegral_mono_set fun x hx ↦ ?_)
          · rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, abs_sub_comm]
            exact ENNReal.ofReal_le_ofReal (by simpa using abs_re_le_norm ((x : ℂ) - e))
          · rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
            linarith [abs_sub_le x c e.re]
      _ < ⊤ := by
          rw [TauCeti.setLIntegral_closedBall_enorm_sub_rpow (by simpa using hs) (by positivity)]
          exact ENNReal.ofReal_lt_top
  · calc ∫⁻ x in Metric.closedBall c R, ‖(x : ℂ) - e‖ₑ ^ s
        ≤ ∫⁻ _ in Metric.closedBall c R, ENNReal.ofReal (|c| + R + ‖e‖) ^ s := by
          refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x hx ↦ ?_)
          refine ENNReal.rpow_le_rpow ?_ hs0
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Metric.mem_closedBall, Real.dist_eq] at hx
          calc ‖(x : ℂ) - e‖ ≤ ‖(x : ℂ)‖ + ‖e‖ := norm_sub_le _ _
            _ ≤ |c| + R + ‖e‖ := by
              rw [norm_real, Real.norm_eq_abs]
              linarith [abs_sub_abs_le_abs_sub x c]
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top (ENNReal.rpow_ne_top_of_nonneg hs0 ENNReal.ofReal_ne_top).lt_top
            measure_closedBall_lt_top

end Complex

namespace MeasureTheory.Measure

open MeasureTheory Metric

/-- The quadratic radial profile `(1 - ‖x‖²) / 2` integrates over the unit ball to
the ball measure divided by dimension plus two. -/
theorem integral_one_sub_norm_sq_div_two_unitBall {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure] :
    (∫ y in ball (0 : A) 1, (1 - ‖y‖ ^ 2) / 2 ∂μ) =
      μ.real (ball 0 1) / (Module.finrank ℝ A + 2) := by
  let d : ℝ := Module.finrank ℝ A
  have hd : 0 < d + 2 := by dsimp [d]; positivity
  have hint : IntegrableOn (fun y : A ↦ ‖y‖ ^ 2) (ball 0 1) μ := by
    refine (?_ : IntegrableOn (fun y : A ↦ ‖y‖ ^ (2 : ℕ)) (closedBall 0 1) μ).mono_set
      ball_subset_closedBall
    exact (continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hp : (∫ y in ball (0 : A) 1, ‖y‖ ^ (2 : ℕ) ∂μ) =
      d * μ.real (ball 0 1) / (d + 2) := by
    have hdim : 0 ≤ d := by dsimp [d]; positivity
    have hpow := TauCeti.integral_norm_rpow_ball (mu := μ) (s := 2)
      (by exact (neg_nonpos.2 hdim).trans_lt (by norm_num)) (R := 1) zero_le_one
    simpa only [Real.rpow_two, Real.one_rpow, one_mul, one_div, div_eq_mul_inv] using hpow
  simp_rw [div_eq_mul_inv]
  rw [integral_mul_const, integral_sub (integrableOn_const measure_ball_lt_top.ne) hint,
    integral_const, hp]
  simp only [smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
  -- Identify the dimension cast with `d` for the scalar simplification.
  change ((μ (ball 0 1)).toReal -
    d * (μ (ball 0 1)).toReal / (d + 2)) * 2⁻¹ =
    (μ (ball 0 1)).toReal * (d + 2)⁻¹
  field_simp
  ring

end MeasureTheory.Measure

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal

/-- A nonzero multiple of an inverse power has its tail in `Lp`, `p ≠ ∞`, precisely when
its decay order times the exponent exceeds the real dimension two. -/
theorem memLp_div_pow_compl_closedBall_iff {a : ℂ} (ha : a ≠ 0) {R : ℝ} (hR : 0 < R)
    (m : ℕ) {p : ℝ≥0∞} (hp_top : p ≠ ∞) :
    MemLp (fun z : ℂ => a/z^m) p (volume.restrict (closedBall 0 R)ᶜ) ↔
      2 < (m : ℝ)*p.toReal := by
  have hscale : MemLp (fun z : ℂ => a/z^m) p (volume.restrict (closedBall 0 R)ᶜ) ↔
      MemLp (fun z : ℂ => (z^m)⁻¹) p (volume.restrict (closedBall 0 R)ᶜ) := by
    constructor
    · intro h
      have hi := h.const_mul a⁻¹
      simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ ha, one_mul] using hi
    · intro h
      simpa only [div_eq_mul_inv] using h.const_mul a
  have heq : (fun z : ℂ => ‖(z^m)⁻¹‖) = fun z => ‖z‖ ^ (-(m : ℝ)) := by
    funext z
    rw [norm_inv, norm_pow, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
  rw [hscale, ← memLp_norm_iff (by fun_prop), heq,
    memLp_norm_rpow_compl_closedBall_iff hR hp_top, Complex.finrank_real_complex,
    Nat.cast_ofNat, neg_mul, neg_lt_neg_iff]

/-- The translate of `memLp_div_pow_compl_closedBall_iff` to an arbitrary centre `c`. -/
theorem memLp_div_sub_pow_compl_closedBall_iff {a : ℂ} (ha : a ≠ 0) (c : ℂ) {R : ℝ}
    (hR : 0 < R) (m : ℕ) {p : ℝ≥0∞} (hp_top : p ≠ ∞) :
    MemLp (fun z : ℂ => a/(z - c)^m) p (volume.restrict (closedBall c R)ᶜ) ↔
      2 < (m : ℝ)*p.toReal := by
  have hpres := (measurePreserving_add_right (volume : Measure ℂ) c).restrict_preimage
    (measurableSet_closedBall (x := c) (ε := R)).compl
  have hpre : (fun z : ℂ => z + c) ⁻¹' (closedBall c R)ᶜ = (closedBall 0 R)ᶜ := by
    ext z
    simp [mem_closedBall, dist_eq_norm]
  rw [hpre] at hpres
  rw [← hpres.map_eq, (measurableEmbedding_addRight c).memLp_map_measure_iff]
  simpa [Function.comp_def] using memLp_div_pow_compl_closedBall_iff ha hR m hp_top

end TauCeti

namespace TauCeti

open MeasureTheory
open scoped ENNReal

/-- On a nontrivial finite-dimensional real normed space with an additive Haar measure, the
identity map does not belong to global `Lᵖ` for any nonzero exponent `p`. -/
theorem not_memLp_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {p : ℝ≥0∞} (hp : p ≠ 0) :
    ¬ MemLp (id : E → E) p mu := by
  intro h
  rcases eq_or_ne p ∞ with rfl | hptop
  · have htop : eLpNormEssSup (id : E → E) mu < ⊤ := by
      simpa [eLpNorm_exponent_top h.aestronglyMeasurable] using h.eLpNorm_lt_top
    obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 htop
    obtain ⟨x, hx⟩ := exists_norm_eq E (by positivity : (0 : ℝ) ≤ (C : ℝ) + 1)
    have hU : IsOpen {y : E | (C : ℝ) < ‖y‖} := isOpen_lt continuous_const continuous_norm
    have hUne : {y : E | (C : ℝ) < ‖y‖}.Nonempty := ⟨x, by simp [hx]⟩
    have hnull : mu {y : E | (C : ℝ) < ‖y‖} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hC] with y hy
      exact not_lt.2 (NNReal.coe_le_coe.2 hy)
    exact (hU.measure_pos mu hUne).ne' hnull
  · exact mu.not_integrable_norm_sub_rpow p.toReal 0 <| by
      simpa using (integrable_norm_rpow_iff h.aestronglyMeasurable hp hptop).2 h

end TauCeti
