/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.EnergyDistance.Basic
public import TauCeti.Analysis.PositiveDefinite.Kernel.HSIC.Basic

import TauCeti.Analysis.PositiveDefinite.Kernel.EnergyDistance.Separation
import TauCeti.Analysis.PositiveDefinite.Kernel.MMD.Sections
import TauCeti.MeasureTheory.Function.L1Space.AddBound
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Distance covariance

For independent pairs `(X, Y)`, `(X', Y')`, `(X'', Y'')` with law `ρ`, the squared distance
covariance of `ρ` is

  `dCov²(ρ) = E ‖X - X'‖ ‖Y - Y'‖ + E ‖X - X'‖ E ‖Y - Y'‖ - 2 E ‖X - X'‖ ‖Y - Y''‖`.

Let `ρ` be a probability measure on the product of two second-countable real inner product spaces
such that `‖X‖` and `‖Y‖` are integrable. If `‖X‖ ‖Y‖` is integrable as well, in particular if `ρ`
has finite second moments, then `dCov²(ρ)` is four times the Hilbert–Schmidt independence criterion
of the distance-induced kernels `k₀(x, x') = (‖x‖ + ‖x'‖ - ‖x - x'‖) / 2`: after double centring the
distance is `-2` times the kernel `k₀`. With or without this extra condition, `dCov²(ρ) = 0` exactly
when `ρ` is the product of its marginals.

The second statement rests on the fact that the product kernel `k₀ ⊗ k₀` separates finite measures
that have the same marginals, with finite first moments. This follows from two applications of the
separation property of the energy distance: first to the first marginals weighted by a section
`k₀(y, ·)` of the second kernel, then to the second marginals of the restrictions to the sets
`s × F`.

## Main definitions

* `TauCeti.distanceCovarianceSq ρ`: the squared distance covariance of a measure `ρ` on `E × F`,
  written with iterated integrals.

## Main results

* `TauCeti.distanceCovarianceSq_map_swap`, `TauCeti.distanceCovarianceSq_prod`: the squared distance
  covariance is symmetric in the two coordinates, and it is `0` for a product of probability
  measures.
* `TauCeti.integrable_kolmogorovFeature_kronecker_distanceKernel`: the feature map of the product of
  two distance-induced kernels is integrable for a measure with finite first moments.
* `TauCeti.distanceCovarianceSq_eq_four_mul_hsic`: the squared distance covariance is four times the
  HSIC of the distance-induced kernels, when `‖X‖`, `‖Y‖` and `‖X‖ ‖Y‖` are integrable.
* `TauCeti.kernelMeanEmbedding_kronecker_distanceKernel_inj`: finite measures with the same
  marginals, which have finite first moments, are determined by the mean embedding of the product
  of the distance-induced kernels.
* `TauCeti.hsic_distanceKernel_eq_zero_iff`, `TauCeti.distanceCovarianceSq_eq_zero_iff`: for a
  probability measure with finite first moments, the HSIC of the distance-induced kernels and the
  squared distance covariance vanish exactly for the product of the marginals.
* `TauCeti.distanceCovarianceSq_nonneg`: the squared distance covariance of a probability measure
  on the product of two such spaces is nonnegative.
* `TauCeti.indepFun_iff_distanceCovarianceSq_eq_zero`: the form for random variables.

## References

* G. J. Székely, M. L. Rizzo, N. K. Bakirov, *Measuring and testing dependence by correlation of
  distances*, Ann. Statist. 35 (2007), 2769–2794.
* D. Sejdinovic, B. Sriperumbudur, A. Gretton, K. Fukumizu, *Equivalence of distance-based and
  RKHS-based statistics in hypothesis testing*, Ann. Statist. 41 (2013), 2263–2291.
* The separation argument, and the comparison with HSIC by double centring, are adapted from
  B. Braams, `lean-CKSD` (<https://github.com/bjbraams/lean-CKSD>), files
  `CKSD/Geometry/Kernels/DistanceProductSeparation.lean` and
  `CKSD/Geometry/Kernels/DistanceCovarianceCentering.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped Kronecker

namespace TauCeti

section Centering

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {a b : Z → ℝ} {p q : Z → Z → ℝ}

/-- The integral of the product of the double centrings of two kernels `p` and `q`, expanded:
`E p(Z, Z') q(Z, Z') + E p(Z, Z') E q(Z, Z') - 2 E [E[p(Z, Z') | Z] E[q(Z, Z') | Z]]`. -/
private def centredProd (ρ : Measure Z) (p q : Z → Z → ℝ) : ℝ :=
  ∫ w, ∫ z, p w z * q w z ∂ρ ∂ρ + (∫ w, ∫ z, p w z ∂ρ ∂ρ) * (∫ w, ∫ z, q w z ∂ρ ∂ρ) -
    2 * ∫ w, (∫ z, p w z ∂ρ) * (∫ z, q w z ∂ρ) ∂ρ

private theorem centredProd_comm (ρ : Measure Z) (p q : Z → Z → ℝ) :
    centredProd ρ p q = centredProd ρ q p := by
  simp only [centredProd, mul_comm]

private theorem centredProd_div_two (ρ : Measure Z) (p q : Z → Z → ℝ) :
    centredProd ρ (fun w z ↦ p w z / 2) (fun w z ↦ q w z / 2) = centredProd ρ p q / 4 := by
  simp only [centredProd, div_mul_div_comm, integral_div]
  ring

/-- The product of two kernels dominated by `a(w) + a(z)` and `b(w) + b(z)` is integrable. -/
private theorem integrable_mul_of_le [IsFiniteMeasure ρ] (ha : Integrable a ρ)
    (hb : Integrable b ρ) (hab : Integrable (fun z ↦ a z * b z) ρ)
    (hp : AEStronglyMeasurable (uncurry p) (ρ.prod ρ))
    (hq : AEStronglyMeasurable (uncurry q) (ρ.prod ρ)) (hpa : ∀ w z, |p w z| ≤ a w + a z)
    (hqb : ∀ w z, |q w z| ≤ b w + b z) :
    Integrable (fun t : Z × Z ↦ p t.1 t.2 * q t.1 t.2) (ρ.prod ρ) := by
  have hdom : Integrable (fun t : Z × Z ↦ (a t.1 + a t.2) * (b t.1 + b t.2)) (ρ.prod ρ) := by
    refine (((hab.comp_fst ρ).add (hab.comp_snd ρ)).add ((ha.mul_prod hb).add
      (hb.mul_prod ha))).congr (.of_forall fun t ↦ ?_)
    simp only [Pi.add_apply]
    ring
  refine hdom.mono' (hp.mul hq) (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hpa _ _) (hqb _ _) (abs_nonneg _) ((abs_nonneg _).trans (hpa _ _))

/-- The product of the means of two kernels dominated by `a(w) + a(z)` and `b(w) + b(z)` is
integrable. -/
private theorem integrable_integral_mul_integral_of_le [IsFiniteMeasure ρ] (ha : Integrable a ρ)
    (hb : Integrable b ρ) (hab : Integrable (fun z ↦ a z * b z) ρ)
    (hp : AEStronglyMeasurable (uncurry p) (ρ.prod ρ))
    (hq : AEStronglyMeasurable (uncurry q) (ρ.prod ρ)) (hpa : ∀ w z, |p w z| ≤ a w + a z)
    (hqb : ∀ w z, |q w z| ≤ b w + b z) :
    Integrable (fun w ↦ (∫ z, p w z ∂ρ) * ∫ z, q w z ∂ρ) ρ := by
  have hbd {c : Z → ℝ} {r : Z → Z → ℝ} (hc : Integrable c ρ) (hr : ∀ w z, |r w z| ≤ c w + c z)
      (w : Z) : |∫ z, r w z ∂ρ| ≤ ρ.real univ * c w + ∫ z, c z ∂ρ :=
    calc |∫ z, r w z ∂ρ| ≤ ∫ z, (c w + c z) ∂ρ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (by exact (integrable_const (c w)).add hc)
            (.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (hr w z))
      _ = ρ.real univ * c w + ∫ z, c z ∂ρ := by simp [integral_add (integrable_const (c w)) hc]
  have hdom : Integrable (fun w ↦ (ρ.real univ * a w + ∫ z, a z ∂ρ) *
      (ρ.real univ * b w + ∫ z, b z ∂ρ)) ρ := by
    refine (((hab.const_mul (ρ.real univ * ρ.real univ)).add
      (ha.const_mul (ρ.real univ * ∫ z, b z ∂ρ))).add
        (hb.const_mul (ρ.real univ * ∫ z, a z ∂ρ))).add
      (integrable_const ((∫ z, a z ∂ρ) * ∫ z, b z ∂ρ)) |>.congr (.of_forall fun w ↦ ?_)
    simp only [Pi.add_apply]
    ring
  have hpi := ha.prod_of_norm_le_add ha hp (.of_forall fun t ↦ hpa t.1 t.2)
  have hqi := hb.prod_of_norm_le_add hb hq (.of_forall fun t ↦ hqb t.1 t.2)
  refine hdom.mono' (hpi.integral_prod_left.1.mul hqi.integral_prod_left.1)
    (.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hbd ha hpa w) (hbd hb hqb w) (abs_nonneg _)
    ((abs_nonneg _).trans (hbd ha hpa w))

/-- Replacing the kernel `p(w, z)` by `a(w) + a(z) - p(w, z)` changes the sign of the double
centring. -/
private theorem centredProd_add_sub [IsProbabilityMeasure ρ] (ha : Integrable a ρ)
    (hb : Integrable b ρ) (hab : Integrable (fun z ↦ a z * b z) ρ)
    (hp : AEStronglyMeasurable (uncurry p) (ρ.prod ρ))
    (hq : AEStronglyMeasurable (uncurry q) (ρ.prod ρ)) (hpa : ∀ w z, |p w z| ≤ a w + a z)
    (hqb : ∀ w z, |q w z| ≤ b w + b z) (hsymm : ∀ w z, q w z = q z w) :
    centredProd ρ (fun w z ↦ a w + a z - p w z) q = -centredProd ρ p q := by
  have ha0 (z : Z) : 0 ≤ a z := by linarith [(abs_nonneg _).trans (hpa z z)]
  have hpi := ha.prod_of_norm_le_add ha hp (.of_forall fun t ↦ hpa t.1 t.2)
  have hqi := hb.prod_of_norm_le_add hb hq (.of_forall fun t ↦ hqb t.1 t.2)
  have hpq := integrable_mul_of_le ha hb hab hp hq hpa hqb
  have haq : Integrable (fun t : Z × Z ↦ a t.1 * q t.1 t.2) (ρ.prod ρ) :=
    integrable_mul_of_le (p := fun w _ ↦ a w) ha hb hab ha.1.comp_fst hq
      (fun w z ↦ by rw [abs_of_nonneg (ha0 w)]; linarith [ha0 z]) hqb
  have haq' : Integrable (fun t : Z × Z ↦ a t.2 * q t.1 t.2) (ρ.prod ρ) :=
    haq.swap.congr (.of_forall fun t ↦ by simp [hsymm t.2])
  have hswap : ∫ t, a t.2 * q t.1 t.2 ∂ρ.prod ρ = ∫ t, a t.1 * q t.1 t.2 ∂ρ.prod ρ := by
    rw [← integral_prod_swap]
    simp only [Prod.fst_swap, Prod.snd_swap, hsymm]
  have hP : Integrable (fun w ↦ ∫ z, p w z ∂ρ) ρ := hpi.integral_prod_left
  have hQ : Integrable (fun w ↦ ∫ z, q w z ∂ρ) ρ := hqi.integral_prod_left
  have haQ : Integrable (fun w ↦ a w * ∫ z, q w z ∂ρ) ρ := by
    simpa only [integral_const_mul] using haq.integral_prod_left
  have hPQ := integrable_integral_mul_integral_of_le ha hb hab hp hq hpa hqb
  have hP' : ∀ᵐ w ∂ρ, ∫ z, (a w + a z - p w z) ∂ρ = a w + ∫ z, a z ∂ρ - ∫ z, p w z ∂ρ := by
    filter_upwards [hpi.prod_right_ae] with w hw
    calc ∫ z, (a w + a z - p w z) ∂ρ = ∫ z, (a w + a z) ∂ρ - ∫ z, p w z ∂ρ :=
          integral_sub ((integrable_const (a w)).add ha) hw
      _ = a w + ∫ z, a z ∂ρ - ∫ z, p w z ∂ρ := by simp [integral_add (integrable_const (a w)) ha]
  have hdouble : ∫ w, ∫ z, (a w + a z - p w z) * q w z ∂ρ ∂ρ =
      2 * ∫ w, a w * ∫ z, q w z ∂ρ ∂ρ - ∫ w, ∫ z, p w z * q w z ∂ρ ∂ρ := by
    have hsum : Integrable (fun t : Z × Z ↦ a t.1 * q t.1 t.2 + a t.2 * q t.1 t.2 -
        p t.1 t.2 * q t.1 t.2) (ρ.prod ρ) := (haq.add haq').sub hpq
    have hprod := integral_prod _ hsum
    rw [integral_sub (by exact haq.add haq') hpq, integral_add haq haq', hswap,
      integral_prod _ haq, integral_prod _ hpq] at hprod
    simp only [integral_const_mul] at hprod
    simp only [sub_mul, add_mul, ← hprod]
    ring
  have hmean : ∫ w, ∫ z, (a w + a z - p w z) ∂ρ ∂ρ =
      2 * ∫ z, a z ∂ρ - ∫ w, ∫ z, p w z ∂ρ ∂ρ := by
    rw [integral_congr_ae hP', integral_sub (by exact ha.add (integrable_const _)) hP,
      integral_add ha (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have hcross : ∫ w, (∫ z, (a w + a z - p w z) ∂ρ) * ∫ z, q w z ∂ρ ∂ρ =
      ∫ w, a w * ∫ z, q w z ∂ρ ∂ρ + (∫ z, a z ∂ρ) * ∫ w, ∫ z, q w z ∂ρ ∂ρ -
        ∫ w, (∫ z, p w z ∂ρ) * ∫ z, q w z ∂ρ ∂ρ := by
    rw [← integral_const_mul, ← integral_add haQ (hQ.const_mul _),
      ← integral_sub (by exact haQ.add (hQ.const_mul _)) hPQ]
    refine integral_congr_ae (hP'.mono fun w hw ↦ ?_)
    simp only [hw]
    ring
  rw [centredProd, centredProd, hdouble, hmean, hcross]
  ring

/-- The double centring of two kernels in the first and in the second coordinate, in terms of the
marginals. -/
private theorem centredProd_fst_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ρ : Measure (X × Y)} [SFinite ρ] {k : X → X → ℝ} {l : Y → Y → ℝ}
    (hk : AEStronglyMeasurable (uncurry k) (ρ.fst.prod ρ.fst))
    (hl : AEStronglyMeasurable (uncurry l) (ρ.snd.prod ρ.snd)) :
    centredProd ρ (fun w z ↦ k w.1 z.1) (fun w z ↦ l w.2 z.2) =
      ∫ z, ∫ z', k z.1 z'.1 * l z.2 z'.2 ∂ρ ∂ρ +
        (∫ x, ∫ x', k x x' ∂ρ.fst ∂ρ.fst) * (∫ y, ∫ y', l y y' ∂ρ.snd ∂ρ.snd) -
      2 * ∫ z, (∫ x', k z.1 x' ∂ρ.fst) * (∫ y', l z.2 y' ∂ρ.snd) ∂ρ := by
  have h₁ : ∀ᵐ w ∂ρ, ∫ x', k w.1 x' ∂ρ.fst = ∫ z, k w.1 z.1 ∂ρ :=
    (ae_of_ae_map measurable_fst.aemeasurable hk.prodMk_left).mono fun _ h ↦
      integral_map measurable_fst.aemeasurable h
  have h₂ : ∀ᵐ w ∂ρ, ∫ y', l w.2 y' ∂ρ.snd = ∫ z, l w.2 z.2 ∂ρ :=
    (ae_of_ae_map measurable_snd.aemeasurable hl.prodMk_left).mono fun _ h ↦
      integral_map measurable_snd.aemeasurable h
  have h₁' : ∫ x, ∫ x', k x x' ∂ρ.fst ∂ρ.fst = ∫ w, ∫ z, k w.1 z.1 ∂ρ ∂ρ :=
    (integral_map measurable_fst.aemeasurable hk.integral_prod_right').trans (integral_congr_ae h₁)
  have h₂' : ∫ y, ∫ y', l y y' ∂ρ.snd ∂ρ.snd = ∫ w, ∫ z, l w.2 z.2 ∂ρ ∂ρ :=
    (integral_map measurable_snd.aemeasurable hl.integral_prod_right').trans (integral_congr_ae h₂)
  have h₃ : ∫ z, (∫ x', k z.1 x' ∂ρ.fst) * (∫ y', l z.2 y' ∂ρ.snd) ∂ρ =
      ∫ w, (∫ z, k w.1 z.1 ∂ρ) * (∫ z, l w.2 z.2 ∂ρ) ∂ρ :=
    integral_congr_ae (Filter.EventuallyEq.mul h₁ h₂)
  rw [centredProd, h₁', h₂', h₃]

end Centering

section Defs

variable {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E] [SeminormedAddCommGroup F]
  [MeasurableSpace F]

/-- The **squared distance covariance** of a measure `ρ` on `E × F`: for independent pairs `(X, Y)`,
`(X', Y')`, `(X'', Y'')` with law `ρ`,
`E ‖X - X'‖ ‖Y - Y'‖ + E ‖X - X'‖ E ‖Y - Y'‖ - 2 E ‖X - X'‖ ‖Y - Y''‖`, written with iterated
integrals. The three expectations are finite for a probability measure `ρ` for which `‖X‖`, `‖Y‖`
and `‖X‖ ‖Y‖` are integrable, for example one with finite second moments. -/
def distanceCovarianceSq (ρ : Measure (E × F)) : ℝ :=
  ∫ z, ∫ z', ‖z.1 - z'.1‖ * ‖z.2 - z'.2‖ ∂ρ ∂ρ +
    (∫ x, ∫ x', ‖x - x'‖ ∂ρ.fst ∂ρ.fst) * (∫ y, ∫ y', ‖y - y'‖ ∂ρ.snd ∂ρ.snd) -
    2 * ∫ z, ∫ x', ∫ y', ‖z.1 - x'‖ * ‖z.2 - y'‖ ∂ρ.snd ∂ρ.fst ∂ρ

/-- The defining formula of the squared distance covariance. -/
theorem distanceCovarianceSq_def (ρ : Measure (E × F)) :
    distanceCovarianceSq ρ =
      ∫ z, ∫ z', ‖z.1 - z'.1‖ * ‖z.2 - z'.2‖ ∂ρ ∂ρ +
        (∫ x, ∫ x', ‖x - x'‖ ∂ρ.fst ∂ρ.fst) * (∫ y, ∫ y', ‖y - y'‖ ∂ρ.snd ∂ρ.snd) -
        2 * ∫ z, ∫ x', ∫ y', ‖z.1 - x'‖ * ‖z.2 - y'‖ ∂ρ.snd ∂ρ.fst ∂ρ :=
  (rfl)

/-- The squared distance covariance is symmetric in the two coordinates. -/
@[simp]
theorem distanceCovarianceSq_map_swap (ρ : Measure (E × F)) :
    distanceCovarianceSq (ρ.map Prod.swap) = distanceCovarianceSq ρ := by
  have hmap (f : F × E → ℝ) : ∫ z, f z ∂ρ.map Prod.swap = ∫ z, f z.swap ∂ρ :=
    integral_map_equiv MeasurableEquiv.prodComm f
  simp only [distanceCovarianceSq_def, Measure.fst_map_swap, Measure.snd_map_swap, hmap,
    Prod.fst_swap, Prod.snd_swap, integral_const_mul, integral_mul_const, mul_comm]

/-- The squared distance covariance vanishes for a product of probability measures. -/
@[simp]
theorem distanceCovarianceSq_prod (μ : Measure E) (ν : Measure F) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] : distanceCovarianceSq (μ.prod ν) = 0 := by
  have hinner (z : E × F) : ∫ z', ‖z.1 - z'.1‖ * ‖z.2 - z'.2‖ ∂μ.prod ν =
      (∫ x', ‖z.1 - x'‖ ∂μ) * ∫ y', ‖z.2 - y'‖ ∂ν :=
    integral_prod_mul (fun x' ↦ ‖z.1 - x'‖) fun y' ↦ ‖z.2 - y'‖
  simp only [distanceCovarianceSq_def, Measure.fst_prod, Measure.snd_prod, hinner,
    integral_const_mul, integral_mul_const]
  rw [integral_prod_mul (fun x ↦ ∫ x', ‖x - x'‖ ∂μ) fun y ↦ ∫ y', ‖y - y'‖ ∂ν]
  ring

end Defs

section Moments

variable {X E : Type*} [MeasurableSpace X] [SeminormedAddCommGroup E] [MeasurableSpace E]

private theorem integrable_norm_fst_iff {σ : Measure (E × X)}
    (hσ : AEStronglyMeasurable id σ.fst) :
    Integrable (fun x ↦ ‖x‖) σ.fst ↔ Integrable (fun z ↦ ‖z.1‖) σ :=
  integrable_map_measure hσ.norm measurable_fst.aemeasurable

private theorem integrable_norm_snd_iff {σ : Measure (X × E)}
    (hσ : AEStronglyMeasurable id σ.snd) :
    Integrable (fun x ↦ ‖x‖) σ.snd ↔ Integrable (fun z ↦ ‖z.2‖) σ :=
  integrable_map_measure hσ.norm measurable_snd.aemeasurable

end Moments

section HSIC

variable {E F : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
  [SeminormedAddCommGroup F] [MeasurableSpace F] {ρ : Measure (E × F)}

private theorem distanceCovarianceSq_eq_centredProd [SFinite ρ]
    (hXm : AEStronglyMeasurable id ρ.fst) (hYm : AEStronglyMeasurable id ρ.snd) :
    distanceCovarianceSq ρ =
      centredProd ρ (fun w z ↦ ‖w.1 - z.1‖) (fun w z ↦ ‖w.2 - z.2‖) := by
  rw [centredProd_fst_snd (k := fun x x' ↦ ‖x - x'‖) (l := fun y y' ↦ ‖y - y'‖)
    (hXm.comp_fst.sub hXm.comp_snd).norm (hYm.comp_fst.sub hYm.comp_snd).norm,
    distanceCovarianceSq_def]
  simp only [integral_const_mul, integral_mul_const]

variable [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]

/-- The canonical feature map of the product of two distance-induced kernels is integrable for a
measure on `E × F` with finite first moments, since its norm is `√(‖x‖ ‖y‖) ≤ ‖x‖ + ‖y‖`. The
identity is assumed almost everywhere strongly measurable for both marginals, which is automatic in
second-countable spaces. -/
theorem integrable_kolmogorovFeature_kronecker_distanceKernel
    (hXm : AEStronglyMeasurable id ρ.fst) (hYm : AEStronglyMeasurable id ρ.snd)
    (hX : Integrable (fun z ↦ ‖z.1‖) ρ) (hY : Integrable (fun z ↦ ‖z.2‖) ρ) :
    Integrable ((posSemidef_distanceKernel (E := E)).kronecker
      (posSemidef_distanceKernel (E := F))).kolmogorovFeature ρ := by
  have hentry (z w : E × F) : Matrix.kroneckerMap (· * ·) distanceKernel distanceKernel z w =
      distanceKernel z.1 w.1 * distanceKernel z.2 w.2 := Matrix.kroneckerMap_apply _ _ _ _ _
  have hcont : Continuous (uncurry (Matrix.kroneckerMap (· * ·)
      (distanceKernel : E → E → ℝ) (distanceKernel : F → F → ℝ))) :=
    ((continuous_distanceKernel.comp (by fun_prop : Continuous
      fun t : (E × F) × E × F ↦ (t.1.1, t.2.1))).mul (continuous_distanceKernel.comp
        (by fun_prop : Continuous fun t : (E × F) × E × F ↦ (t.1.2, t.2.2)))).congr
      fun t ↦ (hentry t.1 t.2).symm
  have hmeas := (Matrix.PosSemidef.continuous_kolmogorovFeature
    ((posSemidef_distanceKernel (E := E)).kronecker (posSemidef_distanceKernel (E := F)))
    hcont).comp_aestronglyMeasurable
      ((hXm.comp_measurable measurable_fst).prodMk (hYm.comp_measurable measurable_snd))
  refine (hX.add hY).mono' hmeas (.of_forall fun z ↦ ?_)
  refine (Matrix.PosSemidef.norm_kolmogorovFeature _ z).trans_le ?_
  rw [hentry, distanceKernel_self, distanceKernel_self, RCLike.re_to_real, Pi.add_apply]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg z.1, norm_nonneg z.2]⟩

/-- **Distance covariance is four times HSIC.** For a probability measure `ρ` on the product of two
real inner product spaces for which `‖X‖`, `‖Y‖` and `‖X‖ ‖Y‖` are integrable, in particular one
with finite second moments, the squared distance covariance is four times the Hilbert–Schmidt
independence criterion of the distance-induced kernels. The measurability assumptions are automatic
in second-countable spaces. -/
theorem distanceCovarianceSq_eq_four_mul_hsic [IsProbabilityMeasure ρ]
    (hXm : AEStronglyMeasurable id ρ.fst) (hYm : AEStronglyMeasurable id ρ.snd)
    (hX : Integrable (fun z ↦ ‖z.1‖) ρ) (hY : Integrable (fun z ↦ ‖z.2‖) ρ)
    (hXY : Integrable (fun z ↦ ‖z.1‖ * ‖z.2‖) ρ) :
    distanceCovarianceSq ρ =
      4 * (posSemidef_distanceKernel (E := E)).hsic (posSemidef_distanceKernel (E := F)) ρ := by
  have hYX : Integrable (fun z : E × F ↦ ‖z.2‖ * ‖z.1‖) ρ := by simpa only [mul_comm] using hXY
  have hX₂ : AEStronglyMeasurable (fun z : E × F ↦ z.1) ρ := hXm.comp_measurable measurable_fst
  have hY₂ : AEStronglyMeasurable (fun z : E × F ↦ z.2) ρ := hYm.comp_measurable measurable_snd
  -- Replace the distance by twice the distance-induced kernel in one coordinate after the other.
  have hfst := centredProd_add_sub (p := fun w z : E × F ↦ ‖w.1 - z.1‖)
    (q := fun w z : E × F ↦ ‖w.2‖ + ‖z.2‖ - ‖w.2 - z.2‖) hX hY hXY
    ((hX₂.comp_fst.sub hX₂.comp_snd).norm)
    ((hY₂.comp_fst.norm.add hY₂.comp_snd.norm).sub (hY₂.comp_fst.sub hY₂.comp_snd).norm)
    (fun w z ↦ (abs_norm _).trans_le (norm_sub_le _ _))
    (fun w z ↦ (abs_of_nonneg (sub_nonneg.2 (norm_sub_le _ _))).trans_le
      (sub_le_self _ (norm_nonneg _)))
    (fun w z ↦ by rw [norm_sub_rev, add_comm])
  have hsnd := centredProd_add_sub (p := fun w z : E × F ↦ ‖w.2 - z.2‖)
    (q := fun w z : E × F ↦ ‖w.1 - z.1‖) hY hX hYX
    ((hY₂.comp_fst.sub hY₂.comp_snd).norm) ((hX₂.comp_fst.sub hX₂.comp_snd).norm)
    (fun w z ↦ (abs_norm _).trans_le (norm_sub_le _ _))
    (fun w z ↦ (abs_norm _).trans_le (norm_sub_le _ _)) (fun w z ↦ norm_sub_rev _ _)
  rw [centredProd_comm, centredProd_comm ρ (fun w z ↦ ‖w.2 - z.2‖),
    ← distanceCovarianceSq_eq_centredProd hXm hYm] at hsnd
  rw [Matrix.PosSemidef.hsic_eq_integral _ _
      (integrable_kolmogorovFeature_kronecker_distanceKernel hXm hYm hX hY)
      (integrable_kolmogorovFeature_kronecker_distanceKernel (by simpa using hXm)
        (by simpa using hYm) (((integrable_norm_fst_iff hXm).2 hX).comp_fst _)
        (((integrable_norm_snd_iff hYm).2 hY).comp_snd _)),
    ← centredProd_fst_snd
      (continuous_distanceKernel.comp_aestronglyMeasurable (hXm.comp_fst.prodMk hXm.comp_snd))
      (continuous_distanceKernel.comp_aestronglyMeasurable (hYm.comp_fst.prodMk hYm.comp_snd))]
  simp only [distanceKernel_def]
  rw [centredProd_div_two, hfst, hsnd]
  ring

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- If `‖X‖` and `‖Y‖` are integrable but `‖X‖ ‖Y‖` is not, only the term `E ‖X - X'‖ E ‖Y - Y'‖`
of the squared distance covariance is not `0` by convention, and it is positive. -/
private theorem distanceCovarianceSq_pos_of_not_integrable [IsFiniteMeasure ρ]
    (hXm : AEStronglyMeasurable id ρ.fst) (hYm : AEStronglyMeasurable id ρ.snd)
    (hX : Integrable (fun z ↦ ‖z.1‖) ρ) (hY : Integrable (fun z ↦ ‖z.2‖) ρ)
    (hXY : ¬Integrable (fun z ↦ ‖z.1‖ * ‖z.2‖) ρ) : 0 < distanceCovarianceSq ρ := by
  have hX' := (integrable_norm_fst_iff hXm).2 hX
  have hY' := (integrable_norm_snd_iff hYm).2 hY
  have hfst : ρ.fst.real univ = ρ.real univ := congrArg ENNReal.toReal Measure.fst_univ
  have hsnd : ρ.snd.real univ = ρ.real univ := congrArg ENNReal.toReal Measure.snd_univ
  have hmass : 0 < ρ.real univ := measureReal_nonneg.lt_of_ne' fun h ↦ hXY <| by
    rw [measureReal_eq_zero_iff, Measure.measure_univ_eq_zero] at h
    rw [h]
    exact integrable_zero_measure
  have hinner (z : E × F) : ∫ z', ‖z.1 - z'.1‖ * ‖z.2 - z'.2‖ ∂ρ = 0 :=
    integral_undef fun h ↦ hXY <| .mul_of_abs_le_const_add
      ((integrable_norm_sub hX' hXm z.1).comp_measurable measurable_fst)
      ((integrable_norm_sub hY' hYm z.2).comp_measurable measurable_snd) h (hX.1.mul hY.1)
      (.of_forall fun z' ↦ (abs_norm _).trans_le (norm_le_norm_add_norm_sub z.1 z'.1))
      (.of_forall fun z' ↦ (abs_norm _).trans_le (norm_le_norm_add_norm_sub z.2 z'.2))
  have habs {r : ℝ} (hr : 0 ≤ r) : |ρ.real univ * r| = ρ.real univ * r :=
    abs_of_nonneg (mul_nonneg hmass.le hr)
  have hcross : ∫ z, (∫ x', ‖z.1 - x'‖ ∂ρ.fst) * (∫ y', ‖z.2 - y'‖ ∂ρ.snd) ∂ρ = 0 := by
    refine integral_undef fun h ↦ hXY <|
      (integrable_const_mul_iff (mul_pos hmass hmass).ne'.isUnit _).1 ?_
    simp only [mul_mul_mul_comm]
    exact .mul_of_abs_le_const_add
      (((lipschitzWith_integral_norm_sub hX' hXm).integrable_of_integrable_norm hX'
        hXm).comp_measurable measurable_fst)
      (((lipschitzWith_integral_norm_sub hY' hYm).integrable_of_integrable_norm hY'
        hYm).comp_measurable measurable_snd) h ((hX.1.const_mul _).mul (hY.1.const_mul _))
      (.of_forall fun z ↦ (habs (norm_nonneg _)).trans_le
        (hfst ▸ mul_norm_le_integral_norm_add hX' hXm z.1))
      (.of_forall fun z ↦ (habs (norm_nonneg _)).trans_le
        (hsnd ▸ mul_norm_le_integral_norm_add hY' hYm z.2))
  rw [distanceCovarianceSq_def]
  simp only [integral_const_mul, integral_mul_const, hinner, hcross, integral_zero, zero_add,
    mul_zero, sub_zero]
  refine (mul_nonneg (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)).lt_of_ne' fun h0 ↦ hXY ?_
  rcases mul_eq_zero.1 h0 with h0 | h0
  · obtain ⟨x, hx⟩ := (integral_integral_norm_sub_eq_zero_iff hX' hXm).1 h0
    refine (hY.const_mul ‖x‖).congr ((ae_of_ae_map measurable_fst.aemeasurable hx).mono
      fun z hz ↦ ?_)
    dsimp only
    rw [sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_norm_sub_norm_le x z.1).trans_eq hz))]
  · obtain ⟨y, hy⟩ := (integral_integral_norm_sub_eq_zero_iff hY' hYm).1 h0
    refine (hX.mul_const ‖y‖).congr ((ae_of_ae_map measurable_snd.aemeasurable hy).mono
      fun z hz ↦ ?_)
    dsimp only
    rw [sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_norm_sub_norm_le y z.2).trans_eq hz))]

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- If `‖X‖` is not integrable, two of the three terms of the squared distance covariance are `0` by
convention, and the third is nonnegative. -/
private theorem distanceCovarianceSq_nonneg_of_not_integrable [IsFiniteMeasure ρ]
    (hXm : AEStronglyMeasurable id ρ.fst)
    (hX : ¬Integrable (fun z ↦ ‖z.1‖) ρ) : 0 ≤ distanceCovarianceSq ρ := by
  have hmean (x : E) : ∫ x', ‖x - x'‖ ∂ρ.fst = 0 := by
    refine integral_undef fun h ↦ hX ((integrable_norm_fst_iff hXm).1 ?_)
    exact ((integrable_const ‖x‖).add h).mono' hXm.norm
      (.of_forall fun x' ↦ (norm_norm x').trans_le (norm_le_norm_add_norm_sub x x'))
  rw [distanceCovarianceSq_def]
  simp only [integral_const_mul, integral_mul_const, hmean, integral_zero, zero_mul, mul_zero,
    add_zero, sub_zero]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ by positivity

/-- The squared distance covariance of a probability measure on the product of two real inner
product spaces is nonnegative, if the identity is almost everywhere strongly measurable for both
marginals, as is automatic in second-countable spaces. No moment is assumed: the integral of a
non-integrable function is `0` by convention. -/
theorem distanceCovarianceSq_nonneg [IsProbabilityMeasure ρ]
    (hXm : AEStronglyMeasurable id ρ.fst) (hYm : AEStronglyMeasurable id ρ.snd) :
    0 ≤ distanceCovarianceSq ρ := by
  by_cases hX : Integrable (fun z ↦ ‖z.1‖) ρ
  swap
  · exact distanceCovarianceSq_nonneg_of_not_integrable hXm hX
  by_cases hY : Integrable (fun z ↦ ‖z.2‖) ρ
  swap
  · rw [← distanceCovarianceSq_map_swap]
    exact distanceCovarianceSq_nonneg_of_not_integrable (by simpa using hYm) fun h ↦
      hY ((integrable_map_equiv MeasurableEquiv.prodComm _).1 h)
  by_cases hXY : Integrable (fun z ↦ ‖z.1‖ * ‖z.2‖) ρ
  · rw [distanceCovarianceSq_eq_four_mul_hsic hXm hYm hX hY hXY]
    exact mul_nonneg zero_le_four (Matrix.PosSemidef.hsic_nonneg _ _ _)
  · exact (distanceCovarianceSq_pos_of_not_integrable hXm hYm hX hY hXY).le

end HSIC

section WeightedFst

variable {X F : Type*} [MeasurableSpace X] [SeminormedAddCommGroup F] [MeasurableSpace F]
  [OpensMeasurableSpace F] {σ : Measure (X × F)}

/-- The first marginal of `σ`, weighted by the section at `y` of the distance-induced kernel of the
second coordinate. -/
private def weightedFst (σ : Measure (X × F)) (y : F) : Measure X :=
  (σ.withDensity fun z ↦ ENNReal.ofReal (distanceKernel y z.2)).map Prod.fst

private theorem measurable_distanceKernel_snd (y : F) :
    Measurable fun z : X × F ↦ distanceKernel y z.2 :=
  (continuous_distanceKernel.uncurry_left y).measurable.comp measurable_snd

private theorem weightedFst_univ (σ : Measure (X × F)) (y : F) :
    weightedFst σ y univ = ∫⁻ v, ENNReal.ofReal (distanceKernel y v) ∂σ.snd := by
  rw [weightedFst, Measure.map_apply measurable_fst .univ, preimage_univ,
    withDensity_apply _ .univ, Measure.restrict_univ, Measure.snd, lintegral_map
      (continuous_distanceKernel.uncurry_left y).measurable.ennreal_ofReal measurable_snd]

private theorem isFiniteMeasure_weightedFst (σ : Measure (X × F)) [IsFiniteMeasure σ] (y : F) :
    IsFiniteMeasure (weightedFst σ y) := by
  have : IsFiniteMeasure (σ.withDensity fun z ↦ ENNReal.ofReal (distanceKernel y z.2)) :=
    isFiniteMeasure_withDensity_ofReal (Integrable.of_bound
      (measurable_distanceKernel_snd y).aestronglyMeasurable ‖y‖ (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (distanceKernel_nonneg _ _)]
        exact distanceKernel_le_left _ _)).hasFiniteIntegral
  rw [weightedFst]
  infer_instance

private theorem integrable_weightedFst {f : X → ℝ} (hf : Measurable f)
    (hfσ : Integrable (fun z ↦ f z.1) σ) (y : F) : Integrable f (weightedFst σ y) := by
  rw [weightedFst, integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable]
  refine (MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_distanceKernel_snd y).aemeasurable
    (.of_forall fun z ↦ distanceKernel_nonneg _ _)).2 ?_
  refine (hfσ.norm.const_mul ‖y‖).mono' ((measurable_distanceKernel_snd y).aestronglyMeasurable.smul
    hfσ.aestronglyMeasurable) (.of_forall fun z ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (distanceKernel_nonneg _ _), comp_apply]
  exact mul_le_mul_of_nonneg_right (distanceKernel_le_left _ _) (norm_nonneg _)

private theorem integral_weightedFst {f : X → ℝ} (hf : Measurable f) (y : F) :
    ∫ x, f x ∂weightedFst σ y = ∫ z, f z.1 * distanceKernel y z.2 ∂σ := by
  rw [weightedFst, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable,
    MeasureTheory.integral_withDensity_ofReal (measurable_distanceKernel_snd y).aemeasurable
      (.of_forall fun z ↦ distanceKernel_nonneg _ _)]
  simp only [smul_eq_mul, mul_comm]

private theorem integral_map_snd_restrict_distanceKernel {s : Set X} (hs : MeasurableSet s)
    (y : F) :
    ∫ v, distanceKernel y v ∂(σ.restrict (Prod.fst ⁻¹' s)).map Prod.snd =
      (weightedFst σ y).real s := by
  rw [integral_map measurable_snd.aemeasurable
      (continuous_distanceKernel.uncurry_left y).aestronglyMeasurable, weightedFst,
    map_measureReal_apply measurable_fst hs]
  exact (MeasureTheory.measureReal_withDensity_ofReal
    (.of_forall fun z ↦ distanceKernel_nonneg _ _) (measurable_fst hs).nullMeasurableSet
    (measurable_distanceKernel_snd y).aemeasurable).symm

end WeightedFst

section Separation

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {ρ ρ' : Measure (E × F)}

/-- If the mean embeddings of two measures with finite first moments for the product of the
distance-induced kernels agree, so do the integrals of the products of sections. -/
private theorem integral_distanceKernel_mul_eq
    (hX : Integrable (fun z ↦ ‖z.1‖) ρ) (hY : Integrable (fun z ↦ ‖z.2‖) ρ)
    (hX' : Integrable (fun z ↦ ‖z.1‖) ρ') (hY' : Integrable (fun z ↦ ‖z.2‖) ρ')
    (h : ((posSemidef_distanceKernel (E := E)).kronecker
        (posSemidef_distanceKernel (E := F))).kernelMeanEmbedding ρ =
      ((posSemidef_distanceKernel (E := E)).kronecker
        (posSemidef_distanceKernel (E := F))).kernelMeanEmbedding ρ') (x : E) (y : F) :
    ∫ z, distanceKernel x z.1 * distanceKernel y z.2 ∂ρ =
      ∫ z, distanceKernel x z.1 * distanceKernel y z.2 ∂ρ' := by
  have hentry (z : E × F) := Matrix.kroneckerMap_apply (· * ·) (distanceKernel : E → E → ℝ)
    (distanceKernel : F → F → ℝ) (x, y) z
  exact (integral_congr_ae (.of_forall hentry)).symm.trans <|
    ((Matrix.PosSemidef.kernelMeanEmbedding_eq_iff_forall_integral_eq _
      (integrable_kolmogorovFeature_kronecker_distanceKernel aestronglyMeasurable_id
        aestronglyMeasurable_id hX hY)
      (integrable_kolmogorovFeature_kronecker_distanceKernel aestronglyMeasurable_id
        aestronglyMeasurable_id hX' hY')).1 h (x, y)).trans
        (integral_congr_ae (.of_forall hentry))

/-- **The product of two distance-induced kernels separates measures with the same marginals.** On
the product of two second-countable real inner product spaces, the mean embedding of the product of
the distance-induced kernels is injective on finite measures with prescribed marginals that have
finite first moments. -/
theorem kernelMeanEmbedding_kronecker_distanceKernel_inj [IsFiniteMeasure ρ]
    (hfst : ρ.fst = ρ'.fst) (hsnd : ρ.snd = ρ'.snd) (hX : Integrable (fun x ↦ ‖x‖) ρ.fst)
    (hY : Integrable (fun y ↦ ‖y‖) ρ.snd) :
    ((posSemidef_distanceKernel (E := E)).kronecker
        (posSemidef_distanceKernel (E := F))).kernelMeanEmbedding ρ =
      ((posSemidef_distanceKernel (E := E)).kronecker
        (posSemidef_distanceKernel (E := F))).kernelMeanEmbedding ρ' ↔ ρ = ρ' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have : IsFiniteMeasure ρ' := ⟨by
    rw [← Measure.fst_univ, ← hfst, Measure.fst_univ]
    exact measure_lt_top ρ univ⟩
  have hX' : Integrable (fun x ↦ ‖x‖) ρ'.fst := hfst ▸ hX
  have hY' : Integrable (fun y ↦ ‖y‖) ρ'.snd := hsnd ▸ hY
  have hX₁ := (integrable_norm_fst_iff aestronglyMeasurable_id).1 hX
  have hX₁' := (integrable_norm_fst_iff aestronglyMeasurable_id).1 hX'
  -- The weighted first marginals agree, by separation in the first coordinate.
  have hw (y : F) : weightedFst ρ y = weightedFst ρ' y := by
    have := isFiniteMeasure_weightedFst ρ y
    have := isFiniteMeasure_weightedFst ρ' y
    have hm := integrable_weightedFst continuous_norm.measurable hX₁ y
    have hm' := integrable_weightedFst continuous_norm.measurable hX₁' y
    refine (kernelMeanEmbedding_distanceKernel_inj ?_ hm hm').1 <|
      (Matrix.PosSemidef.kernelMeanEmbedding_eq_iff_forall_integral_eq _
        (integrable_kolmogorovFeature_distanceKernel hm aestronglyMeasurable_id)
        (integrable_kolmogorovFeature_distanceKernel hm' aestronglyMeasurable_id)).2 fun x ↦ ?_
    · rw [weightedFst_univ, weightedFst_univ, hsnd]
    · have hx := (continuous_distanceKernel.uncurry_left x).measurable
      rw [integral_weightedFst hx, integral_weightedFst hx]
      exact integral_distanceKernel_mul_eq hX₁
        ((integrable_norm_snd_iff aestronglyMeasurable_id).1 hY) hX₁'
        ((integrable_norm_snd_iff aestronglyMeasurable_id).1 hY') h x y
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  -- The second marginals of the restrictions to `s × F` agree, by separation in the second.
  have hr : (ρ.restrict (Prod.fst ⁻¹' s)).map Prod.snd =
      (ρ'.restrict (Prod.fst ⁻¹' s)).map Prod.snd := by
    have hm := hY.mono_measure
      (Measure.map_mono (Measure.restrict_le_self (s := Prod.fst ⁻¹' s)) measurable_snd)
    have hm' := hY'.mono_measure
      (Measure.map_mono (Measure.restrict_le_self (s := Prod.fst ⁻¹' s)) measurable_snd)
    refine (kernelMeanEmbedding_distanceKernel_inj ?_ hm hm').1 <|
      (Matrix.PosSemidef.kernelMeanEmbedding_eq_iff_forall_integral_eq _
        (integrable_kolmogorovFeature_distanceKernel hm aestronglyMeasurable_id)
        (integrable_kolmogorovFeature_distanceKernel hm' aestronglyMeasurable_id)).2 fun y ↦ ?_
    · simp only [Measure.map_apply measurable_snd .univ, preimage_univ, Measure.restrict_apply_univ]
      rw [← Measure.fst_apply hs, ← Measure.fst_apply hs, hfst]
    · rw [integral_map_snd_restrict_distanceKernel hs, integral_map_snd_restrict_distanceKernel hs,
        hw]
  simpa only [← Set.prod_univ, Measure.map_snd_restrict_prod_apply _ _ _ ht,
    Set.inter_univ] using congrArg (· t) hr

/-- **HSIC with distance-induced kernels vanishes exactly at independence.** For a probability
measure `ρ` with finite first moments on the product of two second-countable real inner product
spaces, the Hilbert–Schmidt independence criterion of the distance-induced kernels is `0` exactly
when `ρ` is the product of its marginals. -/
theorem hsic_distanceKernel_eq_zero_iff [IsProbabilityMeasure ρ]
    (hX : Integrable (fun z ↦ ‖z.1‖) ρ) (hY : Integrable (fun z ↦ ‖z.2‖) ρ) :
    (posSemidef_distanceKernel (E := E)).hsic (posSemidef_distanceKernel (E := F)) ρ = 0 ↔
      ρ = ρ.fst.prod ρ.snd := by
  rw [Matrix.PosSemidef.hsic_eq_zero_iff, kernelMeanEmbedding_kronecker_distanceKernel_inj
    Measure.fst_prod.symm Measure.snd_prod.symm
    ((integrable_norm_fst_iff aestronglyMeasurable_id).2 hX)
    ((integrable_norm_snd_iff aestronglyMeasurable_id).2 hY)]

/-- **Distance covariance vanishes exactly at independence.** For a probability measure `ρ` with
finite first moments on the product of two second-countable real inner product spaces, the squared
distance covariance is `0` exactly when `ρ` is the product of its marginals. If `‖X‖ ‖Y‖` is not
integrable, `ρ` is not such a product, and the squared distance covariance, with the convention
that the integral of a non-integrable function is `0`, is `E ‖X - X'‖ E ‖Y - Y'‖ > 0`. -/
theorem distanceCovarianceSq_eq_zero_iff [IsProbabilityMeasure ρ]
    (hX : Integrable (fun z ↦ ‖z.1‖) ρ) (hY : Integrable (fun z ↦ ‖z.2‖) ρ) :
    distanceCovarianceSq ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ distanceCovarianceSq_prod _ _⟩
  have hXY : Integrable (fun z ↦ ‖z.1‖ * ‖z.2‖) ρ := by
    by_contra hXY
    exact (distanceCovarianceSq_pos_of_not_integrable aestronglyMeasurable_id
      aestronglyMeasurable_id hX hY hXY).ne' h
  rw [distanceCovarianceSq_eq_four_mul_hsic aestronglyMeasurable_id aestronglyMeasurable_id hX hY
    hXY] at h
  exact (hsic_distanceKernel_eq_zero_iff hX hY).1 ((mul_eq_zero_iff_left four_ne_zero).1 h)

/-- Two random variables `U` and `V` with finite first moments and values in second-countable real
inner product spaces are independent exactly when the squared distance covariance of their joint
law is `0`. -/
theorem indepFun_iff_distanceCovarianceSq_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → E} {V : Ω → F} (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hUi : Integrable (fun ω ↦ ‖U ω‖) P)
    (hVi : Integrable (fun ω ↦ ‖V ω‖) P) :
    U ⟂ᵢ[P] V ↔ distanceCovarianceSq (P.map fun ω ↦ (U ω, V ω)) = 0 := by
  have hUV := hU.prodMk hV
  have := (Measure.isProbabilityMeasure_map_iff hUV).2 ‹_›
  rw [distanceCovarianceSq_eq_zero_iff
      ((integrable_map_measure (by fun_prop) hUV).2 hUi)
      ((integrable_map_measure (by fun_prop) hUV).2 hVi),
    indepFun_iff_map_prod_eq_prod_map_map hU hV, Measure.fst_map_prodMk₀ hU hV,
    Measure.snd_map_prodMk₀ hU hV]

end Separation

end TauCeti
