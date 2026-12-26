/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import TauCeti.Probability.CentralLimitTheorem.Ratio
public import TauCeti.Probability.ImportanceSampling.AsymptoticVariance
public import TauCeti.Probability.ImportanceSampling.Basic
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.HasLaw

/-!
# Self-normalized importance sampling: consistency and the central limit theorem

The importance sampling estimate `TauCeti.isEstimator` needs the importance weight `w = dp/dq`
itself, so the target `p` must be known exactly. Self-normalized importance sampling divides the
weighted sum by the sum of the weights instead of by the number of samples:

`∑_{i<n} f(X i) w(X i) / ∑_{i<n} w(X i)` (`TauCeti.snisEstimator`).

This is the center of mass `Finset.centerMass` of the values `f(X i)` with weights `w(X i)`, and
it is defined as such; `TauCeti.snisEstimator_eq_sum_div_sum` gives the quotient form.

The ratio is the quotient of two importance sampling estimates
(`TauCeti.snisEstimator_eq_div`), and it does not change, almost surely, when the target is
scaled by a constant `0 < c < ∞` (`TauCeti.ae_snisEstimator_smul_left_eq`), so `p` need only be
known up to a constant. It reproduces constants as soon as one weight is positive
(`TauCeti.snisEstimator_const`).

For independent samples of law `q`, the estimate from the first `n` samples has the mean
`∫ ∑_m (w(y m) / ∑_j w(y j)) f(y m) dqⁿ(y)`, an integral against the finite product `qⁿ`
(`TauCeti.integral_snisEstimator_eq_integral_pi`, and
`TauCeti.integral_snisEstimator_infinitePi_eq_integral_pi` for the coordinates of the infinite
product `q^ℕ`). This is the form in which the mean of the estimate is compared with the mean of `f`
under a law of a sample selected with probability proportional to its weight.

The main result is its consistency, `TauCeti.ae_tendsto_snisEstimator`: for a finite target
`p ≪ q`, `f ∈ L¹(p)` and pairwise independent samples of law `q`, the estimate converges almost
surely to `p(α)⁻¹ ∫ f dp`, the mean of `f` under `p` normalized. By the strong law
(`TauCeti.ae_tendsto_isEstimator`), the numerator and denominator, divided by `n`, converge to
`∫ f dp` and `p(α)`. Absolute continuity `p ≪ q` is needed, not only the support condition of
plain importance sampling, because the denominator estimates the total mass of `p`.

For a probability target `p ≪ q`, the fluctuations of the estimate are governed by the asymptotic
variance `∫ (dp/dq)² (f - ∫ f dp)² dq` (`TauCeti.snisAsymptoticVariance`), the variance under
`q` of the weighted centred integrand `(f - ∫ f dp) w`
(`TauCeti.snisAsymptoticVariance_eq_evariance`). The central limit theorem
`TauCeti.tendstoInDistribution_snisEstimator` says that, for independent samples of law `q` and
`(f - ∫ f dp) w ∈ L²(q)`, the error `√n (μₙ - ∫ f dp)` of the estimate `μₙ` from `n` samples
converges in law to the centred Gaussian with that variance. It is the ratio central limit theorem
`TauCeti.tendstoInDistribution_sqrt_mul_sum_div_sum_sub` for the numerator `f w` and the
denominator `w`, whose mean under `q` is `p(α) = 1`.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 9 (Importance sampling),
  Theorem 9.2 and equation (9.8).
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal Topology

namespace TauCeti

variable {α Ω : Type*} [MeasurableSpace α] {mΩ : MeasurableSpace Ω} {p q : Measure α}
  {f : α → ℝ}

/-- The self-normalized importance sampling estimate from the first `n` samples `X i` drawn from
the proposal `q`: the weighted sum `∑_{i<n} f(X i) w(X i)` divided by the sum of the weights
`∑_{i<n} w(X i)`, with `w` the importance weight `TauCeti.isWeight p q`: the center of mass of
the values `f (X i ω)` with weights `w (X i ω)`. It is `0` when the weights sum to `0`, in
particular for `n = 0`. -/
noncomputable def snisEstimator (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    ℝ :=
  (range n).centerMass (fun i ↦ isWeight p q (X i ω)) fun i ↦ f (X i ω)

theorem snisEstimator_def (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    snisEstimator p q f X n ω =
      (range n).centerMass (fun i ↦ isWeight p q (X i ω)) fun i ↦ f (X i ω) :=
  (rfl)

/-- The self-normalized estimate is the weighted sum `∑_{i<n} f(X i) w(X i)` divided by the sum
of the weights `∑_{i<n} w(X i)`. -/
theorem snisEstimator_eq_sum_div_sum (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α) (n : ℕ)
    (ω : Ω) : snisEstimator p q f X n ω =
      (∑ i ∈ range n, f (X i ω) * isWeight p q (X i ω)) / ∑ i ∈ range n, isWeight p q (X i ω) := by
  simp only [snisEstimator_def, centerMass, smul_eq_mul, mul_comm (isWeight p q _),
    inv_mul_eq_div]

@[simp]
theorem snisEstimator_zero (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α) :
    snisEstimator p q f X 0 = 0 := by
  ext ω
  simp [snisEstimator_def, centerMass_empty]

/-- The self-normalized estimate is the importance sampling estimate of `∫ f dp` divided by the
importance sampling estimate of `∫ 1 dp`. -/
theorem snisEstimator_eq_div (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    snisEstimator p q f X n ω = isEstimator p q f X n ω / isEstimator p q (fun _ ↦ 1) X n ω := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [snisEstimator_eq_sum_div_sum, isEstimator_def, one_mul]
    rw [mul_div_mul_left _ _ (inv_ne_zero (Nat.cast_ne_zero.2 hn))]

/-- The self-normalized estimate is additive in the integrand. -/
theorem snisEstimator_add (p q : Measure α) (f g : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    snisEstimator p q (f + g) X n ω = snisEstimator p q f X n ω + snisEstimator p q g X n ω := by
  simp only [snisEstimator_eq_sum_div_sum, Pi.add_apply, add_mul, sum_add_distrib, add_div]

/-- The self-normalized estimate of a constant is that constant, as soon as the weights do not
sum to `0`. -/
theorem snisEstimator_const (p q : Measure α) (c : ℝ) {X : ℕ → Ω → α} {n : ℕ} {ω : Ω}
    (h : ∑ i ∈ range n, isWeight p q (X i ω) ≠ 0) :
    snisEstimator p q (fun _ ↦ c) X n ω = c := by
  rw [snisEstimator_def]
  exact centerMass_const h c

/-- The self-normalized estimate is measurable when `f` and the samples are. -/
@[fun_prop]
theorem measurable_snisEstimator (hf : Measurable f) {X : ℕ → Ω → α}
    (hX : ∀ i, Measurable (X i)) (n : ℕ) : Measurable (snisEstimator p q f X n) := by
  unfold snisEstimator centerMass
  fun_prop

/-- **Scale invariance.** Scaling a finite target `p` by a constant `0 < c < ∞` does not change
the self-normalized estimate from samples of law `q`, almost surely and simultaneously for every
number of samples. So the target need only be known up to a constant. -/
theorem ae_snisEstimator_smul_left_eq [IsFiniteMeasure p] [p.HaveLebesgueDecomposition q] {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hc : c ≠ ∞) {P : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) q P) :
    ∀ᵐ ω ∂P, ∀ n, snisEstimator (c • p) q f X n ω = snisEstimator p q f X n ω := by
  have hw (i : ℕ) : ∀ᵐ ω ∂P, isWeight (c • p) q (X i ω) = c.toReal * isWeight p q (X i ω) :=
    (hX i).ae (isWeight_smul_left_ae_eq hc)
  filter_upwards [ae_all_iff.2 hw] with ω hω n
  rw [snisEstimator_def, snisEstimator_def, centerMass_congr_weights fun i _ ↦ hω i]
  exact centerMass_smul_left (range n) (w := fun i ↦ isWeight p q (X i ω)) _
    (ENNReal.toReal_ne_zero.2 ⟨hc0, hc⟩)

/-- **Consistency of self-normalized importance sampling.** For a finite target `p ≪ q`,
`f ∈ L¹(p)` and pairwise independent samples of law `q`, the self-normalized estimate converges
almost surely to `p(α)⁻¹ ∫ f dp`, the mean of `f` under `p` normalized. For `p = 0` the weights
vanish almost surely and both sides are `0`. -/
theorem ae_tendsto_snisEstimator [IsFiniteMeasure p] [p.HaveLebesgueDecomposition q]
    (hpq : p ≪ q) {P : Measure Ω} {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) q P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (hf : Integrable f p) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ snisEstimator p q f X n ω) atTop
      (𝓝 ((p.real Set.univ)⁻¹ * ∫ x, f x ∂p)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- The zero target has weight `0` almost everywhere for `q`, so almost surely at every sample.
    have h0 : ∀ᵐ x ∂q, isWeight 0 q x = 0 := by
      filter_upwards [Measure.rnDeriv_zero q] with x hx
      simp [isWeight_def, hx]
    have hw (i : ℕ) : ∀ᵐ ω ∂P, isWeight 0 q (X i ω) = 0 := (hX i).ae h0
    filter_upwards [ae_all_iff.2 hw] with ω hω
    simp [snisEstimator_eq_sum_div_sum, hω]
  · filter_upwards [ae_tendsto_isEstimator hX hindep hf
        ((withDensity_absolutelyContinuous p _).trans hpq),
      ae_tendsto_isEstimator hX hindep (integrable_const (1 : ℝ))
        ((withDensity_absolutelyContinuous p _).trans hpq)] with ω hnum hden
    rw [integral_const, smul_eq_mul, mul_one] at hden
    have : NeZero p := ⟨hp⟩
    rw [inv_mul_eq_div]
    exact (hnum.div hden measureReal_univ_ne_zero).congr fun n ↦
      (snisEstimator_eq_div p q f X n ω).symm

/-! ### The mean over finitely many samples -/

/-- **The mean of the self-normalized estimate over `n` samples.** For independent samples of law
`q`, the mean of the self-normalized estimate from the first `n` samples is the integral against
the finite product `qⁿ` of `y ↦ ∑_m (w(y m) / ∑_j w(y j)) f(y m)`, the center of mass of the values
of `f` at `n` points with weights `w`. -/
theorem integral_snisEstimator_eq_integral_pi {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) q P) (hindep : iIndepFun X P)
    (hf : AEStronglyMeasurable f q) (n : ℕ) :
    ∫ ω, snisEstimator p q f X n ω ∂P =
      ∫ y, ∑ m, isWeight p q (y m) / (∑ j, isWeight p q (y j)) * f (y m)
        ∂Measure.pi fun _ : Fin n ↦ q := by
  have : IsProbabilityMeasure q := (hX 0).isProbabilityMeasure_iff.1 inferInstance
  -- The first `n` samples have the joint law `qⁿ`.
  have hlaw : HasLaw (fun ω (i : Fin n) ↦ X i ω) (Measure.pi fun _ : Fin n ↦ q) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun i ↦ hX i
  have hw (m : Fin n) : Measurable fun y : Fin n → α ↦
      isWeight p q (y m) / ∑ j, isWeight p q (y j) := by fun_prop
  have hg : AEStronglyMeasurable (fun y : Fin n → α ↦
      ∑ m, isWeight p q (y m) / (∑ j, isWeight p q (y j)) * f (y m))
      (Measure.pi fun _ : Fin n ↦ q) :=
    Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦
      (hw m).aestronglyMeasurable.mul (hf.comp_measurePreserving (measurePreserving_eval _ m))
  rw [← hlaw.integral_comp hg]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  rw [Function.comp_apply, snisEstimator_eq_sum_div_sum, Finset.sum_div,
    ← Fin.sum_univ_eq_sum_range fun i ↦ isWeight p q (X i ω),
    ← Fin.sum_univ_eq_sum_range fun i ↦
      f (X i ω) * isWeight p q (X i ω) / ∑ j : Fin n, isWeight p q (X j ω)]
  simp only [div_mul_eq_mul_div, mul_comm (f _)]

/-- **The mean of the self-normalized estimate from coordinate samples.** For a probability
measure `q`, the mean over the infinite product `q^ℕ` of the self-normalized estimate from the
first `n` coordinates is the integral against `qⁿ` of `y ↦ ∑_m (w(y m) / ∑_j w(y j)) f(y m)`. -/
theorem integral_snisEstimator_infinitePi_eq_integral_pi [IsProbabilityMeasure q]
    (hf : AEStronglyMeasurable f q) (n : ℕ) :
    ∫ ω, snisEstimator p q f (fun i ω ↦ ω i) n ω ∂Measure.infinitePi (fun _ : ℕ ↦ q) =
      ∫ y, ∑ m, isWeight p q (y m) / (∑ j, isWeight p q (y j)) * f (y m)
        ∂Measure.pi fun _ : Fin n ↦ q :=
  integral_snisEstimator_eq_integral_pi
    (fun i ↦ (measurePreserving_eval_infinitePi (fun _ ↦ q) i).hasLaw)
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id) hf n

/-! ### The central limit theorem -/

/-- For a probability target `p ≪ q`, the weighted centred integrand `(f - ∫ f dp) w` has mean `0`
under the proposal `q`. No integrability of `f` is needed: when `f` is not integrable for `p`,
both integrals take the value `0`. The zero target is allowed too. -/
theorem integral_sub_integral_mul_isWeight [IsZeroOrProbabilityMeasure p] (hpq : p ≪ q)
    (f : α → ℝ) : ∫ x, (f x - ∫ y, f y ∂p) * isWeight p q x ∂q = 0 := by
  by_cases hd : p.HaveLebesgueDecomposition q
  swap
  · simp [isWeight_def, Measure.rnDeriv_of_not_haveLebesgueDecomposition hd]
  rw [← integral_withDensity_rnDeriv_eq_integral_mul_isWeight (f := fun x ↦ f x - ∫ y, f y ∂p),
    Measure.withDensity_rnDeriv_eq p q hpq]
  by_cases hf : Integrable f p
  · rcases eq_zero_or_isProbabilityMeasure p with rfl | _ <;>
      simp [integral_sub hf (integrable_const _)]
  · refine integral_undef fun h ↦ hf ?_
    simpa [sub_eq_add_neg] using h

/-- For a probability target `p ≪ q`, the asymptotic variance is the variance, in `ℝ≥0∞`, of the
weighted centred integrand `(f - ∫ f dp) w` under the proposal `q`. The zero target is allowed
too. -/
theorem snisAsymptoticVariance_eq_evariance [IsZeroOrProbabilityMeasure p] (hpq : p ≪ q)
    (f : α → ℝ) :
    snisAsymptoticVariance p q f =
      evariance (fun x ↦ (f x - ∫ y, f y ∂p) * isWeight p q x) q := by
  rw [snisAsymptoticVariance_eq_lintegral_mul_isWeight_sq, evariance,
    integral_sub_integral_mul_isWeight hpq]
  simp only [sub_zero]

/-- The asymptotic variance of a constant integrand is `0`: its self-normalized estimate is exact
as soon as one weight is positive (`TauCeti.snisEstimator_const`). -/
@[simp]
theorem snisAsymptoticVariance_const [IsZeroOrProbabilityMeasure p] (q : Measure α) (c : ℝ) :
    snisAsymptoticVariance p q (fun _ ↦ c) = 0 := by
  rcases eq_zero_or_isProbabilityMeasure p with rfl | _
  · rw [snisAsymptoticVariance_def, ← lintegral_zero]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_zero q] with x hx
    simp [hx]
  · simp [snisAsymptoticVariance_def]

/-- **Central limit theorem for self-normalized importance sampling.** For a probability target
`p ≪ q`, independent samples of law `q` and `(f - ∫ f dp) w ∈ L²(q)`, the normalized error
`√n (μₙ - ∫ f dp)` of the self-normalized estimate `μₙ` from `n` samples converges in law to the
centred Gaussian with variance `TauCeti.snisAsymptoticVariance p q f` (Owen, (9.8)). The square
integrability holds in particular when `w` and `f w` are in `L²(q)`.

This is the special case of the ratio central limit theorem
`TauCeti.tendstoInDistribution_sqrt_mul_sum_div_sum_sub` with numerator `f w` and denominator
`w`. -/
theorem tendstoInDistribution_snisEstimator {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    [IsProbabilityMeasure p] (hpq : p ≪ q)
    (hf : MemLp (fun x ↦ (f x - ∫ y, f y ∂p) * isWeight p q x) 2 q) {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) q P)
    (hindep : iIndepFun X P) {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (snisAsymptoticVariance p q f).toNNReal) P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √n * (snisEstimator p q f X n ω - ∫ x, f x ∂p))
      atTop Y (fun _ ↦ P) P' := by
  have : IsProbabilityMeasure q := (hX 0).isProbabilityMeasure_iff.1 inferInstance
  have hw : ∫ x, isWeight p q x ∂q = 1 := by
    simpa [isWeight_def] using Measure.integral_toReal_rnDeriv hpq
  have hg : (fun x ↦ f x * isWeight p q x - (∫ y, f y ∂p) * isWeight p q x) =
      fun x ↦ (f x - ∫ y, f y ∂p) * isWeight p q x :=
    funext fun x ↦ (sub_mul _ _ _).symm
  have h := tendstoInDistribution_sqrt_mul_sum_div_sum_sub (a := fun x ↦ f x * isWeight p q x)
    (integrable_isWeight p q) (by rw [hw]; exact one_ne_zero) (hg ▸ hf)
    (hg ▸ integral_sub_integral_mul_isWeight hpq f) hX hindep (Y := Y)
    (by
      rw [hg, variance, ← snisAsymptoticVariance_eq_evariance hpq, ENNReal.toNNReal_toReal_eq]
      exact hY)
  simpa only [hw, div_one, snisEstimator_eq_sum_div_sum] using h

end TauCeti
