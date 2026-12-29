/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Tilted.Deriv
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.Tilted
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.Sum
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.RandomField.IntegrableExp

/-!
# Gaussian integration by parts for replicas

Let `S` be a countable set with a measure `μ`, and let `(x, y)` be a pair of jointly Gaussian fields
on `S`. The field `y` tilts `μ`: let `⟨·⟩` be the mean under independent samples ("replicas")
`σ r`, `r : R`, of the random law `μ.tilted y`, which is proportional to `exp (y s) dμ(s)`. For a
bounded function `φ` of `n` replicas, this file proves

`E ⟨(x (σ r₀) - E x (σ r₀)) φ(σ)⟩ = E ⟨(∑ r, C(σ r₀, σ r) - n C(σ r₀, τ)) φ(σ)⟩`,

where `C(s, t) = cov[x s, y t]` and `τ` is one more replica. In spin glass theory, where `y` is the
energy, this formula turns Gibbs means of energies into Gibbs means of overlaps.

The means under `⟨·⟩` are integrals over `Measure.pi fun _ : R ↦ μ.tilted (y · ω)`, and the
additional replica is `none : Option R`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.map_sub_mul_prodMk`: one variable `W` of a Gaussian family is
  independent of the others after subtraction of their regressions on `W`.
* `ProbabilityTheory.IsGaussianProcess.integral_sub_smul_integral_pi_tilted`: the formula for
  `E [(W - E W) ⟨φ⟩]`, where `W` is a real variable, jointly Gaussian with `y`.
* `ProbabilityTheory.IsGaussianProcess.integral_integral_pi_tilted_sub_smul`: the formula above.
* `ProbabilityTheory.IsGaussianProcess.integral_integral_tilted_sub`: its case `φ = 1` for one
  replica, `E ⟨x - E x⟩ = E ⟨C(s, s) - C(s, t)⟩`.

## Implementation notes

The usual proof treats finite `S` by the multivariate integration by parts formula, and passes to
the limit for countable `S`. We argue directly. Write `y = Z + a W` with `Z` independent of `W`.
Given `Z`, the mean `⟨φ⟩` is a differentiable function of the real variable `W`, whose derivative is
`MeasureTheory.hasDerivAt_integral_pi_tilted_add_mul`, so the integration by parts formula for one
Gaussian variable suffices. The formula for `x (σ r₀)` is the sum over `s` of the formulas for
`W = x s` and the function `φ` restricted to `σ r₀ = s`.

The means of `x` and `y` are arbitrary, and nothing is assumed about `μ`. If `exp (y s)` is not
`μ`-integrable, then `μ.tilted y = 0`. If `∫ exp (E y s) dμ(s) = ∞`, this happens almost surely
(`ProbabilityTheory.integrable_exp_of_integral_abs_sub_le`), and both sides are zero.

The variances of `y` must be bounded. On `S = ℕ`, let `μ {s} = exp (-s)`, let `g` be a standard
Gaussian variable, `x s = g` and `y s = s g`. The tilted measure is a probability measure for
`g < 1` and zero otherwise. For one replica and `φ = 1`, the left side is `E [g; g < 1] < 0`, and
the right side is the mean of `s - t` for two replicas, which is `0`.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, 2013,
  Lemmas 1.1 and 1.2, (1.28) and (1.29).
-/

public section

open Filter MeasureTheory Real Set
open scoped NNReal Topology

namespace ProbabilityTheory

variable {S R Ω F : Type*} [MeasurableSpace S] [Fintype R] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure S} {P : Measure Ω}

variable [Countable S] [MeasurableSingletonClass S]

omit [Countable S] [MeasurableSingletonClass S] in
private theorem pi_zero_measure [Nonempty R] : (Measure.pi fun _ : R ↦ (0 : Measure S)) = 0 :=
  Measure.pi_eq_zero_of_eq_zero (k := Classical.arbitrary R) rfl

omit [Fintype R] [NormedSpace ℝ F] in
private theorem integrable_of_norm_le {ι : Type*} [Finite ι] {ρ : Measure (ι → S)}
    [IsFiniteMeasure ρ] {φ : (ι → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) : Integrable φ ρ :=
  .of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable M (.of_forall hφ)

omit [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] in
private theorem norm_sum_sub_card_mul_smul_le {c : S → ℝ} {K : ℝ} (hc : ∀ s, |c s| ≤ K)
    {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) (τ : Option R → S) :
    ‖(∑ r, c (τ (some r)) - Fintype.card R * c (τ none)) • φ (fun r ↦ τ (some r))‖ ≤
      (Fintype.card R * K + Fintype.card R * K) * M := by
  have h := (Finset.abs_sum_le_sum_abs (fun r ↦ c (τ (some r))) Finset.univ).trans
    (Finset.sum_le_sum fun r _ ↦ hc (τ (some r)))
  have h' : |(Fintype.card R : ℝ) * c (τ none)| ≤ Fintype.card R * K := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hc _) (Nat.cast_nonneg _)
  have h'' := (abs_sub _ _).trans (add_le_add h h')
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h''
  rw [norm_smul]
  exact mul_le_mul h'' (hφ _) (norm_nonneg _) ((abs_nonneg _).trans h'')

/-- The mean under an additional sample `τ none` of a measure `ν` of mass `0` or `1` is the mean
under `ν`. -/
private theorem integral_pi_option_sub_smul {ν : Measure S} [IsZeroOrProbabilityMeasure ν]
    {c : S → ℝ} {K : ℝ} (hc : ∀ s, |c s| ≤ K) {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) :
    ∫ τ : Option R → S, (∑ r, c (τ (some r)) - Fintype.card R * c (τ none)) •
        φ (fun r ↦ τ (some r)) ∂Measure.pi (fun _ ↦ ν) =
      ∫ σ, (∑ r, c (σ r) - Fintype.card R * ∫ s, c s ∂ν) • φ σ ∂Measure.pi (fun _ : R ↦ ν) := by
  by_cases hF : CompleteSpace F; swap
  · simp [integral_of_not_completeSpace hF]
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · rcases isEmpty_or_nonempty R with hR | hR
    · simp
    · simp [pi_zero_measure]
  have hp := measurePreserving_piOptionEquivProd_symm (β := fun _ : Option R ↦ S) fun _ ↦ ν
  rw [← hp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have hci : Integrable c ν :=
    .of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable K (.of_forall hc)
  have h1 : Integrable (fun p : (R → S) × S ↦ (∑ r, c (p.1 r) - Fintype.card R * c p.2) • φ p.1)
      ((Measure.pi fun _ ↦ ν).prod ν) :=
    .of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable _ (.of_forall fun p ↦
      norm_sum_sub_card_mul_smul_le hc hφ fun o ↦ o.elim p.2 p.1)
  refine (integral_prod _ h1).trans (integral_congr_ae (.of_forall fun σ ↦ ?_))
  have h2 := integral_smul_const (μ := ν)
    (fun s ↦ ∑ r, c (σ r) - Fintype.card R * c s) (φ σ)
  refine h2.trans (congrArg (· • φ σ) ?_)
  rw [integral_sub (integrable_const _) (hci.const_mul _), integral_const_mul]
  simp

omit [Countable S] [MeasurableSingletonClass S] in
/-- The mean over replicas of a function bounded by `M` is bounded by `|M|`. -/
theorem norm_integral_pi_tilted_le (f : S → ℝ) {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) :
    ‖∫ σ, φ σ ∂Measure.pi fun _ ↦ μ.tilted f‖ ≤ |M| :=
  (norm_integral_le_of_norm_le_const (.of_forall fun σ ↦ (hφ σ).trans (le_abs_self M))).trans
    (mul_le_of_le_one_right (abs_nonneg M) measureReal_le_one)

/-- On a countable space, the mean over replicas depends measurably on the energy. -/
theorem stronglyMeasurable_integral_pi_tilted (φ : (R → S) → F) :
    StronglyMeasurable fun f : S → ℝ ↦ ∫ σ, φ σ ∂Measure.pi fun _ ↦ μ.tilted f := by
  by_cases hσ : SigmaFinite μ; swap
  · simp only [Measure.tilted_of_not_sigmaFinite hσ]
    exact stronglyMeasurable_const
  have hf : Measurable (Function.uncurry fun (f : S → ℝ) (σ : R → S) ↦ ∑ r, f (σ r)) :=
    measurable_from_prod_countable_left fun σ ↦
      Finset.measurable_fun_sum _ fun r _ ↦ measurable_pi_apply (σ r)
  let κ : Kernel (S → ℝ) (R → S) := ⟨_, (Measure.pi fun _ : R ↦ μ).measurable_tilted hf⟩
  have : IsFiniteKernel κ := ⟨1, ENNReal.one_lt_top, fun f ↦
    prob_le_one (μ := (Measure.pi fun _ : R ↦ μ).tilted fun σ ↦ ∑ r, f (σ r))⟩
  have hφ : StronglyMeasurable fun p : (S → ℝ) × (R → S) ↦ φ p.2 :=
    (StronglyMeasurable.of_discrete (f := φ)).comp_measurable measurable_snd
  have h := hφ.integral_kernel_prod_right' (κ := κ)
  simp only [Measure.pi_tilted]
  exact h

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- **Splitting off one Gaussian variable.** Let `W` and the family `y` be jointly Gaussian.
Then `W` is independent of the family of the `y s - a s W`, where `a s = cov[W, y s] / Var[W]`, or
`a s = 0` if `Var[W] = 0`. -/
theorem IsGaussianProcess.map_sub_mul_prodMk {W : Ω → ℝ} {y : S → Ω → ℝ}
    (h : IsGaussianProcess (fun o : Option S ↦ o.elim W y) P) :
    P.map (fun ω ↦ (fun s ↦ y s ω - cov[W, y s; P] / Var[W; P] * W ω, W ω)) =
      (P.map fun ω s ↦ y s ω - cov[W, y s; P] / Var[W; P] * W ω).prod
        (gaussianReal P[W] Var[W; P].toNNReal) := by
  classical
  have := h.isProbabilityMeasure
  have hWg : HasGaussianLaw W P := h.hasGaussianLaw_eval none
  have hyg (s : S) : HasGaussianLaw (y s) P := h.hasGaussianLaw_eval (some s)
  let Z (s : S) (ω : Ω) : ℝ := y s ω - cov[W, y s; P] / Var[W; P] * W ω
  have hZm (s : S) : AEMeasurable (Z s) P :=
    (hyg s).aemeasurable.sub (hWg.aemeasurable.const_mul _)
  have hZW : IsGaussianProcess (Sum.elim Z fun _ : Unit ↦ W) P := by
    refine h.of_isGaussianProcess fun i ↦ ?_
    rcases i with s | u
    · exact ⟨{none, some s},
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨some s, by simp⟩ -
          (cov[W, y s; P] / Var[W; P]) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨none, by simp⟩,
        fun ω ↦ by simp [Z]⟩
    · exact ⟨{none}, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) ⟨none, by simp⟩,
        fun ω ↦ by simp⟩
  have hc (s : S) : cov[fun ω ↦ cov[W, y s; P] / Var[W; P] * W ω, W; P] = cov[W, y s; P] := by
    rw [covariance_const_mul_left, covariance_self hWg.aemeasurable]
    exact div_mul_cancel_of_imp fun hW ↦ sq_nonpos_iff _ |>.1 <|
      (TauCeti.sq_covariance_le_variance_mul_variance hWg.memLp_two (hyg s).memLp_two).trans_eq
        (mul_eq_zero_of_left hW _)
  have hind := hZW.indepFun_of_covariance_eq_zero hZm (fun _ ↦ hWg.aemeasurable) fun s _ ↦ by
    rw [covariance_fun_sub_left (hyg s).memLp_two (hWg.memLp_two.const_mul _) hWg.memLp_two,
      hc, covariance_comm, sub_self]
  have hind' : IndepFun (fun ω s ↦ Z s ω) W P :=
    hind.comp (ψ := fun w : Unit → ℝ ↦ w ()) measurable_id (measurable_pi_apply _)
  rw [(indepFun_iff_map_prod_eq_prod_map_map (AEMeasurable.of_eval hZm)
    hWg.aemeasurable).1 hind', hWg.map_eq_gaussianReal]

/-- The mean of `φ` over replicas of `μ.tilted (z + w c / V)`, as a function of `w`, has derivative
`V⁻¹ ⟨(∑ r, c (σ r) - n c (τ)) φ(σ)⟩`. -/
private theorem hasDerivAt_integral_pi_tilted_add_mul_div (V : ℝ)
    {c : S → ℝ} {K : ℝ} (hc : ∀ s, |c s| ≤ K) {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M)
    (z : S → ℝ) (w : ℝ) :
    HasDerivAt (fun w ↦ ∫ σ, φ σ ∂Measure.pi fun _ ↦ μ.tilted fun s ↦ z s + w * (c s / V))
      (V⁻¹ • ∫ τ : Option R → S, (∑ r, c (τ (some r)) - Fintype.card R * c (τ none)) •
        φ (fun r ↦ τ (some r)) ∂Measure.pi fun _ ↦ μ.tilted fun s ↦ z s + w * (c s / V)) w := by
  have haK (s : S) : |c s / V| ≤ K / |V| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right (hc s) (abs_nonneg V)
  refine (hasDerivAt_integral_pi_tilted_add_mul (f := z) (t₀ := w)
    StronglyMeasurable.of_discrete.aestronglyMeasurable (.of_forall haK)
    (integrable_of_norm_le hφ)).congr_deriv ?_
  rw [← integral_pi_option_sub_smul haK hφ, ← integral_smul]
  refine integral_congr_ae (.of_forall fun τ ↦ ?_)
  simp only [smul_smul, div_eq_inv_mul, mul_sub, Finset.mul_sum, mul_left_comm]

/-- The integration by parts formula for a mean over replicas of `μ.tilted (z + w c / V)`, where
`w` is Gaussian with variance `V`, and `z` is independent of `w`. -/
private theorem integral_prod_gaussianReal_sub_smul_pi_tilted [CompleteSpace F]
    {ν : Measure (S → ℝ)} [IsFiniteMeasure ν] (m : ℝ) {V : ℝ} (hV : 0 < V)
    {c : S → ℝ} {K : ℝ} (hc : ∀ s, |c s| ≤ K) {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) :
    ∫ p, (p.2 - m) • ∫ σ, φ σ ∂Measure.pi (fun _ ↦ μ.tilted fun s ↦ p.1 s + p.2 * (c s / V))
        ∂ν.prod (gaussianReal m V.toNNReal) =
      ∫ p, ∫ τ : Option R → S, (∑ r, c (τ (some r)) - Fintype.card R * c (τ none)) •
          φ (fun r ↦ τ (some r)) ∂Measure.pi (fun _ ↦ μ.tilted fun s ↦ p.1 s + p.2 * (c s / V))
        ∂ν.prod (gaussianReal m V.toNNReal) := by
  have hd := hasDerivAt_integral_pi_tilted_add_mul_div (μ := μ) V hc hφ
  have hshift : Measurable fun p : (S → ℝ) × ℝ ↦ fun s ↦ p.1 s + p.2 * (c s / V) := by fun_prop
  have hi : Integrable (fun x ↦ x - m) (gaussianReal m V.toNNReal) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl).sub (integrable_const _)
  have h₁ := (hi.comp_snd ν).smul_bdd |M|
    ((stronglyMeasurable_integral_pi_tilted (μ := μ) φ).comp_measurable
      hshift).aestronglyMeasurable (.of_forall fun p ↦ norm_integral_pi_tilted_le _ hφ)
  have h₂ : Integrable (fun p : (S → ℝ) × ℝ ↦ deriv (fun w ↦ ∫ σ, φ σ
      ∂Measure.pi fun _ ↦ μ.tilted fun s ↦ p.1 s + w * (c s / V)) p.2)
      (ν.prod (gaussianReal m V.toNNReal)) := by
    simp only [(hd _ _).deriv]
    exact Integrable.smul _ (.of_bound ((stronglyMeasurable_integral_pi_tilted (μ := μ)
      _).comp_measurable hshift).aestronglyMeasurable _
      (.of_forall fun p ↦ norm_integral_pi_tilted_le _ (norm_sum_sub_card_mul_smul_le hc hφ)))
  have key := TauCeti.Probability.integral_prod_gaussianReal_sub_smul_eq_smul_integral_deriv m
    V.toNNReal _ (fun z w ↦ (hd z w).differentiableAt) h₁ h₂
  simpa only [(hd _ _).deriv, integral_smul, Real.coe_toNNReal _ hV.le,
    smul_inv_smul₀ hV.ne'] using key

/-- **Gaussian integration by parts for a mean over replicas.** Let `W` and the family `y` be
jointly Gaussian, with `c s = cov[W, y s]` bounded, and let `φ` be a bounded function of `n`
replicas of the law `μ.tilted y`. Then `E [(W - E W) ⟨φ⟩] = E ⟨(∑ r, c (σ r) - n c (τ)) φ(σ)⟩`,
where `τ` is one more replica, the coordinate `none`. -/
theorem IsGaussianProcess.integral_sub_smul_integral_pi_tilted {W : Ω → ℝ} {y : S → Ω → ℝ}
    (h : IsGaussianProcess (fun o : Option S ↦ o.elim W y) P) {K M : ℝ}
    (hK : ∀ s, |cov[W, y s; P]| ≤ K) {φ : (R → S) → F} (hφ : ∀ σ, ‖φ σ‖ ≤ M) :
    ∫ ω, (W ω - P[W]) • ∫ σ, φ σ ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P =
      ∫ ω, ∫ τ : Option R → S, (∑ r, cov[W, y (τ (some r)); P] -
          Fintype.card R * cov[W, y (τ none); P]) • φ (fun r ↦ τ (some r))
        ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P := by
  by_cases hF : CompleteSpace F; swap
  · simp [integral_of_not_completeSpace hF]
  have := h.isProbabilityMeasure
  have hWg : HasGaussianLaw W P := h.hasGaussianLaw_eval none
  by_cases hσ : SigmaFinite μ; swap
  · simp only [Measure.tilted_of_not_sigmaFinite hσ, integral_smul_const]
    rw [integral_sub hWg.integrable (integrable_const _)]
    simp [pi_zero_measure]
  have hyg (s : S) : HasGaussianLaw (y s) P := h.hasGaussianLaw_eval (some s)
  set V := Var[W; P]
  rcases eq_or_ne V 0 with hV0 | hV0
  · have hWc : W =ᵐ[P] fun _ ↦ P[W] := ae_eq_integral_of_variance_eq_zero hWg.memLp_two hV0
    have hc (s : S) : cov[W, y s; P] = 0 := sq_nonpos_iff _ |>.1 <|
      (TauCeti.sq_covariance_le_variance_mul_variance hWg.memLp_two (hyg s).memLp_two).trans_eq
        (mul_eq_zero_of_left hV0 _)
    rw [integral_eq_zero_of_ae]
    · simp [hc]
    · filter_upwards [hWc] with ω hω
      simp [hω]
  have hVpos : 0 < V := (variance_nonneg W P).lt_of_ne hV0.symm
  let Z (ω : Ω) (s : S) : ℝ := y s ω - cov[W, y s; P] / V * W ω
  have hZm : AEMeasurable Z P := AEMeasurable.of_eval fun s ↦
    (hyg s).aemeasurable.sub (hWg.aemeasurable.const_mul _)
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZm).2 inferInstance
  have hyZ (ω : Ω) : (fun s ↦ Z ω s + W ω * (cov[W, y s; P] / V)) = (y · ω) := by
    ext s
    simp only [Z]
    ring
  have hshift : Measurable fun p : (S → ℝ) × ℝ ↦ fun s ↦ p.1 s + p.2 * (cov[W, y s; P] / V) := by
    fun_prop
  have hm {ι : Type _} [Fintype ι] (ψ : (ι → S) → F) : StronglyMeasurable fun p : (S → ℝ) × ℝ ↦
      ∫ σ, ψ σ ∂Measure.pi fun _ ↦ μ.tilted fun s ↦ p.1 s + p.2 * (cov[W, y s; P] / V) :=
    (stronglyMeasurable_integral_pi_tilted (μ := μ) ψ).comp_measurable hshift
  have hm' : StronglyMeasurable fun p : (S → ℝ) × ℝ ↦ (p.2 - P[W]) •
      ∫ σ, φ σ ∂Measure.pi fun _ ↦ μ.tilted fun s ↦ p.1 s + p.2 * (cov[W, y s; P] / V) :=
    (measurable_snd.sub_const _).stronglyMeasurable.smul (hm φ)
  have key := integral_prod_gaussianReal_sub_smul_pi_tilted (μ := μ) (ν := P.map Z) P[W] hVpos hK hφ
  rw [← h.map_sub_mul_prodMk,
    integral_map (hZm.prodMk hWg.aemeasurable) hm'.aestronglyMeasurable,
    integral_map (hZm.prodMk hWg.aemeasurable) (hm _).aestronglyMeasurable] at key
  simpa only [hyZ] using key

section Fibers

omit [Countable S] in
/-- In a mean over replicas, the replica `σ r₀` takes the value `s` with the probability `ν {s}`. -/
private theorem measureReal_pi_eval_eq {ν : Measure S} [IsZeroOrProbabilityMeasure ν] (r₀ : R)
    (s : S) : (Measure.pi fun _ : R ↦ ν).real {σ | σ r₀ = s} = ν.real {s} := by
  have : Nonempty R := ⟨r₀⟩
  rcases eq_zero_or_isProbabilityMeasure ν with rfl | hν
  · simp [pi_zero_measure]
  · exact (measurePreserving_eval (fun _ : R ↦ ν) r₀).measureReal_preimage
      (measurableSet_singleton s).nullMeasurableSet

omit [MeasurableSpace S] [Fintype R] [NormedSpace ℝ F] [Countable S]
  [MeasurableSingletonClass S] in
private theorem norm_indicator_le {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) (A : Set (R → S))
    (σ : R → S) : ‖A.indicator φ σ‖ ≤ A.indicator (fun _ ↦ |M|) σ := by
  rw [norm_indicator_eq_indicator_norm]
  exact indicator_le_indicator ((hφ σ).trans (le_abs_self M))

omit [NormedSpace ℝ F] in
/-- The part of a mean over replicas where the replica `σ r₀` has the value `s`. -/
private theorem integral_norm_indicator_le {ν : Measure S} [IsZeroOrProbabilityMeasure ν] (r₀ : R)
    {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) (s : S) :
    ∫ σ, ‖{σ | σ r₀ = s}.indicator φ σ‖ ∂Measure.pi (fun _ : R ↦ ν) ≤ |M| * ν.real {s} := by
  have hA : MeasurableSet {σ : R → S | σ r₀ = s} := .of_discrete
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
    ((integrable_const |M|).indicator hA) (.of_forall (norm_indicator_le hφ _))).trans_eq ?_
  rw [integral_indicator_const _ hA, measureReal_pi_eval_eq, smul_eq_mul, mul_comm]

/-- A mean over replicas is the sum over the values `s` of the replica `σ r₀`. -/
private theorem hasSum_integral_pi_indicator {ν : Measure S} [IsZeroOrProbabilityMeasure ν]
    (r₀ : R) {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) {ξ : S → ℝ}
    (hξ : Summable fun s ↦ |ξ s| * ν.real {s}) :
    HasSum (fun s ↦ ξ s • ∫ σ, {σ | σ r₀ = s}.indicator φ σ ∂Measure.pi (fun _ : R ↦ ν))
      (∫ σ, ξ (σ r₀) • φ σ ∂Measure.pi fun _ : R ↦ ν) := by
  have hi (s : S) : Integrable ({σ : R → S | σ r₀ = s}.indicator φ) (Measure.pi fun _ ↦ ν) :=
    (integrable_of_norm_le hφ).indicator .of_discrete
  have h := hasSum_integral_of_summable_integral_norm (μ := Measure.pi fun _ : R ↦ ν)
    (F := fun s σ ↦ ξ s • {σ | σ r₀ = s}.indicator φ σ) (fun s ↦ (hi s).smul (ξ s)) <| by
      refine (hξ.mul_left |M|).of_nonneg_of_le (fun s ↦ by positivity) fun s ↦ ?_
      simp only [norm_smul, norm_eq_abs, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (integral_norm_indicator_le r₀ hφ s)
        (abs_nonneg _)).trans_eq (by ring)
  simp only [integral_smul] at h
  convert h using 3 with σ
  rw [tsum_eq_single (σ r₀) fun s hs ↦ by simp [hs.symm]]
  simp

/-- The expected mean over replicas is the sum over the values `s` of the replica `σ r₀`. -/
private theorem hasSum_integral_integral_pi_tilted {y : S → Ω → ℝ}
    (hy : ∀ s, AEMeasurable (y s) P) (r₀ : R) {φ : (R → S) → F} {M : ℝ}
    (hφ : ∀ σ, ‖φ σ‖ ≤ M) {ξ : S → Ω → ℝ}
    (hξ : ∀ s, AEStronglyMeasurable (ξ s) P)
    (hi : ∀ s, Integrable (fun ω ↦ |ξ s ω| * (μ.tilted (y · ω)).real {s}) P)
    (hs : Summable fun s ↦ ∫ ω, |ξ s ω| * (μ.tilted (y · ω)).real {s} ∂P) :
    HasSum (fun s ↦ ∫ ω, ξ s ω •
        ∫ σ, {σ | σ r₀ = s}.indicator φ σ ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P)
      (∫ ω, ∫ σ, ξ (σ r₀) ω • φ σ ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P) := by
  have hle (s : S) (ω : Ω) : ‖ξ s ω • ∫ σ, {σ | σ r₀ = s}.indicator φ σ
      ∂Measure.pi (fun _ ↦ μ.tilted (y · ω))‖ ≤ |M| * (|ξ s ω| * (μ.tilted (y · ω)).real {s}) := by
    rw [norm_smul, norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans
      (integral_norm_indicator_le r₀ hφ s)) (abs_nonneg _)
  have hF (s : S) : Integrable (fun ω ↦ ξ s ω • ∫ σ, {σ | σ r₀ = s}.indicator φ σ
      ∂Measure.pi (fun _ ↦ μ.tilted (y · ω))) P :=
    ((hi s).const_mul |M|).mono' ((hξ s).smul ((stronglyMeasurable_integral_pi_tilted _
      ).aestronglyMeasurable.comp_aemeasurable (AEMeasurable.of_eval hy)))
      (.of_forall (hle s))
  have h := hasSum_integral_of_summable_integral_norm hF <|
    (hs.mul_left |M|).of_nonneg_of_le (fun s ↦ by positivity) fun s ↦ by
      rw [← integral_const_mul]
      exact integral_mono (hF s).norm ((hi s).const_mul _) (hle s)
  convert h using 1
  refine integral_congr_ae ?_
  filter_upwards [ae_summable_of_summable_integral (fun s ↦ .of_forall fun ω ↦ by positivity) hi hs]
    with ω hω
  exact (hasSum_integral_pi_indicator r₀ hφ hω).tsum_eq.symm

end Fibers

omit [Countable S] in
/-- The mass of `s` under `μ.tilted f` is at most `μ {s} / μ {a} * exp (f s - f a)`. -/
private theorem measureReal_tilted_singleton_le (f : S → ℝ) {a : S} (ha : μ.real {a} ≠ 0) (s : S) :
    (μ.tilted f).real {s} ≤ μ.real {s} / μ.real {a} * exp (f s - f a) := by
  have _ : 0 < μ.real {a} := measureReal_nonneg.lt_of_ne ha.symm
  by_cases hf : Integrable (fun s ↦ exp (f s)) μ; swap
  · rw [tilted_of_not_integrable hf]
    simp only [measureReal_zero, Pi.zero_apply]
    positivity
  have hZ : μ.real {a} * exp (f a) ≤ ∫ s, exp (f s) ∂μ := by
    have h := setIntegral_le_integral (s := {a}) hf (.of_forall fun _ ↦ (exp_pos _).le)
    rwa [integral_singleton, smul_eq_mul] at h
  rw [measureReal_def, TauCeti.tilted_singleton, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (exp_pos _).le (integral_nonneg fun _ ↦ (exp_pos _).le)),
    ← measureReal_def]
  calc exp (f s) / (∫ x, exp (f x) ∂μ) * μ.real {s}
      ≤ exp (f s) / (μ.real {a} * exp (f a)) * μ.real {s} := by gcongr
    _ = _ := by rw [exp_sub]; field_simp

/-- For jointly Gaussian `X`, `Y` and `Z`, a bound of `E[|X - E X| exp (Y - Z)]` by the means and
variances. -/
private theorem integral_abs_sub_mul_exp_sub_le {X Y Z : Ω → ℝ}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P)
    (hYZ : HasGaussianLaw (fun ω ↦ Y ω - Z ω) P) {v : ℝ}
    (hXv : Var[X; P] ≤ v) (hYv : Var[Y; P] ≤ v) (hZv : Var[Z; P] ≤ v) :
    Integrable (fun ω ↦ |X ω - P[X]| * exp (Y ω - Z ω)) P ∧
      ∫ ω, |X ω - P[X]| * exp (Y ω - Z ω) ∂P ≤ exp (P[Y] - P[Z]) * ((v + exp (8 * v)) / 2) := by
  have := hYZ.isProbabilityMeasure
  set m := P[Y] - P[Z]
  have hmD : P[fun ω ↦ Y ω - Z ω] = m :=
    integral_sub (hY.integrable one_le_two) (hZ.integrable one_le_two)
  have hD : Var[fun ω ↦ Y ω - Z ω; P] ≤ 4 * v :=
    (TauCeti.variance_sub_le_two_mul_add hY hZ).trans (by linarith)
  have hg : HasGaussianLaw (fun ω ↦ 2 * (Y ω - Z ω)) P := by
    simpa using hYZ.map_fun ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have hsq : Integrable (fun ω ↦ (X ω - P[X]) ^ 2) P := (hX.sub (memLp_const _)).integrable_sq
  have hexp : Integrable (fun ω ↦ exp (2 * (Y ω - Z ω))) P := by
    simpa using hYZ.integrable_exp_mul_gaussianReal 2
  have hI : Integrable (fun ω ↦ exp m * (((X ω - P[X]) ^ 2 +
      exp (-(2 * m)) * exp (2 * (Y ω - Z ω))) / 2)) P :=
    ((hsq.add (hexp.const_mul _)).div_const 2).const_mul _
  have hle (ω : Ω) : |X ω - P[X]| * exp (Y ω - Z ω) ≤ exp m * (((X ω - P[X]) ^ 2 +
      exp (-(2 * m)) * exp (2 * (Y ω - Z ω))) / 2) := by
    have e1 : exp (Y ω - Z ω) = exp m * exp (Y ω - Z ω - m) := by rw [← exp_add]; ring_nf
    have e2 : exp (-(2 * m)) * exp (2 * (Y ω - Z ω)) = exp (Y ω - Z ω - m) ^ 2 := by
      rw [sq, ← exp_add, ← exp_add]
      ring_nf
    rw [e1, e2, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos m).le
    nlinarith [sq_nonneg (|X ω - P[X]| - exp (Y ω - Z ω - m)), sq_abs (X ω - P[X])]
  have hm1 : AEStronglyMeasurable (fun ω ↦ |X ω - P[X]| * exp (Y ω - Z ω)) P :=
    (hX.aestronglyMeasurable.sub aestronglyMeasurable_const).norm.mul
      (continuous_exp.comp_aestronglyMeasurable (hY.sub hZ).aestronglyMeasurable)
  have hi := hI.mono' hm1 (.of_forall fun ω ↦ by
    rw [norm_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨hi, (integral_mono hi hI hle).trans ?_⟩
  have hE : ∫ ω, exp (2 * (Y ω - Z ω)) ∂P =
      exp (2 * m + 2 ^ 2 * Var[fun ω ↦ Y ω - Z ω; P] / 2) := by
    rw [hg.integral_exp, integral_const_mul, hmD, variance_const_mul]
  rw [integral_const_mul, integral_div, integral_add hsq (hexp.const_mul _),
    ← variance_eq_integral hX.aemeasurable]
  rw [integral_const_mul, hE, ← exp_add]
  gcongr
  linarith

/-- The expected mean of `|x s - E x s|` is finite: its series over `s` converges. -/
private theorem summable_integral_abs_sub_mul_tilted {x y : S → Ω → ℝ}
    (hxy : IsGaussianProcess (Sum.elim x y) P) {v : ℝ} (hx : ∀ s, Var[x s; P] ≤ v)
    (hy : ∀ s, Var[y s; P] ≤ v) (hμ : Integrable (fun s ↦ exp (P[y s])) μ) :
    Summable fun s ↦ ∫ ω, |x s ω - P[x s]| * (μ.tilted (y · ω)).real {s} ∂P := by
  have := hxy.isProbabilityMeasure
  have hxg (s : S) : HasGaussianLaw (x s) P := hxy.hasGaussianLaw_eval (Sum.inl s)
  have hyg (s : S) : HasGaussianLaw (y s) P := hxy.hasGaussianLaw_eval (Sum.inr s)
  by_cases h0 : ∀ a, μ.real {a} = 0
  · have : SigmaFinite μ := Measure.sigmaFinite_of_integrable_exp hμ
    have : μ = 0 := ext_iff_measureReal_singleton.2 fun a ↦ by simp [h0]
    simp [this, summable_zero]
  push Not at h0
  obtain ⟨a, ha⟩ := h0
  have hsum : Summable fun s ↦ μ.real {s} * exp (P[y s]) := by
    refine summable_of_sum_le (c := ∫ s, exp (P[y s]) ∂μ) (fun s ↦ by positivity) fun u ↦ ?_
    have h := setIntegral_le_integral (s := (u : Set S)) hμ (.of_forall fun _ ↦ (exp_pos _).le)
    rw [setIntegral_finset _ hμ.integrableOn] at h
    simpa only [smul_eq_mul] using h
  refine (hsum.mul_right (exp (-P[y a]) * ((v + exp (8 * v)) / 2) / μ.real {a})).of_nonneg_of_le
    (fun s ↦ by positivity) fun s ↦ ?_
  obtain ⟨hi, hle⟩ := integral_abs_sub_mul_exp_sub_le (hxg s).memLp_two (hyg s).memLp_two
    (hyg a).memLp_two (hxy.comp_right Sum.inr).hasGaussianLaw_fun_sub (hx s) (hy s) (hy a)
  calc ∫ ω, |x s ω - P[x s]| * (μ.tilted (y · ω)).real {s} ∂P
      ≤ ∫ ω, μ.real {s} / μ.real {a} * (|x s ω - P[x s]| * exp (y s ω - y a ω)) ∂P := by
        refine integral_mono_of_nonneg (.of_forall fun ω ↦ by positivity) (hi.const_mul _)
          (.of_forall fun ω ↦ ?_)
        simp only
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (measureReal_tilted_singleton_le _ ha s) (abs_nonneg _)
    _ ≤ μ.real {s} / μ.real {a} * (exp (P[y s] - P[y a]) * ((v + exp (8 * v)) / 2)) := by
        rw [integral_const_mul]
        gcongr
    _ = _ := by rw [sub_eq_add_neg, exp_add]; ring

/-- The probability of `s` under `μ.tilted (y · ω)` is integrable, and the expectations are
summable. -/
private theorem integrable_and_summable_tilted_singleton [IsFiniteMeasure P]
    {y : S → Ω → ℝ} (hy : ∀ s, AEMeasurable (y s) P) :
    (∀ s, Integrable (fun ω ↦ (μ.tilted (y · ω)).real {s}) P) ∧
      Summable fun s ↦ ∫ ω, (μ.tilted (y · ω)).real {s} ∂P := by
  have hi (s : S) : Integrable (fun ω ↦ (μ.tilted (y · ω)).real {s}) P := by
    have hm : Measurable fun f : S → ℝ ↦ (μ.tilted f).real {s} := by
      by_cases hσ : SigmaFinite μ
      · exact ((Measure.measurable_coe (measurableSet_singleton s)).comp (μ.measurable_tilted
          (measurable_from_prod_countable_left measurable_pi_apply))).ennreal_toReal
      · simp [Measure.tilted_of_not_sigmaFinite hσ]
    refine .of_bound (hm.comp_aemeasurable (AEMeasurable.of_eval hy)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)
    rw [norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  refine ⟨hi, summable_of_sum_le (c := P.real univ) (fun s ↦ integral_nonneg fun _ ↦
    measureReal_nonneg) fun u ↦ ?_⟩
  rw [← integral_finsetSum _ fun s _ ↦ hi s]
  simp only [sum_measureReal_singleton]
  exact (integral_mono_of_nonneg (.of_forall fun _ ↦ measureReal_nonneg)
    (integrable_const 1) (.of_forall fun _ ↦ measureReal_le_one)).trans_eq (by simp)

/-- The formula of `IsGaussianProcess.integral_integral_pi_tilted_sub_smul`, restricted to
`σ r₀ = s`. -/
private theorem integral_sub_smul_integral_pi_tilted_indicator {x y : S → Ω → ℝ}
    (hxy : IsGaussianProcess (Sum.elim x y) P) {v : ℝ} (hcov : ∀ s t, |cov[x s, y t; P]| ≤ v)
    (r₀ : R) {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) (s : S) :
    ∫ ω, (x s ω - P[x s]) • ∫ σ, {σ | σ r₀ = s}.indicator φ σ
        ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P =
      ∫ ω, ∫ τ : Option R → S, {τ | τ (some r₀) = s}.indicator (fun τ ↦
          (∑ r, cov[x (τ (some r₀)), y (τ (some r)); P] -
            Fintype.card R * cov[x (τ (some r₀)), y (τ none); P]) • φ (fun r ↦ τ (some r))) τ
        ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P := by
  have hproc : IsGaussianProcess (fun o : Option S ↦ o.elim (x s) y) P := by
    convert hxy.comp_right (fun o : Option S ↦ o.elim (Sum.inl s) Sum.inr) using 1
    ext o
    cases o <;> rfl
  rw [hproc.integral_sub_smul_integral_pi_tilted (hcov s)
    (fun σ ↦ (norm_indicator_le hφ _ σ).trans (indicator_le_self' (fun _ _ ↦ abs_nonneg M) σ))]
  refine integral_congr_ae (.of_forall fun ω ↦ integral_congr_ae (.of_forall fun τ ↦ ?_))
  by_cases hτ : τ (some r₀) = s <;> simp [hτ]

/-- The left side of `IsGaussianProcess.integral_integral_pi_tilted_sub_smul` is the sum over the
values `s` of the replica `σ r₀`. -/
private theorem hasSum_integral_sub_smul_pi_tilted {x y : S → Ω → ℝ}
    (hxy : IsGaussianProcess (Sum.elim x y) P) {v : ℝ} (hx : ∀ s, Var[x s; P] ≤ v)
    (hy : ∀ s, Var[y s; P] ≤ v) (hμ : Integrable (fun s ↦ exp (P[y s])) μ)
    (r₀ : R) {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) :
    HasSum (fun s ↦ ∫ ω, (x s ω - P[x s]) • ∫ σ, {σ | σ r₀ = s}.indicator φ σ
        ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P)
      (∫ ω, ∫ σ, (x (σ r₀) ω - P[x (σ r₀)]) • φ σ ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P) := by
  have := hxy.isProbabilityMeasure
  have hym (s : S) : AEMeasurable (y s) P := (hxy.hasGaussianLaw_eval (Sum.inr s)).aemeasurable
  have hxm (s : S) : Integrable (fun ω ↦ x s ω - P[x s]) P :=
    (hxy.hasGaussianLaw_eval (Sum.inl s)).integrable.sub (integrable_const _)
  have hxi (s : S) : Integrable (fun ω ↦ |x s ω - P[x s]| * (μ.tilted (y · ω)).real {s}) P :=
    (hxm s).abs.mul_bdd (c := 1)
      ((integrable_and_summable_tilted_singleton hym).1 s).aestronglyMeasurable <|
      .of_forall fun ω ↦ by
        rw [norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
  have hs := summable_integral_abs_sub_mul_tilted hxy hx hy hμ
  refine hasSum_integral_integral_pi_tilted hym r₀ hφ (ξ := fun s ω ↦ x s ω - P[x s])
    (fun s ↦ (hxm s).aestronglyMeasurable) hxi ?_
  exact hs

/-- The expected mean of a bounded function of the replicas is the sum over the values `s` of the
replica `σ r₀`. -/
private theorem hasSum_integral_pi_tilted_of_bounded [IsFiniteMeasure P]
    {y : S → Ω → ℝ} (hy : ∀ s, AEMeasurable (y s) P) (r₀ : R) {φ : (R → S) → F} {M : ℝ}
    (hφ : ∀ σ, ‖φ σ‖ ≤ M) :
    HasSum (fun s ↦ ∫ ω, ∫ σ, {σ | σ r₀ = s}.indicator φ σ
        ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P)
      (∫ ω, ∫ σ, φ σ ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P) := by
  obtain ⟨hi, hs⟩ := integrable_and_summable_tilted_singleton (μ := μ) hy
  simpa only [one_smul] using hasSum_integral_integral_pi_tilted hy r₀ hφ
    (ξ := fun _ _ ↦ (1 : ℝ)) (fun _ ↦ aestronglyMeasurable_const)
    (by simpa only [abs_one, one_mul] using hi) (by simpa only [abs_one, one_mul] using hs)

/-- **Gaussian integration by parts for replicas.** Let `x` and `y` be jointly Gaussian fields on a
countable set, with variances at most `v`, and let `φ` be a bounded function of `n` replicas of the
law `μ.tilted y`. Then
`E ⟨(x (σ r₀) - E x (σ r₀)) φ(σ)⟩ = E ⟨(∑ r, C(σ r₀, σ r) - n C(σ r₀, τ)) φ(σ)⟩`,
where `C(s, t) = cov[x s, y t]` and `τ` is one more replica, the coordinate `none`. -/
theorem IsGaussianProcess.integral_integral_pi_tilted_sub_smul {x y : S → Ω → ℝ}
    (hxy : IsGaussianProcess (Sum.elim x y) P) {v : ℝ} (hx : ∀ s, Var[x s; P] ≤ v)
    (hy : ∀ s, Var[y s; P] ≤ v) (r₀ : R) {φ : (R → S) → F} {M : ℝ} (hφ : ∀ σ, ‖φ σ‖ ≤ M) :
    ∫ ω, ∫ σ, (x (σ r₀) ω - P[x (σ r₀)]) • φ σ ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P =
      ∫ ω, ∫ τ : Option R → S, (∑ r, cov[x (τ (some r₀)), y (τ (some r)); P] -
          Fintype.card R * cov[x (τ (some r₀)), y (τ none); P]) • φ (fun r ↦ τ (some r))
        ∂Measure.pi (fun _ ↦ μ.tilted (y · ω)) ∂P := by
  have := hxy.isProbabilityMeasure
  have hxg (s : S) : HasGaussianLaw (x s) P := hxy.hasGaussianLaw_eval (Sum.inl s)
  have hyg (s : S) : HasGaussianLaw (y s) P := hxy.hasGaussianLaw_eval (Sum.inr s)
  by_cases hμ : Integrable (fun s ↦ exp P[y s]) μ; swap
  · -- the tilted measures are almost surely zero
    have hdev (s : S) : ∫ ω, |y s ω - P[y s]| ∂P ≤ √v :=
      (TauCeti.integral_abs_sub_integral_le_sqrt_variance (hyg s).memLp_two).trans
        (sqrt_le_sqrt (hy s))
    have h0 := measure_eq_zero_iff_ae_notMem.1 (not_not.1
      (mt (integrable_exp_of_integral_abs_sub_le (fun s ↦ (hyg s).integrable) hdev) hμ))
    have : Nonempty R := ⟨r₀⟩
    rw [integral_eq_zero_of_ae, integral_eq_zero_of_ae] <;>
      filter_upwards [h0] with ω hω <;>
      simp [tilted_of_not_integrable hω, pi_zero_measure]
  have hcov (s t : S) : |cov[x s, y t; P]| ≤ v := by
    linarith [TauCeti.abs_covariance_le_add_variance (hxg s).memLp_two (hyg t).memLp_two, hx s,
      hy t]
  -- both sides are sums over the value `s` of the replica `σ r₀`
  refine (hasSum_integral_sub_smul_pi_tilted hxy hx hy hμ r₀ hφ).unique ?_
  simp only [integral_sub_smul_integral_pi_tilted_indicator hxy hcov r₀ hφ]
  exact hasSum_integral_pi_tilted_of_bounded (fun s ↦ (hyg s).aemeasurable) (some r₀)
    fun τ ↦ norm_sum_sub_card_mul_smul_le (c := fun s ↦ cov[x (τ (some r₀)), y s; P]) (hcov _) hφ τ

/-- **Gaussian integration by parts for one replica.** This is the case `φ = 1` of
`ProbabilityTheory.IsGaussianProcess.integral_integral_pi_tilted_sub_smul` for one replica:
`E ⟨x - E x⟩ = E ⟨C(s, s) - C(s, t)⟩`, where `s` and `t` are independent under `⟨·⟩`, and
`C(s, t) = cov[x s, y t]`. -/
theorem IsGaussianProcess.integral_integral_tilted_sub {x y : S → Ω → ℝ}
    (hxy : IsGaussianProcess (Sum.elim x y) P) {v : ℝ} (hx : ∀ s, Var[x s; P] ≤ v)
    (hy : ∀ s, Var[y s; P] ≤ v) :
    ∫ ω, ∫ s, (x s ω - P[x s]) ∂μ.tilted (y · ω) ∂P =
      ∫ ω, ∫ p : S × S, (cov[x p.1, y p.1; P] - cov[x p.1, y p.2; P])
        ∂(μ.tilted (y · ω)).prod (μ.tilted (y · ω)) ∂P := by
  have h := hxy.integral_integral_pi_tilted_sub_smul (μ := μ) hx hy () (φ := fun _ ↦ (1 : ℝ))
    (M := 1) (by simp)
  have h1 (ω : Ω) := TauCeti.integral_pi_unique (ι := Unit) (μ.tilted (y · ω))
    fun s ↦ x s ω - P[x s]
  have h2 (ω : Ω) := TauCeti.integral_pi_option_unique (ι := Unit) (μ.tilted (y · ω))
    fun s t ↦ cov[x s, y s; P] - cov[x s, y t; P]
  simpa [h1, h2] using h

end ProbabilityTheory
