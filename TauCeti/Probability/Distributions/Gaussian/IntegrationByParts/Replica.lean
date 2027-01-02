/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Domination
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Integral.Tilted.Deriv
import TauCeti.MeasureTheory.Integral.Tilted.Pi
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Gaussian.Conditional.Process
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic
import TauCeti.Probability.Distributions.Gaussian.IsGaussianProcess.Tilted
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.Moments.Covariance.Sum
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.RandomField.IntegrableExp

/-!
# Gaussian integration by parts for replicas

Let `S` be a countable set with a measure `μ`, and let `(x, y)` be a pair of jointly Gaussian fields
on `S`, whose variances are uniformly bounded. The field `y` tilts `μ`: let `⟨·⟩` be the mean under independent samples ("replicas")
`σ r`, `r : R`, of the random law `μ.tilted y`, which is proportional to `exp (y s) dμ(s)`. For a
bounded function `φ` of `n` replicas, this file proves

`E ⟨(x (σ r₀) - E x (σ r₀)) φ(σ)⟩ = E ⟨(∑ r, C(σ r₀, σ r) - n C(σ r₀, τ)) φ(σ)⟩`,

where `C(s, t) = cov[x s, y t]` and `τ` is one more replica. In spin glass theory, where `y` is the
energy, this formula turns Gibbs means of energies into Gibbs means of overlaps.

The means under `⟨·⟩` are integrals over `Measure.pi fun _ : R ↦ μ.tilted (y · ω)`, and the
additional replica is `none : Option R`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.integral_sub_smul_integral_pi_tilted`: the formula for
  `E [(W - E W) ⟨φ⟩]`, where `W` is a real variable, jointly Gaussian with `y`,
  whose covariances with the `y s` are bounded.
* `ProbabilityTheory.IsGaussianProcess.integral_integral_pi_tilted_sub_smul`: the formula above.
* `ProbabilityTheory.IsGaussianProcess.integral_integral_tilted_sub`: its case `φ = 1` for one
  replica, `E ⟨x - E x⟩ = E ⟨C(s, s) - C(s, t)⟩`.

## Implementation notes

The usual proof treats finite `S` by the multivariate integration by parts formula, and passes to
the limit for countable `S`. We argue directly. Write `y = Z + a W` with `Z` independent of `W`
(`ProbabilityTheory.IsGaussianProcess.map_sub_mul_prodMk`).
Given `Z`, the mean `⟨φ⟩` is a differentiable function of the real variable `W`, whose derivative is
`MeasureTheory.AEStronglyMeasurable.hasDerivAt_integral_pi_tilted_add_mul`, so the integration by
parts formula for one Gaussian variable suffices. The formula for `x (σ r₀)` is the sum over `s` of the formulas for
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
  set ν := μ.tilted fun s ↦ z s + w * (c s / V)
  have hi : Integrable φ (Measure.pi fun _ ↦ ν) :=
    .of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable M (.of_forall hφ)
  have hci : Integrable (fun s ↦ c s / V) ν :=
    .of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable _ (.of_forall haK)
  have hm : AEStronglyMeasurable (fun s ↦ c s / V) μ :=
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  refine (hm.hasDerivAt_integral_pi_tilted_add_mul (f := z) (t₀ := w) (.of_forall haK)
    hi).congr_deriv ?_
  have hsum (σ : R → S) : ‖∑ r, c (σ r) / V‖ ≤ Fintype.card R * (K / |V|) :=
    (norm_sum_le_of_le _ fun r _ ↦ haK (σ r)).trans_eq (by simp)
  rw [← hci.integral_pi_option_sub_smul hi (hi.bdd_smul _
    StronglyMeasurable.of_discrete.aestronglyMeasurable (.of_forall hsum)), ← integral_smul]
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
      hshift).aestronglyMeasurable (.of_forall fun p ↦
      norm_integral_le_abs_of_norm_le_const (.of_forall hφ))
  have h₂ : Integrable (fun p : (S → ℝ) × ℝ ↦ deriv (fun w ↦ ∫ σ, φ σ
      ∂Measure.pi fun _ ↦ μ.tilted fun s ↦ p.1 s + w * (c s / V)) p.2)
      (ν.prod (gaussianReal m V.toNNReal)) := by
    simp only [(hd _ _).deriv]
    exact Integrable.smul _ (.of_bound ((stronglyMeasurable_integral_pi_tilted (μ := μ)
      _).comp_measurable hshift).aestronglyMeasurable _
      (.of_forall fun p ↦ norm_integral_le_abs_of_norm_le_const
        (.of_forall (norm_sum_sub_card_mul_smul_le hc hφ))))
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
    simp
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
    fun σ ↦ (norm_indicator_le_norm_self _ _).trans (hφ σ)]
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
  have hxm' (s : S) : AEMeasurable (x s) P := (hxy.hasGaussianLaw_eval (Sum.inl s)).aemeasurable
  have hxm (s : S) : Integrable (fun ω ↦ x s ω - P[x s]) P :=
    (hxy.hasGaussianLaw_eval (Sum.inl s)).integrable.sub (integrable_const _)
  have hxi (s : S) : Integrable (fun ω ↦ |x s ω - P[x s]| * (μ.tilted (y · ω)).real {s}) P :=
    (hxm s).abs.mul_bdd (c := 1)
      (integrable_measureReal_tilted_singleton hym s).aestronglyMeasurable <|
      .of_forall fun ω ↦ by
        rw [norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
  have hs := (hxy.comp_right Sum.inr).summable_integral_abs_mul_tilted
    (X := fun s ω ↦ x s ω - P[x s])
    (fun s ↦ (hxy.hasGaussianLaw_eval (Sum.inl s)).memLp_two.sub (memLp_const _))
    (fun s ↦ (variance_eq_integral (hxm' s)).symm.trans_le (hx s)) hy hμ
  exact hasSum_integral_integral_pi_tilted hym r₀ hφ (fun s ↦ (hxm s).aestronglyMeasurable) hxi hs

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
      simp [tilted_of_not_integrable hω]
  have hcov (s t : S) : |cov[x s, y t; P]| ≤ v := by
    linarith [TauCeti.abs_covariance_le_add_variance (hxg s).memLp_two (hyg t).memLp_two, hx s,
      hy t]
  -- both sides are sums over the value `s` of the replica `σ r₀`
  refine (hasSum_integral_sub_smul_pi_tilted hxy hx hy hμ r₀ hφ).unique ?_
  simp only [integral_sub_smul_integral_pi_tilted_indicator hxy hcov r₀ hφ]
  exact hasSum_integral_integral_pi_tilted_of_bounded (fun s ↦ (hyg s).aemeasurable) (some r₀)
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
  have h1 (ω : Ω) := Measure.integral_pi_unique (ι := Unit) (μ.tilted (y · ω))
    fun s ↦ x s ω - P[x s]
  have h2 (ω : Ω) := Measure.integral_pi_option_unique (ι := Unit) (μ.tilted (y · ω))
    fun s t ↦ cov[x s, y s; P] - cov[x s, y t; P]
  simpa [h1, h2] using h

end ProbabilityTheory
