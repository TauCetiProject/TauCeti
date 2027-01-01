/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Group.SeparationQuotient
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Normed.Module.Seminorm.Basic
import TauCeti.Data.Finset.Lattice.Fold
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Gaussian.Integrable
import TauCeti.Probability.Distributions.Gaussian.Maximum
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.Rademacher.Norm
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Expected norms and seminorms of Gaussian vector sums

Let `g i` be independent centered real Gaussian random variables and `v i` fixed vectors in a real
vector space `E` carrying a seminorm `p`. Because each `g i` is symmetric, the tuple `(η i * g i)`
has the same joint law as `(g i)` for every deterministic sign vector `η` with `|η i| = 1`
(`ProbabilityTheory.iIndepFun.hasLaw_pi_mul_gaussianReal_of_abs_eq_one`).
Introducing an independent Rademacher tuple, swapping the expectations by Fubini's theorem, and
applying the Rademacher convexity inequality pointwise gives the unconditional lower bound

`∫ ω, sup_i |g i ω| * p (v i) ∂P ≤ ∫ ω, p (∑ i, g i ω • v i) ∂P`.

When the `g i` are standard Gaussian and every `p (v i) ≥ c ≥ 0`, combining this inequality with
the expected-maximum estimate `√(log m) / 2 ≤ 𝔼 max_i |g i|` from
`TauCeti.Probability.Distributions.Gaussian.Maximum`, used in this file only with the weaker
constant `1 / 32`, yields

`c * √(log m) / 32 ≤ ∫ ω, p (∑ i, g i ω • v i) ∂P`,

and hence `c * √(log (finrank ℝ E)) / 32 ≤ ∫ x, p x ∂stdGaussian E` whenever `E` admits an
orthonormal basis on which `p` is bounded below by `c`. Specializing `p` to `normSeminorm` or to
`(normSeminorm ℝ F).comp T` gives the corresponding norm estimates without requiring completeness or
finite-dimensionality of the target space.

## Main results

* `ProbabilityTheory.IsGaussian.memLp_seminorm`: a continuous seminorm on a separable real Banach
  space has finite moments of every finite order under a Gaussian measure.
* `ProbabilityTheory.IsGaussian.memLp_comp_seminorm_of_norm_le`,
  `ProbabilityTheory.IsGaussian.integrable_comp_seminorm_of_norm_le`: so does a function of
  polynomial growth of such a seminorm, provided that the composition is almost everywhere strongly
  measurable.
* `ProbabilityTheory.IsGaussian.integrable_prod_one_add_seminorm_pow`: a polynomial in the sum of
  the seminorms of two independent Gaussian samples is integrable, and so is a function that it
  dominates (`ProbabilityTheory.IsGaussian.integrable_prod_of_norm_le_mul_one_add_seminorm_pow`).
* `ProbabilityTheory.IsGaussian.integrable_seminorm_smul_comp_seminorm_of_hasDerivWithinAt`: if a
  function on `[0, ∞)` has a derivative `G'` of polynomial growth, then `p • G' ∘ p` is integrable,
  without a measurability assumption.
* `Seminorm.integral_sup'_mul_seminorm_le_integral_seminorm_sum_smul_gaussianReal`:
  expected seminorm of a centered Gaussian sum bounds the expected maximum summand seminorm.
* `Seminorm.mul_sqrt_log_card_div_le_integral_seminorm_sum_smul_gaussianReal`:
  logarithmic lower bound `c * √(log m) / 32` for standard Gaussian sums.
* `Seminorm.mul_sqrt_log_finrank_div_le_integral_seminorm_stdGaussian`: logarithmic
  lower bound for the standard Gaussian expectation of a seminorm on a finite-dimensional inner
  product space.
* `LinearMap.mul_sqrt_log_finrank_div_le_integral_norm_comp_stdGaussian`: logarithmic lower
  bound for the standard Gaussian expected norm of a linear map.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, §13.3.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators NNReal

section Integrability

variable {Ω ι E F : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : ι → Ω → ℝ}
  {μ : ι → ℝ} {σ : ι → ℝ≥0}

namespace Finset

/-- A finite Gaussian linear combination of fixed vectors in a normed space is integrable, even
without completeness or independence. -/
theorem integrable_sum_smul_gaussianReal [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (v : ι → E)
    (hlaw : ∀ i ∈ s, HasLaw (g i) (gaussianReal (μ i) (σ i)) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω • v i) P :=
  integrable_finsetSum s fun i hi ↦
    ((hlaw i hi).integrable IsGaussian.integrable_id).smul_const (v i)

end Finset

namespace ProbabilityTheory.IsGaussian

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] {μ : Measure E} [IsGaussian μ]
  {p : Seminorm ℝ E}

/-- If `G` has polynomial growth on `[0, ∞)` and `p` is a continuous seminorm, then `G ∘ p` has
moments of every finite order for a Gaussian measure, provided it is almost everywhere strongly
measurable. -/
theorem memLp_comp_seminorm_of_norm_le (hp : Continuous p) {G : ℝ → F}
    (hG : AEStronglyMeasurable (fun x ↦ G (p x)) μ) {C : ℝ} {m : ℕ}
    (hGC : ∀ t, 0 ≤ t → ‖G t‖ ≤ C * (1 + t) ^ m) {q : ENNReal} (hq : q ≠ ⊤) :
    MemLp (fun x ↦ G (p x)) q μ := by
  obtain ⟨B, hB, hpB⟩ := p.bound_of_continuous_normedSpace hp
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hGC 0 le_rfl)
  refine hasGaussianLaw_id.memLp_comp_of_norm_le (g := fun x ↦ G (p x)) hG
    (C := C * (1 + B) ^ m) (m := m) (fun x ↦ ?_) hq
  have h0 := apply_nonneg p x
  refine (hGC _ h0).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  nlinarith [hpB x, norm_nonneg x]

/-- If `G` has polynomial growth on `[0, ∞)` and `p` is a continuous seminorm, then `G ∘ p` is
integrable for a Gaussian measure, provided it is almost everywhere strongly measurable. -/
theorem integrable_comp_seminorm_of_norm_le (hp : Continuous p) {G : ℝ → F}
    (hG : AEStronglyMeasurable (fun x ↦ G (p x)) μ) {C : ℝ} {m : ℕ}
    (hGC : ∀ t, 0 ≤ t → ‖G t‖ ≤ C * (1 + t) ^ m) : Integrable (fun x ↦ G (p x)) μ :=
  memLp_one_iff_integrable.1 (memLp_comp_seminorm_of_norm_le hp hG hGC ENNReal.one_ne_top)

/-- Let `G` be differentiable on `[0, ∞)`, from the right at `0`, with a derivative `G'` of
polynomial growth, and let `p` be a continuous seminorm. Then `p • G' ∘ p` is integrable for a
Gaussian measure. It is measurable because `G'` is a derivative. -/
theorem integrable_seminorm_smul_comp_seminorm_of_hasDerivWithinAt [NormedSpace ℝ F]
    (hp : Continuous p) {G G' : ℝ → F}
    (hG : ∀ t, 0 ≤ t → HasDerivWithinAt G (G' t) (Set.Ici 0) t) {C : ℝ} {n : ℕ}
    (hG' : ∀ t, 0 ≤ t → ‖G' t‖ ≤ C * (1 + t) ^ n) : Integrable (fun x ↦ p x • G' (p x)) μ := by
  have hGc : ContinuousOn G (Set.Ici 0) := HasDerivWithinAt.continuousOn hG
  -- `G' ∘ p` is the limit of the difference quotients of `G` at `p x`, which are continuous in `x`.
  have hm : AEStronglyMeasurable (fun x ↦ G' (p x)) μ := by
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun (k : ℕ) x ↦ slope G (p x) (p x + 1 / ((k : ℝ) + 1))) (fun k ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · have hk : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
      have h1 : ContinuousOn (fun t ↦ G (t + 1 / ((k : ℝ) + 1))) (Set.Ici 0) :=
        hGc.comp (by fun_prop) fun t ht ↦ add_nonneg ht hk
      simp only [slope_def_module, add_sub_cancel_left]
      exact (((h1.comp_seminorm hp).sub (hGc.comp_seminorm hp)).const_smul _).aestronglyMeasurable
    · have h0 := apply_nonneg p x
      refine ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).1
        ((hG _ h0).mono (Set.Ioi_subset_Ici h0))).comp
          (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun k ↦ lt_add_of_pos_right _ (by positivity)⟩)
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (p x)
  refine integrable_comp_seminorm_of_norm_le (m := n + 1) (C := C) hp (G := fun t ↦ t • G' t)
    (hp.aestronglyMeasurable.smul hm) fun t ht ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg ht, pow_succ', mul_left_comm]
  exact mul_le_mul (by linarith) (hG' t ht) (norm_nonneg _) (by linarith)

variable (μ) in
/-- A continuous seminorm on a separable real Banach space has finite moments of every finite order
under a Gaussian measure. -/
theorem memLp_seminorm (hp : Continuous p) {q : ENNReal} (hq : q ≠ ⊤) : MemLp p q μ :=
  memLp_comp_seminorm_of_norm_le hp (G := id) (C := 1) (m := 1) hp.aestronglyMeasurable
    (fun t ht ↦ by simp [abs_of_nonneg ht]) hq

/-- The powers of a continuous seminorm are integrable for a Gaussian measure. -/
theorem integrable_seminorm_pow (hp : Continuous p) (n : ℕ) : Integrable (fun x ↦ p x ^ n) μ := by
  simpa only [Real.norm_of_nonneg (apply_nonneg p _)] using
    (memLp_seminorm μ hp (ENNReal.natCast_ne_top n)).integrable_norm_pow'

section Prod

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D] {ν : Measure D} [IsGaussian ν]
  {q : Seminorm ℝ D}

/-- Let `x` and `y` be independent Gaussian samples, possibly in different spaces, and let `p` and
`q` be continuous seminorms on these spaces. Then `(1 + (p x + q y)) ^ k` is integrable for every
natural number `k`. -/
theorem integrable_prod_one_add_seminorm_pow (hp : Continuous p) (hq : Continuous q) (k : ℕ) :
    Integrable (fun z : E × D ↦ (1 + (p z.1 + q z.2)) ^ k) (μ.prod ν) := by
  have hk : (k : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top k
  refine ((memLp_const (1 : ℝ)).add (((memLp_seminorm μ hp hk).comp_fst ν).add
    ((memLp_seminorm ν hq hk).comp_snd μ))).integrable_norm_pow'.congr (ae_of_all _ fun z ↦ ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity)]

/-- Let `x` and `y` be independent Gaussian samples, possibly in different spaces, and let `p` and
`q` be continuous seminorms on these spaces. An a.e. strongly measurable function of `(x, y)` is
integrable if its norm is bounded almost everywhere by a polynomial in `p x + q y`. -/
theorem integrable_prod_of_norm_le_mul_one_add_seminorm_pow (hp : Continuous p)
    (hq : Continuous q) {G : E × D → F} (hG : AEStronglyMeasurable G (μ.prod ν)) {C : ℝ} {k : ℕ}
    (h : ∀ᵐ z ∂μ.prod ν, ‖G z‖ ≤ C * (1 + (p z.1 + q z.2)) ^ k) : Integrable G (μ.prod ν) :=
  ((integrable_prod_one_add_seminorm_pow hp hq k).const_mul C).mono' hG h

end Prod

/-- The lower integral of a power of a continuous seminorm under a Gaussian law equals
the corresponding real moment viewed in the extended nonnegative reals. -/
theorem lintegral_enorm_seminorm_pow (hp : Continuous p) (n : ℕ) :
    ∫⁻ x, ‖p x‖ₑ ^ n ∂μ = ENNReal.ofReal (∫ x, p x ^ n ∂μ) := by
  simpa only [Real.norm_of_nonneg (apply_nonneg p _)] using
    (memLp_seminorm μ hp (ENNReal.natCast_ne_top n)).integrable_norm_pow'
      |>.lintegral_enorm_pow_eq_ofReal_integral

end ProbabilityTheory.IsGaussian

namespace Seminorm

/-- A real seminorm evaluated on a finite Gaussian linear combination of fixed vectors is
integrable. -/
theorem integrable_seminorm_sum_smul_gaussianReal [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (s : Finset ι) (v : ι → E)
    (hlaw : ∀ i ∈ s, HasLaw (g i) (gaussianReal (μ i) (σ i)) P) :
    Integrable (fun ω ↦ p (∑ i ∈ s, g i ω • v i)) P := by
  let : SeminormedAddCommGroup E := p.toSeminormedAddCommGroup
  let : NormedSpace ℝ E := { norm_smul_le := fun a x ↦ (map_smul_eq_mul p a x).le }
  let q := SeparationQuotient.mkCLM ℝ E
  have hq (ω : Ω) : ‖∑ i ∈ s, g i ω • q (v i)‖ = p (∑ i ∈ s, g i ω • v i) := by
    simp_rw [← map_smul, ← map_sum]
    exact SeparationQuotient.norm_mk _
  simpa only [hq] using (s.integrable_sum_smul_gaussianReal (fun i ↦ q (v i)) hlaw).norm

/-- Every seminorm on a finite-dimensional real normed space belongs to every finite
`Lᵖ` space for any Gaussian measure. -/
theorem memLp_of_isGaussian [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (p : Seminorm ℝ E) (μ : Measure E) [IsGaussian μ]
    {q : ENNReal} (hq : q ≠ ⊤) : MemLp p q μ :=
  IsGaussian.memLp_seminorm μ p.continuous_of_finiteDimensional hq

end Seminorm

namespace Finset

/-- The norm of a finite Gaussian linear combination of fixed vectors in a seminormed space is
integrable. -/
theorem integrable_norm_sum_smul_gaussianReal [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (v : ι → E)
    (hlaw : ∀ i ∈ s, HasLaw (g i) (gaussianReal (μ i) (σ i)) P) :
    Integrable (fun ω ↦ ‖∑ i ∈ s, g i ω • v i‖) P :=
  (normSeminorm ℝ E).integrable_seminorm_sum_smul_gaussianReal s v hlaw

end Finset

namespace TauCeti.Probability

/-- The pointwise maximum of weighted absolute values of a nonempty finite Gaussian family is
integrable, even without independence. -/
theorem integrable_sup'_abs_mul_gaussianReal {s : Finset ι} (hs : s.Nonempty) (c : ι → ℝ)
    (hlaw : ∀ i ∈ s, HasLaw (g i) (gaussianReal (μ i) (σ i)) P) :
    Integrable (fun ω ↦ s.sup' hs fun i ↦ |g i ω| * c i) P :=
  integrable_finset_sup' hs fun i hi ↦
    ((hlaw i hi).integrable IsGaussian.integrable_id).abs.mul_const (c i)

/-- The pointwise maximum of the absolute values of a nonempty finite Gaussian family is
integrable, even without independence. -/
theorem integrable_sup'_abs_gaussianReal {s : Finset ι} (hs : s.Nonempty)
    (hlaw : ∀ i ∈ s, HasLaw (g i) (gaussianReal (μ i) (σ i)) P) :
    Integrable (fun ω ↦ s.sup' hs fun i ↦ |g i ω|) P := by
  simpa using integrable_sup'_abs_mul_gaussianReal hs (fun _ ↦ 1) hlaw

end TauCeti.Probability

end Integrability

section Comparison

variable {Ω ι E : Type*} [MeasurableSpace Ω] {P : Measure Ω} {g : ι → Ω → ℝ} {σ : ι → ℝ≥0}

namespace Seminorm

/-- Coordinate-space Rademacher comparison for a product of centered Gaussian laws. -/
private theorem integral_sup'_mul_seminorm_le_integral_pi_gaussianReal [Fintype ι] [Nonempty ι]
    [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) (v : ι → E) (σ : ι → ℝ≥0) :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i| * p (v i))
        ∂Measure.pi (fun i ↦ gaussianReal 0 (σ i)) ≤
      ∫ x, p (∑ i, x i • v i) ∂Measure.pi (fun i ↦ gaussianReal 0 (σ i)) := by
  let L : (ι → ℝ) →ₗ[ℝ] E := ∑ i, (LinearMap.proj i).smulRight (v i)
  let q : Seminorm ℝ (ι → ℝ) := p.comp L
  have hq_apply (x : ι → ℝ) : q x = p (∑ i, x i • v i) := by simp [q, L, LinearMap.sum_apply]
  have hq_cont : Continuous q := q.continuous_of_finiteDimensional
  have hq_le (x : ι → ℝ) : q x ≤ ∑ i, |x i| * p (v i) :=
    calc q x = p (∑ i, x i • v i) := hq_apply x
      _ ≤ ∑ i, p (x i • v i) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
      _ = ∑ i, |x i| * p (v i) := by simp [map_smul_eq_mul]
  set μG : Measure (ι → ℝ) := Measure.pi fun i ↦ gaussianReal 0 (σ i)
  set μR : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ rademacherMeasure
  have hlawG (i : ι) : HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal 0 (σ i)) μG :=
    (measurePreserving_eval (fun j ↦ gaussianReal 0 (σ j)) i).hasLaw
  have hlawR (i : ι) : HasLaw (fun η : ι → ℝ ↦ η i) rademacherMeasure μR :=
    (measurePreserving_eval (fun _ : ι ↦ rademacherMeasure) i).hasLaw
  have hF_int : Integrable (fun z : (ι → ℝ) × (ι → ℝ) ↦ q (fun i ↦ z.1 i * z.2 i))
      (μR.prod μG) := by
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      ((hlawR i).integrable_comp (integrable_rademacherMeasure abs)).mul_prod
        (((hlawG i).integrable IsGaussian.integrable_id).abs.mul_const (p (v i)))).mono'
      (hq_cont.comp (by fun_prop)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (apply_nonneg q _)]
    exact (hq_le _).trans_eq (by simp [abs_mul, mul_assoc])
  have hη_abs : ∀ᵐ η ∂μR, ∀ i, |η i| = 1 :=
    Filter.eventually_all.2 fun i ↦
      ((hlawR i).ae_iff (by fun_prop : Measurable fun t : ℝ ↦ |t| = 1)).2
        (by simp [rademacherMeasure_eq])
  have hlhs : ∫ η, (∫ x, q (fun i ↦ η i * x i) ∂μG) ∂μR = ∫ x, q x ∂μG := by
    have hcongr : (fun η : ι → ℝ ↦ ∫ x, q (fun i ↦ η i * x i) ∂μG) =ᵐ[μR]
        fun _ ↦ ∫ x, q x ∂μG := by
      filter_upwards [hη_abs] with η hη
      exact ((iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
        |>.hasLaw_pi_mul_gaussianReal_of_abs_eq_one hlawG hη).integral_comp
        hq_cont.aestronglyMeasurable
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]
  have hM_int : Integrable
      (fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |x i| * p (v i)) μG :=
    integrable_sup'_abs_mul_gaussianReal Finset.univ_nonempty (fun i ↦ p (v i)) fun i _ ↦ hlawG i
  have hpt (x : ι → ℝ) :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i| * p (v i)) ≤
        ∫ η, q (fun i ↦ η i * x i) ∂μR := by
    have hε_indep : iIndepFun (fun (i : ι) (η : ι → ℝ) ↦ η i) μR :=
      iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
    have hrad := p.sup'_seminorm_le_integral_seminorm_sum_smul_rademacher Finset.univ
      Finset.univ_nonempty (fun i ↦ x i • v i) (fun i _ ↦ hlawR i)
      (fun i _ j _ hij ↦ hε_indep.indepFun hij)
    simpa [hq_apply, map_smul_eq_mul, mul_smul] using hrad
  simp_rw [← hq_apply]
  rw [← hlhs, integral_integral_swap hF_int]
  exact integral_mono hM_int hF_int.integral_prod_right hpt

/-- **Unconditional comparison for centered Gaussian sums (seminorm form).** For centered real
Gaussian variables `g i` that are independent on `s` and any real seminorm `p`, the expected
seminorm of `∑ i ∈ s, g i ω • v i` bounds the expected largest summand seminorm
`sup_{i ∈ s} |g i ω| * p (v i)`. -/
theorem integral_sup'_mul_seminorm_le_integral_seminorm_sum_smul_gaussianReal
    [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) {s : Finset ι} (hs : s.Nonempty) (v : ι → E)
    (hindep : iIndepFun (fun i : s ↦ g i) P)
    (hlaw : ∀ i ∈ s, HasLaw (g i) (gaussianReal 0 (σ i)) P) :
    ∫ ω, s.sup' hs (fun i ↦ |g i ω| * p (v i)) ∂P ≤
      ∫ ω, p (∑ i ∈ s, g i ω • v i) ∂P := by
  let _ : Nonempty s := hs.coe_sort
  let μG : Measure (s → ℝ) := Measure.pi fun i : s ↦ gaussianReal 0 (σ i)
  have hG : HasLaw (fun ω (i : s) ↦ g i ω) μG P :=
    hindep.hasLaw_pi fun i ↦ hlaw i i.property
  let q : Seminorm ℝ (s → ℝ) := p.comp (∑ i : s, (LinearMap.proj i).smulRight (v i))
  have hsup (ω : Ω) : s.sup' hs (fun i ↦ |g i ω| * p (v i)) =
      Finset.univ.sup' Finset.univ_nonempty (fun i : s ↦ |g i ω| * p (v i)) :=
    (Finset.sup'_coe_sort hs fun i ↦ |g i ω| * p (v i)).symm
  have hsum (ω : Ω) : p (∑ i ∈ s, g i ω • v i) = q (fun i : s ↦ g i ω) := by
    simp [q, LinearMap.sum_apply, ← Finset.sum_coe_sort s]
  have hM_cont : Continuous
      (fun x : s → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty fun i : s ↦ |x i| * p (v i)) :=
    Continuous.finset_sup'_apply Finset.univ_nonempty
      (f := fun (i : s) (x : s → ℝ) ↦ |x i| * p (v i)) fun i _ ↦ by fun_prop
  have hM_eq : (∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i : s ↦ |g i ω| * p (v i)) ∂P) =
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i : s ↦ |x i| * p (v i)) ∂μG :=
    hG.integral_comp hM_cont.aestronglyMeasurable
  have hq_eq : (∫ ω, q (fun i : s ↦ g i ω) ∂P) = ∫ x, q x ∂μG :=
    hG.integral_comp q.continuous_of_finiteDimensional.aestronglyMeasurable
  simp_rw [hsup, hsum, hM_eq, hq_eq]
  simpa [q, LinearMap.sum_apply] using
    p.integral_sup'_mul_seminorm_le_integral_pi_gaussianReal (fun i : s ↦ v i) (fun i : s ↦ σ i)

end Seminorm

namespace TauCeti.Probability

/-- **Unconditional comparison for centered Gaussian sums (norm form).** For centered real Gaussian
variables `g i` that are independent on `s`, the expected norm of `∑ i ∈ s, g i ω • v i` bounds the
expected maximum summand norm `sup_{i ∈ s} |g i ω| * ‖v i‖`. -/
theorem integral_sup'_mul_norm_le_integral_norm_sum_smul_gaussianReal
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} (hs : s.Nonempty) (v : ι → E)
    (hindep : iIndepFun (fun i : s ↦ g i) P)
    (hlaw : ∀ i ∈ s, HasLaw (g i) (gaussianReal 0 (σ i)) P) :
    ∫ ω, s.sup' hs (fun i ↦ |g i ω| * ‖v i‖) ∂P ≤
      ∫ ω, ‖∑ i ∈ s, g i ω • v i‖ ∂P := by
  simpa using
    (normSeminorm ℝ E).integral_sup'_mul_seminorm_le_integral_seminorm_sum_smul_gaussianReal
      hs v hindep hlaw

end TauCeti.Probability

end Comparison

section StandardGaussian

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι] {P : Measure Ω}
  {g : ι → Ω → ℝ}

namespace Seminorm

/-- **Logarithmic lower bound for standard Gaussian vector sums (seminorm form).** If `g i` are
`m` independent standard Gaussian variables and `p (v i) ≥ c ≥ 0` for every `i`, then
`c * √(log m) / 32 ≤ ∫ ω, p (∑ i, g i ω • v i) ∂P`. -/
theorem mul_sqrt_log_card_div_le_integral_seminorm_sum_smul_gaussianReal
    [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) (v : ι → E)
    (hindep : iIndepFun g P) (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 1) P)
    {c : ℝ} (hc : 0 ≤ c) (hv : ∀ i, c ≤ p (v i)) :
    c * √(Real.log (Fintype.card ι)) / 32 ≤ ∫ ω, p (∑ i, g i ω • v i) ∂P := by
  have hM_int : Integrable
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |g i ω|) P :=
    integrable_sup'_abs_gaussianReal Finset.univ_nonempty fun i _ ↦ hlaw i
  have hMv_int : Integrable
      (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun i ↦ |g i ω| * p (v i)) P :=
    integrable_sup'_abs_mul_gaussianReal Finset.univ_nonempty (fun i ↦ p (v i)) fun i _ ↦ hlaw i
  calc c * √(Real.log (Fintype.card ι)) / 32
      = c * (√(Real.log (Fintype.card ι)) / 32) := mul_div_assoc _ _ _
    _ ≤ c * ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |g i ω|) ∂P :=
        mul_le_mul_of_nonneg_left ((by nlinarith [Real.sqrt_nonneg (Real.log (Fintype.card ι))] :
          √(Real.log (Fintype.card ι)) / 32 ≤ √(Real.log (Fintype.card ι)) / 2).trans
          (sqrt_log_card_div_le_integral_sup'_abs hindep hlaw)) hc
    _ = ∫ ω, c * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |g i ω|) ∂P :=
        (integral_const_mul c _).symm
    _ ≤ ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |g i ω| * p (v i)) ∂P := by
        refine integral_mono (hM_int.const_mul c) hMv_int fun ω ↦ ?_
        rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (g := (c * ·))
          (fun a b ↦ mul_max_of_nonneg a b hc)]
        exact Finset.sup'_le _ _ fun i _ ↦
          calc c * |g i ω| = |g i ω| * c := mul_comm _ _
            _ ≤ |g i ω| * p (v i) := mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
            _ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ |g j ω| * p (v j) :=
                Finset.le_sup' (fun j ↦ |g j ω| * p (v j)) (Finset.mem_univ i)
    _ ≤ ∫ ω, p (∑ i, g i ω • v i) ∂P :=
        p.integral_sup'_mul_seminorm_le_integral_seminorm_sum_smul_gaussianReal
          Finset.univ_nonempty v (hindep.restrict Finset.univ) fun i _ ↦ hlaw i

end Seminorm

namespace TauCeti.Probability

/-- **Logarithmic lower bound for standard Gaussian vector sums (norm form).** If `g i` are `m`
independent standard Gaussian variables and `‖v i‖ ≥ c ≥ 0` for every `i`, then
`c * √(log m) / 32 ≤ ∫ ω, ‖∑ i, g i ω • v i‖ ∂P`. -/
theorem mul_sqrt_log_card_div_le_integral_norm_sum_smul_gaussianReal
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (v : ι → E)
    (hindep : iIndepFun g P) (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 1) P)
    {c : ℝ} (hc : 0 ≤ c) (hv : ∀ i, c ≤ ‖v i‖) :
    c * √(Real.log (Fintype.card ι)) / 32 ≤ ∫ ω, ‖∑ i, g i ω • v i‖ ∂P :=
  (normSeminorm ℝ E).mul_sqrt_log_card_div_le_integral_seminorm_sum_smul_gaussianReal
    v hindep hlaw hc hv

end TauCeti.Probability

end StandardGaussian

section StdGaussian

variable {ι E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace Seminorm

/-- Every real seminorm on a finite-dimensional real inner product space is integrable under the
standard Gaussian law. -/
theorem integrable_seminorm_stdGaussian (p : Seminorm ℝ E) :
    Integrable p (stdGaussian E) :=
  memLp_one_iff_integrable.mp (p.memLp_of_isGaussian (stdGaussian E) ENNReal.one_ne_top)

/-- If an orthonormal basis `b` of `E` satisfies `c ≤ p (b i)` for every `i`, then the expected
value of `p` under `stdGaussian E` is at least `c * √(log (finrank ℝ E)) / 32`. -/
theorem mul_sqrt_log_finrank_div_le_integral_seminorm_stdGaussian [Fintype ι] [Nonempty ι]
    (p : Seminorm ℝ E) (b : OrthonormalBasis ι ℝ E) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ i, c ≤ p (b i)) :
    c * √(Real.log (Module.finrank ℝ E)) / 32 ≤ ∫ x, p x ∂stdGaussian E := by
  rw [Module.finrank_eq_card_basis b.toBasis, stdGaussian_eq_map_pi_orthonormalBasis b,
    integral_map (Continuous.aemeasurable (by fun_prop))
      p.continuous_of_finiteDimensional.aestronglyMeasurable]
  exact p.mul_sqrt_log_card_div_le_integral_seminorm_sum_smul_gaussianReal b
    (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
    (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw) hc hb

end Seminorm

namespace LinearMap

/-- If an orthonormal basis `b` of `E` satisfies `c ≤ ‖T (b i)‖` for every `i`, then the expected
norm of `T x` under `stdGaussian E` is at least `c * √(log (finrank ℝ E)) / 32`. -/
theorem mul_sqrt_log_finrank_div_le_integral_norm_comp_stdGaussian [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F) (b : OrthonormalBasis ι ℝ E)
    {c : ℝ} (hc : 0 ≤ c) (hb : ∀ i, c ≤ ‖T (b i)‖) :
    c * √(Real.log (Module.finrank ℝ E)) / 32 ≤ ∫ x, ‖T x‖ ∂stdGaussian E :=
  ((normSeminorm ℝ F).comp T).mul_sqrt_log_finrank_div_le_integral_seminorm_stdGaussian b hc hb

end LinearMap

end StdGaussian
