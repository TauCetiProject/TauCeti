/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Extr
public import TauCeti.Probability.DenoisingDiffusion.Tweedie

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.ConditionalExpectation.L2
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Denoising score matching

Let `X` have law `μ₀` on `EuclideanSpace ℝ ι`, let `Z` be a standard Gaussian vector independent
of `X`, and observe `Y = c • X + s • Z` with `s ≠ 0`. Write `p` for the density of `Y`, `∇ log p`
for its score `noisyScore μ₀ c s`, and `d` for the dimension. For a measurable `f` with `f(Y)`
square integrable, the *explicit* score-matching objective compares `f` with the score, which is
unknown in practice,

`J_ESM f = E ‖f(Y) - ∇ log p(Y)‖²`,

while the *denoising* objective only needs samples of the pair `(Y, Z)`,

`J_DSM f = E ‖f(Y) + s⁻¹ Z‖²`.

By the noise form of Tweedie's formula, `∇ log p(Y) = E[-s⁻¹ Z | Y]`, so `J_DSM` is the mean
squared error of predicting `-s⁻¹ Z` from `Y`, and the Pythagorean identity for the conditional
expectation splits it as

`J_DSM f = J_ESM f + (d / s² - E ‖∇ log p(Y)‖²)`,

with a constant that does not depend on `f` and is nonnegative. Hence the two objectives have the
same minimizers, namely the score itself, up to a null set for the law of `Y`. The same argument
shows that the noise-prediction objective `E ‖g(Y) - Z‖²` is minimized exactly by
`g = -s • ∇ log p`. No moment assumption on `μ₀` is needed.

## Main results

* `TauCeti.Probability.integral_norm_noisyScore_sq_le`: `E ‖∇ log p(Y)‖² ≤ d / s²`.
* `TauCeti.Probability.dsm_eq_esm_add`: `J_DSM f = J_ESM f + (d / s² - E ‖∇ log p(Y)‖²)`.
* `TauCeti.Probability.lintegral_dsm_eq_esm_add`: the same identity for lower integrals, for
  every measurable `f`; both objectives are `∞` when `f(Y)` is not square integrable.
* `TauCeti.Probability.dsm_minimizer`: `f` minimizes `J_DSM` if and only if `f = ∇ log p` almost
  everywhere for the law of `Y`.
* `TauCeti.Probability.noisePrediction_minimizer`: `g` minimizes `E ‖g(Y) - Z‖²` if and only if
  `g = -s • ∇ log p` almost everywhere for the law of `Y`.

## References

* A. Hyvärinen, *Estimation of non-normalized statistical models by score matching*, J. Mach.
  Learn. Res. **6** (2005), 695–709, equation (2), for the explicit objective.
* P. Vincent, *A connection between score matching and denoising autoencoders*, Neural Comput.
  **23** (2011), 1661–1674, Section 4.2 and the Appendix, for the equivalence of the explicit and
  denoising objectives.
* J. Ho, A. Jain and P. Abbeel, *Denoising diffusion probabilistic models*, NeurIPS 2020,
  equation (14), for the noise-prediction objective.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.MeasureTheory
open scoped ENNReal

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ₀ : Measure (EuclideanSpace ℝ ι)} {c s : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Z : Ω → EuclideanSpace ℝ ι}

/-- The mean squared error of predicting a multiple `a • Z` of the noise by a square integrable
function of the observation `Y` splits into the error against its conditional expectation
`-(a * s) • ∇ log p(Y)` and the irreducible error of that conditional expectation. -/
private theorem integral_norm_sub_smul_noise_sq (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) (a : ℝ) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : Measurable f) (hfY : MemLp (fun ω ↦ f (c • X ω + s • Z ω)) 2 P) :
    ∫ ω, ‖f (c • X ω + s • Z ω) - a • Z ω‖ ^ 2 ∂P =
      ∫ ω, ‖f (c • X ω + s • Z ω) + (a * s) • noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P +
        ∫ ω, ‖(a * s) • noisyScore μ₀ c s (c • X ω + s • Z ω) + a • Z ω‖ ^ 2 ∂P := by
  have := hZ.isProbabilityMeasure
  have hYm : Measurable fun ω ↦ c • X ω + s • Z ω := by fun_prop
  have hce : P[fun ω ↦ a • Z ω | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω)
      inferInstance] =ᵐ[P] fun ω ↦ -(a * s) • noisyScore μ₀ c s (c • X ω + s • Z ω) := by
    have hsmul : P[fun ω ↦ a • Z ω | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω)
        inferInstance] =ᵐ[P] a • P[Z | MeasurableSpace.comap (fun ω ↦ c • X ω + s • Z ω)
        inferInstance] :=
      condExp_smul a Z _
    filter_upwards [hsmul, tweedie_noise (c := c) hX hZ hXZ hXm hZm hs] with ω h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_smul, mul_neg]
  rw [integral_norm_sub_sq_eq_add_condExp (f := fun ω ↦ f (c • X ω + s • Z ω))
    (g := fun ω ↦ a • Z ω) hYm.comap_le (hf.comp (comap_measurable _)).aestronglyMeasurable hfY
    ((hZ.memLp IsGaussian.memLp_two_id).const_smul a)]
  congr 1 <;> refine integral_congr_ae ?_ <;> filter_upwards [hce] with ω hω
  · rw [hω, neg_smul, sub_neg_eq_add]
  · rw [hω, neg_smul, ← norm_neg, neg_sub, sub_neg_eq_add, add_comm]

/-- **The denoising error of the score.** The denoising objective at the score is the constant
`d / s² - E ‖∇ log p(Y)‖²`, with `Y = c • X + s • Z`. -/
private theorem integral_norm_noisyScore_add_sq (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) :
    ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ ^ 2 ∂P =
      Fintype.card ι / s ^ 2 - ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P := by
  have := hZ.isProbabilityMeasure
  -- The second moment of the noise is the dimension.
  have hZ₂ : ∫ ω, ‖Z ω‖ ^ 2 ∂P = Fintype.card ι := by
    rw [← Function.comp_def (fun z ↦ ‖z‖ ^ 2) Z, hZ.integral_comp (by fun_prop),
      integral_norm_sq_stdGaussian, finrank_euclideanSpace]
  have h := integral_norm_sub_smul_noise_sq (c := c) hX hZ hXZ hXm hZm hs (-s⁻¹) measurable_const
    (memLp_const (0 : EuclideanSpace ℝ ι))
  have hneg (ω : Ω) : ‖(-s⁻¹ * s) • noisyScore μ₀ c s (c • X ω + s • Z ω) + -s⁻¹ • Z ω‖ =
      ‖noisyScore μ₀ c s (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ := by
    rw [neg_mul, inv_mul_cancel₀ hs, ← norm_neg]
    congr 1
    module
  simp only [hneg, zero_sub, zero_add, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    integral_const_mul, hZ₂] at h
  field_simp at h ⊢
  linarith

/-- **The score of the observation has second moment at most `d / s²`.** If `X` has law `μ₀`, `Z`
is a standard Gaussian vector independent of `X`, both are measurable and `s ≠ 0`, then
`E ‖∇ log p(Y)‖² ≤ d / s²`, where `Y = c • X + s • Z`, `p` is the density of `Y` and `d` is the
dimension. The score is square integrable by `TauCeti.Probability.memLp_noisyScore`. -/
theorem integral_norm_noisyScore_sq_le (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) :
    ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P ≤ Fintype.card ι / s ^ 2 := by
  have h := integral_norm_noisyScore_add_sq (c := c) hX hZ hXZ hXm hZm hs
  have h₀ : 0 ≤ ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ by positivity
  linarith

/-- **Denoising score matching.** Let `X` have law `μ₀`, let `Z` be a standard Gaussian vector
independent of `X`, both measurable, let `s ≠ 0` and `Y = c • X + s • Z`, with density `p`. For
every measurable `f` with `f(Y)` square integrable, the denoising objective
`E ‖f(Y) + s⁻¹ Z‖²` is the explicit objective `E ‖f(Y) - ∇ log p(Y)‖²` plus the constant
`d / s² - E ‖∇ log p(Y)‖²`, which does not depend on `f` and is nonnegative by
`TauCeti.Probability.integral_norm_noisyScore_sq_le`. -/
theorem dsm_eq_esm_add (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : Measurable f) (hfY : MemLp (fun ω ↦ f (c • X ω + s • Z ω)) 2 P) :
    ∫ ω, ‖f (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ ^ 2 ∂P =
      ∫ ω, ‖f (c • X ω + s • Z ω) - noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P +
        (Fintype.card ι / s ^ 2 - ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P) := by
  have h := integral_norm_sub_smul_noise_sq (c := c) hX hZ hXZ hXm hZm hs (-s⁻¹) hf hfY
  simp only [neg_mul, inv_mul_cancel₀ hs, neg_smul, one_smul, sub_neg_eq_add,
    ← sub_eq_add_neg] at h
  rw [h, ← integral_norm_noisyScore_add_sq (c := c) hX hZ hXZ hXm hZm hs]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← norm_neg]
  congr 2
  abel

/-- **Denoising score matching with extended integrals.** Let `X` have law `μ₀`, let `Z` be a
standard Gaussian vector independent of `X`, both measurable, and let `Y = c • X + s • Z`, with
density `p`. For every measurable `f`, with no integrability assumed, the denoising objective
`∫⁻ ‖f(Y) + s⁻¹ Z‖ₑ²` is the explicit objective `∫⁻ ‖f(Y) - ∇ log p(Y)‖ₑ²` plus the constant
`d / s² - E ‖∇ log p(Y)‖²`, which is nonnegative by
`TauCeti.Probability.integral_norm_noisyScore_sq_le`. When `f(Y)` is not square integrable both
objectives are `∞`. For `s = 0` the identity holds with the junk values `0⁻¹ = 0` and
`noisyScore μ₀ c 0 = 0`, both objectives being `∫⁻ ‖f(c • X)‖ₑ²` and the constant `0`. -/
theorem lintegral_dsm_eq_esm_add (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : Measurable f) :
    ∫⁻ ω, ‖f (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ₑ ^ 2 ∂P =
      ∫⁻ ω, ‖f (c • X ω + s • Z ω) - noisyScore μ₀ c s (c • X ω + s • Z ω)‖ₑ ^ 2 ∂P +
        ENNReal.ofReal
          (Fintype.card ι / s ^ 2 - ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  have := hZ.isProbabilityMeasure
  have hZ₂ : MemLp (fun ω ↦ s⁻¹ • Z ω) 2 P :=
    (hZ.memLp IsGaussian.memLp_two_id).const_smul s⁻¹
  have hS₂ := memLp_noisyScore (c := c) hX hZ hXZ hXm hZm hs
  by_cases hfY : MemLp (fun ω ↦ f (c • X ω + s • Z ω)) 2 P
  · -- If `f(Y)` is square integrable, this is `dsm_eq_esm_add` seen through `ENNReal.ofReal`.
    have hK : 0 ≤ Fintype.card ι / s ^ 2 - ∫ ω, ‖noisyScore μ₀ c s (c • X ω + s • Z ω)‖ ^ 2 ∂P :=
      sub_nonneg.2 (integral_norm_noisyScore_sq_le hX hZ hXZ hXm hZm hs)
    have hofReal {g : Ω → EuclideanSpace ℝ ι} (hg : MemLp g 2 P) :
        ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_norm_pow'
        (.of_forall fun _ ↦ by positivity)]
      simp [← ofReal_norm, ENNReal.ofReal_pow]
    rw [hofReal (g := fun ω ↦ f (c • X ω + s • Z ω) + s⁻¹ • Z ω) (hfY.add hZ₂),
      dsm_eq_esm_add hX hZ hXZ hXm hZm hs hf hfY,
      ENNReal.ofReal_add (integral_nonneg fun _ ↦ by positivity) hK,
      hofReal (g := fun ω ↦ f (c • X ω + s • Z ω) - noisyScore μ₀ c s (c • X ω + s • Z ω))
        (hfY.sub hS₂)]
  · -- Otherwise both objectives are infinite: adding a square integrable function to `f(Y)`
    -- cannot make it square integrable.
    have htop {g : Ω → EuclideanSpace ℝ ι} (hg : MemLp g 2 P)
        (hgm : AEStronglyMeasurable (fun ω ↦ f (c • X ω + s • Z ω) + g ω) P) :
        ∫⁻ ω, ‖f (c • X ω + s • Z ω) + g ω‖ₑ ^ 2 ∂P = ∞ := by
      by_contra h
      refine hfY ?_
      convert (hgm.memLp_two_iff_lintegral_enorm_sq_lt_top.2 (lt_top_iff_ne_top.2 h)).sub hg
        using 1
      funext ω
      simp
    have hesm : ∫⁻ ω, ‖f (c • X ω + s • Z ω) - noisyScore μ₀ c s (c • X ω + s • Z ω)‖ₑ ^ 2 ∂P =
        ∞ := by
      simpa only [sub_eq_add_neg] using
        htop (g := fun ω ↦ -noisyScore μ₀ c s (c • X ω + s • Z ω)) hS₂.neg (by fun_prop)
    rw [htop hZ₂ (by fun_prop), hesm, top_add]

/-- **The score minimizes the denoising objective, and only the score does.** Under the
hypotheses of `TauCeti.Probability.dsm_eq_esm_add`, a measurable `f` with `f(Y)` square integrable
minimizes `E ‖g(Y) + s⁻¹ Z‖²` among all such `g` if and only if `f = ∇ log p` almost everywhere
for the law of `Y`. -/
theorem dsm_minimizer (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : Measurable f) (hfY : MemLp (fun ω ↦ f (c • X ω + s • Z ω)) 2 P) :
    IsMinOn (fun g ↦ ∫ ω, ‖g (c • X ω + s • Z ω) + s⁻¹ • Z ω‖ ^ 2 ∂P)
        {g | Measurable g ∧ MemLp (fun ω ↦ g (c • X ω + s • Z ω)) 2 P} f ↔
      f =ᵐ[P.map fun ω ↦ c • X ω + s • Z ω] noisyScore μ₀ c s :=
  isMinOn_iff_ae_eq_of_eq_integral_add (by fun_prop) (measurable_noisyScore μ₀ c s)
    (memLp_noisyScore hX hZ hXZ hXm hZm hs) hf hfY
    fun _ hg hgY ↦ dsm_eq_esm_add hX hZ hXZ hXm hZm hs hg hgY

/-- **Noise prediction.** Let `X` have law `μ₀`, let `Z` be a standard Gaussian vector independent
of `X`, both measurable, let `s ≠ 0` and `Y = c • X + s • Z`, with density `p`. A measurable `g`
with `g(Y)` square integrable minimizes the noise-prediction error `E ‖h(Y) - Z‖²` among all such
`h` if and only if `g = -s • ∇ log p` almost everywhere for the law of `Y`. -/
theorem noisePrediction_minimizer (hX : HasLaw X μ₀ P)
    (hZ : HasLaw Z (stdGaussian (EuclideanSpace ℝ ι)) P) (hXZ : X ⟂ᵢ[P] Z) (hXm : Measurable X)
    (hZm : Measurable Z) (hs : s ≠ 0) {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : Measurable g) (hgY : MemLp (fun ω ↦ g (c • X ω + s • Z ω)) 2 P) :
    IsMinOn (fun h ↦ ∫ ω, ‖h (c • X ω + s • Z ω) - Z ω‖ ^ 2 ∂P)
        {h | Measurable h ∧ MemLp (fun ω ↦ h (c • X ω + s • Z ω)) 2 P} g ↔
      g =ᵐ[P.map fun ω ↦ c • X ω + s • Z ω] -s • noisyScore μ₀ c s := by
  refine isMinOn_iff_ae_eq_of_eq_integral_add (by fun_prop)
    (C := ∫ ω, ‖s • noisyScore μ₀ c s (c • X ω + s • Z ω) + Z ω‖ ^ 2 ∂P)
    ((measurable_noisyScore μ₀ c s).const_smul _)
    ((memLp_noisyScore hX hZ hXZ hXm hZm hs).const_smul (-s)) hg hgY fun h hh hhY ↦ ?_
  have e := integral_norm_sub_smul_noise_sq (c := c) hX hZ hXZ hXm hZm hs 1 hh hhY
  simp only [one_smul, one_mul] at e
  rw [e]
  congr 1
  simp_rw [Pi.smul_apply, neg_smul, sub_neg_eq_add]

end TauCeti.Probability
