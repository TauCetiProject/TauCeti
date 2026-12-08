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
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic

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

omit [DecidableEq ι] in
/-- A functional of `g` that differs by a constant from the mean squared distance between `g(Y)`
and a square integrable `k(Y)` is minimized exactly at the functions equal to `k` almost
everywhere for the law of `Y`. -/
private theorem isMinOn_iff_ae_eq_of_eq_integral_add {Y : Ω → EuclideanSpace ℝ ι}
    (hY : Measurable Y) {J : (EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) → ℝ} {C : ℝ}
    {f k : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hk : Measurable k)
    (hkY : MemLp (fun ω ↦ k (Y ω)) 2 P) (hf : Measurable f) (hfY : MemLp (fun ω ↦ f (Y ω)) 2 P)
    (hJ : ∀ g, Measurable g → MemLp (fun ω ↦ g (Y ω)) 2 P →
      J g = ∫ ω, ‖g (Y ω) - k (Y ω)‖ ^ 2 ∂P + C) :
    IsMinOn J {g | Measurable g ∧ MemLp (fun ω ↦ g (Y ω)) 2 P} f ↔ f =ᵐ[P.map Y] k := by
  have hint : Integrable (fun ω ↦ ‖f (Y ω) - k (Y ω)‖ ^ 2) P :=
    (hfY.sub hkY).integrable_norm_pow two_ne_zero
  have hzero : ∫ ω, ‖f (Y ω) - k (Y ω)‖ ^ 2 ∂P = 0 ↔ f =ᵐ[P.map Y] k := by
    rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) hint]
    refine Iff.trans ?_ (ae_map_iff hY.aemeasurable (measurableSet_eq_fun hf hk)).symm
    simp [Filter.EventuallyEq, sub_eq_zero]
  rw [isMinOn_iff, ← hzero]
  constructor
  · intro h
    have hle := h k ⟨hk, hkY⟩
    rw [hJ f hf hfY, hJ k hk hkY] at hle
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      integral_zero, zero_add, add_le_iff_nonpos_left] at hle
    exact le_antisymm hle (integral_nonneg fun _ ↦ by positivity)
  · intro h g ⟨hg, hgY⟩
    rw [hJ f hf hfY, hJ g hg hgY, h, zero_add, le_add_iff_nonneg_left]
    exact integral_nonneg fun _ ↦ by positivity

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
    have h := integral_map (μ := stdGaussian (EuclideanSpace ℝ ι))
      (φ := fun z ↦ ‖z‖ ^ 2) (f := id) (by fun_prop) aestronglyMeasurable_id
    simp only [id_eq] at h
    rw [stdGaussian_map_norm_sq, integral_id_chiSquaredMeasure (Nat.cast_nonneg _),
      finrank_euclideanSpace] at h
    rw [← Function.comp_def (fun z ↦ ‖z‖ ^ 2) Z, hZ.integral_comp (by fun_prop), h]
  have h := integral_norm_sub_smul_noise_sq (c := c) hX hZ hXZ hXm hZm hs (-s⁻¹) measurable_const
    (memLp_const (0 : EuclideanSpace ℝ ι))
  simp only [zero_sub, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_mul,
    inv_mul_cancel₀ hs, neg_smul, one_smul, ← sub_eq_add_neg] at h
  simp_rw [integral_const_mul, hZ₂, ← neg_add', norm_neg, inv_pow, ← div_eq_inv_mul] at h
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
  simp_rw [← norm_neg (-noisyScore μ₀ c s _ - _), neg_sub', sub_neg_eq_add, neg_neg]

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
