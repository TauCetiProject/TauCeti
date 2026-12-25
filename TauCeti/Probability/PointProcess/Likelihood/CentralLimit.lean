/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.PointProcess.Finite.Poisson.ConfigLaw
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.CentralLimitTheorem.CharacteristicExponent
import TauCeti.Probability.PointProcess.Finite.Poisson.Campbell
import TauCeti.Probability.PointProcess.Finite.Poisson.CharacteristicFunctional

/-!
# The central limit theorem for Poisson integrals

The Poisson integral of `g : S → E` against a finite configuration `x` is the centred sum
`poissonIntegral Λ W g x = ∑_{u ∈ x} g(u) - ∫_W g dΛ`. Under the Poisson law `poissonConfigLaw Λ W`
of a finite intensity without atoms on the window it has mean zero, and its characteristic function
is `exp (∫_W (e^{i⟨t, g⟩} - 1 - i⟨t, g⟩) dΛ)`.

For a triangular scheme of intensities `Λ n`, windows `W n` and functions `f n` with identity
covariance, `∫_{W n} ⟨v, f n⟩² dΛ n = ‖v‖²`, the Lindeberg condition
`∫_{W n ∩ {‖f n‖ > ε}} ‖f n‖² dΛ n → 0` gives convergence in distribution of the Poisson integrals
to the standard Gaussian: by `TauCeti.tendsto_integral_cexp_sub_one_sub_of_lindeberg`, applied to
the functions `⟨t, f n⟩`, the exponent of the characteristic function at `t` tends to `-‖t‖²/2`.

## Main results

* `TauCeti.poissonIntegral`: the centred Poisson integral of a configuration.
* `TauCeti.poissonIntegral_congr_ae`: functions equal almost everywhere on the window have almost
  surely equal Poisson integrals.
* `TauCeti.integrable_poissonIntegral_iff`: the Poisson integral is integrable exactly when the
  function is integrable on the window.
* `TauCeti.integral_poissonIntegral`: the Poisson integral has mean zero.
* `MeasureTheory.MemLp.poissonIntegral`: square integrability passes to the Poisson integral.
* `TauCeti.integral_norm_poissonIntegral_sq`: its second moment is the integral of the squared norm.
* `TauCeti.charFun_map_poissonIntegral`: its characteristic function.
* `TauCeti.tendstoInDistribution_poissonIntegral_stdGaussian`: the Lindeberg central limit theorem
  in a finite-dimensional real inner product space.
* `TauCeti.tendstoInDistribution_poissonIntegral`: the same statement in `EuclideanSpace ℝ ι`, with
  limit `multivariateGaussian 0 1`.

## References

* Yu. A. Kutoyants, *Statistical Inference for Spatial Poisson Processes*, Lecture Notes in
  Statistics 134, Springer, 1998, Theorem 1.2 and the Lindeberg condition (1.21), p. 26.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal RealInnerProductSpace TauCeti.FiniteConfiguration

namespace TauCeti

variable {S E : Type*} [MeasurableSpace S] [NormedAddCommGroup E]

section Definition

variable [NormedSpace ℝ E]

/-- The Poisson integral `∑_{u ∈ x} g(u) - ∫_W g dΛ` of `g` against the configuration `x`,
centred by the integral of `g` over the window. -/
noncomputable def poissonIntegral (Λ : Measure S) (W : Set S) (g : S → E) (x : Finset S) : E :=
  ∑ u ∈ x, g u - ∫ u in W, g u ∂Λ

/-- The defining formula of `TauCeti.poissonIntegral`. -/
theorem poissonIntegral_def (Λ : Measure S) (W : Set S) (g : S → E) (x : Finset S) :
    poissonIntegral Λ W g x = ∑ u ∈ x, g u - ∫ u in W, g u ∂Λ :=
  (rfl)

/-- The Poisson integral of a measurable function is measurable. -/
@[fun_prop]
theorem measurable_poissonIntegral [MeasurableEq S] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSub E] {Λ : Measure S} {W : Set S} {g : S → E} (hg : Measurable g) :
    Measurable (poissonIntegral Λ W g) :=
  (measurable_sum_config hg).sub_const _

/-- The Poisson integral of the empty configuration is `-∫_W g dΛ`. -/
@[simp]
theorem poissonIntegral_empty (Λ : Measure S) (W : Set S) (g : S → E) :
    poissonIntegral Λ W g ∅ = -∫ u in W, g u ∂Λ := by
  simp [poissonIntegral_def]

/-- The Poisson integral is additive in the function, for functions integrable on the window. -/
theorem poissonIntegral_add {Λ : Measure S} {W : Set S} {f g : S → E} (hf : IntegrableOn f W Λ)
    (hg : IntegrableOn g W Λ) (x : Finset S) :
    poissonIntegral Λ W (f + g) x = poissonIntegral Λ W f x + poissonIntegral Λ W g x := by
  simp only [poissonIntegral_def, Pi.add_apply, sum_add_distrib, integral_add hf hg]
  abel

/-- The Poisson integral commutes with scalar multiplication of the function. -/
theorem poissonIntegral_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (Λ : Measure S) (W : Set S) (c : 𝕜) (g : S → E) (x : Finset S) :
    poissonIntegral Λ W (c • g) x = c • poissonIntegral Λ W g x := by
  simp only [poissonIntegral_def, Pi.smul_apply, integral_smul, smul_sub, smul_sum]

/-- The Poisson integral of the zero function vanishes. -/
@[simp]
theorem poissonIntegral_zero (Λ : Measure S) (W : Set S) (x : Finset S) :
    poissonIntegral Λ W (0 : S → E) x = 0 := by
  simp [poissonIntegral_def]

/-- The Poisson integral commutes with negation of the function. -/
@[simp]
theorem poissonIntegral_neg (Λ : Measure S) (W : Set S) (g : S → E) (x : Finset S) :
    poissonIntegral Λ W (-g) x = -poissonIntegral Λ W g x := by
  simp only [poissonIntegral_def, Pi.neg_apply, sum_neg_distrib, integral_neg, neg_sub_neg, neg_sub]

/-- The Poisson integral of a difference of functions integrable on the window is the difference
of their Poisson integrals. -/
theorem poissonIntegral_sub {Λ : Measure S} {W : Set S} {f g : S → E} (hf : IntegrableOn f W Λ)
    (hg : IntegrableOn g W Λ) (x : Finset S) :
    poissonIntegral Λ W (f - g) x = poissonIntegral Λ W f x - poissonIntegral Λ W g x := by
  simp only [poissonIntegral_def, Pi.sub_apply, sum_sub_distrib, integral_sub hf hg]
  abel

/-- Adding a new point `u` to the configuration adds `g u` to the Poisson integral. -/
theorem poissonIntegral_insert [DecidableEq S] (Λ : Measure S) (W : Set S) (g : S → E) {u : S}
    {x : Finset S} (hu : u ∉ x) :
    poissonIntegral Λ W g (insert u x) = g u + poissonIntegral Λ W g x := by
  rw [poissonIntegral_def, poissonIntegral_def, sum_insert hu, add_sub_assoc]

/-- Functions that agree `Λ|W`-almost everywhere have almost surely equal Poisson integrals under
the Poisson law. -/
theorem poissonIntegral_congr_ae {Λ : Measure S} {W : Set S} {g g' : S → E}
    (h : g =ᵐ[Λ.restrict W] g') :
    poissonIntegral Λ W g =ᵐ[poissonConfigLaw Λ W] poissonIntegral Λ W g' := by
  filter_upwards [sum_ae_eq_poissonConfigLaw h] with x hx
  rw [poissonIntegral_def, poissonIntegral_def, hx, integral_congr_ae h]

/-- On a window of finite diffuse intensity, the Poisson integral of `g` is integrable for the
Poisson law exactly when `g` is integrable on the window. -/
theorem integrable_poissonIntegral_iff [MeasurableEq S] {Λ : Measure S} {W : Set S}
    [NullSingletonClass (Λ.restrict W)] (hW : Λ W ≠ ∞) {g : S → E} :
    Integrable (poissonIntegral Λ W g) (poissonConfigLaw Λ W) ↔ IntegrableOn g W Λ := by
  have := isProbabilityMeasure_poissonConfigLaw Λ hW
  simp only [funext (poissonIntegral_def Λ W g), sub_eq_add_neg, integrable_add_const_iff]
  exact integrable_sum_poissonConfigLaw_iff hW

/-- A continuous linear map commutes with the Poisson integral of a function integrable on the
window. -/
theorem _root_.ContinuousLinearMap.map_poissonIntegral [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F) {Λ : Measure S}
    {W : Set S} {g : S → E} (hg : IntegrableOn g W Λ) (x : Finset S) :
    L (poissonIntegral Λ W g x) = poissonIntegral Λ W (L ∘ g) x := by
  simp only [poissonIntegral_def, map_sub, map_sum, Function.comp_apply,
    L.integral_comp_comm hg]

/-- **Mean zero.** On a window where the intensity is diffuse the Poisson integral has mean zero:
Campbell's formula gives `∫_W g dΛ` for the mean of the sum. On a window of infinite mass the
Poisson law is zero. -/
@[simp]
theorem integral_poissonIntegral [MeasurableEq S] {Λ : Measure S} {W : Set S}
    [NullSingletonClass (Λ.restrict W)] (g : S → E) :
    ∫ x, poissonIntegral Λ W g x ∂poissonConfigLaw Λ W = 0 := by
  by_cases hW : Λ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top Λ hW]
  have := isProbabilityMeasure_poissonConfigLaw Λ hW
  simp only [poissonIntegral_def]
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  by_cases hg : IntegrableOn g W Λ
  · rw [integral_sub ((integrable_sum_poissonConfigLaw_iff hW).2 hg) (integrable_const _)]
    simp [integral_sum_poissonConfigLaw hW]
  · simp [integral_undef hg, integral_sum_poissonConfigLaw hW]

end Definition

section SecondMoment

variable [MeasurableEq S] {Λ : Measure S} {W : Set S} [NullSingletonClass (Λ.restrict W)]
  {g : S → E}

private theorem poissonIntegral_secondMoment [InnerProductSpace ℝ E] [CompleteSpace E]
    (hW : Λ W ≠ ∞) (hg : MemLp g 2 (Λ.restrict W)) :
    MemLp (poissonIntegral Λ W g) 2 (poissonConfigLaw Λ W) ∧
      (∫ x, ‖poissonIntegral Λ W g x‖ ^ 2 ∂poissonConfigLaw Λ W) =
        ∫ u in W, ‖g u‖ ^ 2 ∂Λ := by
  classical
  have : IsFiniteMeasure (Λ.restrict W) := isFiniteMeasure_restrict.2 hW
  have := isProbabilityMeasure_poissonConfigLaw Λ hW
  have hi := hg.integrable (by norm_num)
  have hp := (integrable_poissonIntegral_iff hW).2 hi
  -- The cross term pairs each point with the centred integral of the remaining configuration.
  have hc : Integrable (fun z : S × Finset S ↦ ⟪g z.1, poissonIntegral Λ W g z.2⟫)
      ((Λ.restrict W).prod (poissonConfigLaw Λ W)) :=
    hi.op_fst_snd continuous_inner ⟨1, by simpa using norm_inner_le_norm (𝕜 := ℝ)⟩ hp
  have hs := integrable_sum_erase_poissonConfigLaw hc
  have he := integral_sum_erase_poissonConfigLaw hc
  dsimp only at hs he
  rw [integral_prod _ hc] at he
  simp only [integral_inner hp, integral_poissonIntegral, inner_zero_right, integral_zero] at he
  have hd := (integrable_sum_poissonConfigLaw_iff hW).2 hg.norm.integrable_sq
  have hm := hp.const_inner (𝕜 := ℝ) (∫ u in W, g u ∂Λ)
  have hsq (x : Finset S) : ‖poissonIntegral Λ W g x‖ ^ 2 =
      (∑ u ∈ x, ‖g u‖ ^ 2) + (∑ u ∈ x, ⟪g u, poissonIntegral Λ W g (x.erase u)⟫) -
        ⟪∫ u in W, g u ∂Λ, poissonIntegral Λ W g x⟫ := by
    rw [← real_inner_self_eq_norm_sq, ← sum_add_distrib]
    conv_lhs => lhs; rw [poissonIntegral_def]
    rw [inner_sub_left, sum_inner]
    congr 1
    refine sum_congr rfl fun u hu ↦ ?_
    have hx := poissonIntegral_insert Λ W g (notMem_erase u x)
    rw [insert_erase hu] at hx
    rw [hx, inner_add_right, real_inner_self_eq_norm_sq]
  rw [memLp_two_iff_integrable_sq_norm hp.aestronglyMeasurable]
  simp_rw [hsq]
  have hds := hd.add hs
  simp only [Pi.add_def] at hds
  refine ⟨hds.sub hm, ?_⟩
  rw [integral_sub hds hm, integral_add hd hs, he]
  simp [integral_inner hp, integral_sum_poissonConfigLaw hW]

/-- The centred Poisson integral is an isometry in second moment for Hilbert-valued functions. -/
theorem integral_norm_poissonIntegral_sq [InnerProductSpace ℝ E] [CompleteSpace E]
    (hW : Λ W ≠ ∞) (hg : MemLp g 2 (Λ.restrict W)) :
    (∫ x, ‖poissonIntegral Λ W g x‖ ^ 2 ∂poissonConfigLaw Λ W) = ∫ u in W, ‖g u‖ ^ 2 ∂Λ :=
  (poissonIntegral_secondMoment hW hg).2

/-- A square-integrable function on the window has a square-integrable Poisson integral. -/
theorem _root_.MeasureTheory.MemLp.poissonIntegral [NormedSpace ℝ E]
    (hg : MemLp g 2 (Λ.restrict W)) :
    MemLp (poissonIntegral Λ W g) 2 (poissonConfigLaw Λ W) := by
  by_cases hW : Λ W = ∞
  · simp [poissonConfigLaw_eq_zero_of_measure_eq_top Λ hW]
  have : IsFiniteMeasure (Λ.restrict W) := isFiniteMeasure_restrict.2 hW
  have := isProbabilityMeasure_poissonConfigLaw Λ hW
  have hn := (poissonIntegral_secondMoment hW hg.norm).1
  have hd := hn.add (memLp_const (∫ u in W, ‖g u‖ ∂Λ))
  have hs := (integrable_sum_poissonConfigLaw_iff hW).2 (hg.integrable (by norm_num))
  rw [funext (poissonIntegral_def Λ W g)]
  apply MemLp.sub _ (memLp_const (∫ u in W, g u ∂Λ))
  refine hd.mono' hs.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  simpa [poissonIntegral_def] using norm_sum_le x g

end SecondMoment

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The characteristic function of the Poisson integral of a measurable function. -/
private theorem charFun_map_poissonIntegral_of_measurable [MeasurableEq S] {Λ : Measure S}
    {W : Set S} [NullSingletonClass (Λ.restrict W)] (hW : Λ W ≠ ∞) {g : S → E} (hg : Measurable g)
    (hi : IntegrableOn g W Λ) (t : E) :
    charFun ((poissonConfigLaw Λ W).map (poissonIntegral Λ W g)) t =
      Complex.exp (∫ u in W, (Complex.exp (⟪t, g u⟫ * Complex.I) - 1 -
        ⟪t, g u⟫ * Complex.I) ∂Λ) := by
  have : IsFiniteMeasure (Λ.restrict W) := isFiniteMeasure_restrict.2 hW
  have hexp : IntegrableOn (fun u ↦ Complex.exp (⟪t, g u⟫ * Complex.I)) W Λ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
      (ae_of_all _ fun u ↦ by simp [Complex.norm_exp_ofReal_mul_I])
  have hθ : IntegrableOn (fun u ↦ (⟪t, g u⟫ : ℂ) * Complex.I) W Λ :=
    ((hi.const_inner t).ofReal).mul_const _
  have hpt (x : Finset S) : Complex.exp (⟪poissonIntegral Λ W g x, t⟫ * Complex.I) =
      (∏ u ∈ x, Complex.exp (⟪t, g u⟫ * Complex.I)) *
        Complex.exp (-(⟪t, ∫ u in W, g u ∂Λ⟫ * Complex.I)) := by
    have hsum : (⟪poissonIntegral Λ W g x, t⟫ : ℂ) * Complex.I =
        ∑ u ∈ x, ⟪t, g u⟫ * Complex.I + -(⟪t, ∫ u in W, g u ∂Λ⟫ * Complex.I) := by
      simp only [poissonIntegral_def, real_inner_comm t, inner_sub_right, inner_sum,
        Complex.ofReal_sub, Complex.ofReal_sum, ← sum_mul]
      ring
    rw [hsum, Complex.exp_add, Complex.exp_sum]
  rw [charFun_apply, integral_map (measurable_poissonIntegral hg).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have hmean : ∫ u in W, (⟪t, g u⟫ : ℂ) * Complex.I ∂Λ = ⟪t, ∫ u in W, g u ∂Λ⟫ * Complex.I := by
    rw [integral_mul_const, integral_complex_ofReal, integral_inner hi]
  simp_rw [hpt, integral_mul_const, integral_prod_poissonConfigLaw hW hexp, ← Complex.exp_add]
  rw [integral_sub (f := fun u ↦ Complex.exp (⟪t, g u⟫ * Complex.I) - 1)
    (hexp.sub (integrable_const _)) hθ, hmean, sub_eq_add_neg _ (_ * Complex.I)]

/-- **Characteristic function of a Poisson integral.** On a window of finite diffuse intensity,
for `g` integrable on the window, the law of the Poisson integral has
characteristic function `exp (∫_W (e^{i⟨t, g⟩} - 1 - i⟨t, g⟩) dΛ)`. -/
theorem charFun_map_poissonIntegral [MeasurableEq S] {Λ : Measure S} {W : Set S}
    [NullSingletonClass (Λ.restrict W)] (hW : Λ W ≠ ∞) {g : S → E}
    (hi : IntegrableOn g W Λ) (t : E) :
    charFun ((poissonConfigLaw Λ W).map (poissonIntegral Λ W g)) t =
      Complex.exp (∫ u in W, (Complex.exp (⟪t, g u⟫ * Complex.I) - 1 -
        ⟪t, g u⟫ * Complex.I) ∂Λ) := by
  -- Replace `g` by a measurable function equal to it almost everywhere on the window.
  obtain ⟨g', hm, hae⟩ : ∃ g' : S → E, Measurable g' ∧ g =ᵐ[Λ.restrict W] g' :=
    ⟨_, hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable, hi.aestronglyMeasurable.ae_eq_mk⟩
  rw [Measure.map_congr (poissonIntegral_congr_ae hae),
    charFun_map_poissonIntegral_of_measurable hW hm (hi.congr_fun_ae hae)]
  congr 1
  exact integral_congr_ae (hae.mono fun _ hu ↦ by simp only [hu])

/-- **Lindeberg central limit theorem for Poisson integrals.** For windows on which the
intensities are diffuse and the Poisson laws are probability measures (so the windows have finite
mass), and measurable `f n` with identity covariance, the Lindeberg condition gives convergence in
distribution of the Poisson integrals to the standard Gaussian. -/
theorem tendstoInDistribution_poissonIntegral_stdGaussian [MeasurableEq S]
    (Λ : ℕ → Measure S) (W : ℕ → Set S) [∀ n, NullSingletonClass ((Λ n).restrict (W n))]
    [∀ n, IsProbabilityMeasure (poissonConfigLaw (Λ n) (W n))] (f : ℕ → S → E)
    (hfm : ∀ n, Measurable (f n))
    (hcov : ∀ n (v : E), ∫ u in W n, ⟪v, f n u⟫ ^ 2 ∂Λ n = ‖v‖ ^ 2)
    (hL : ∀ ε > 0, Tendsto (fun n ↦ ∫⁻ u in W n ∩ {u | ε < ‖f n u‖}, ‖f n u‖ₑ ^ 2 ∂Λ n)
      atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ poissonIntegral (Λ n) (W n) (f n)) atTop id
      (fun n ↦ poissonConfigLaw (Λ n) (W n)) (stdGaussian E) := by
  -- The Poisson law is zero on windows of infinite mass, so the windows have finite mass.
  have hW (n : ℕ) : Λ n (W n) ≠ ∞ := fun h ↦ by
    simpa [poissonConfigLaw_eq_zero_of_measure_eq_top _ h] using
      measure_univ (μ := poissonConfigLaw (Λ n) (W n))
  have hf2 (n : ℕ) : MemLp (f n) 2 ((Λ n).restrict (W n)) :=
    (hfm n).aestronglyMeasurable.memLp_two_of_integral_norm_inner_sq_eq (𝕜 := ℝ) fun v ↦ by
      simpa using hcov n v
  have hi (n : ℕ) : IntegrableOn (f n) (W n) (Λ n) :=
    have : IsFiniteMeasure ((Λ n).restrict (W n)) := isFiniteMeasure_restrict.2 (hW n)
    (hf2 n).integrable one_le_two
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (measurable_poissonIntegral (hfm n)).aemeasurable) aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id, charFun_stdGaussian]
  have hL' : ∀ ε > 0, Tendsto (fun n ↦ ∫⁻ u in {u | ε < ‖f n u‖}, ‖f n u‖ₑ ^ 2
      ∂(Λ n).restrict (W n)) atTop (𝓝 0) := fun ε hε ↦ by
    simpa only [Measure.restrict_restrict (measurableSet_lt measurable_const (hfm _).norm),
      Set.inter_comm] using hL ε hε
  have hlim := tendsto_integral_cexp_sub_one_sub_of_lindeberg (V := ‖t‖ ^ 2)
    (.of_forall fun n ↦ (hf2 n).const_inner t) (by simp only [hcov, tendsto_const_nhds])
    fun ε hε ↦ tendsto_lintegral_inner_of_lindeberg hL' t hε
  rw [← Complex.ofReal_pow, neg_div]
  simp only [charFun_map_poissonIntegral (hW _) (hi _)]
  simpa only [neg_div, Function.comp_def] using (Complex.continuous_exp.tendsto _).comp hlim

/-- **Lindeberg central limit theorem for Poisson integrals** in `EuclideanSpace ℝ ι`, with
the standard Gaussian written as `multivariateGaussian 0 1`. -/
theorem tendstoInDistribution_poissonIntegral {ι : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableEq S] (Λ : ℕ → Measure S) (W : ℕ → Set S)
    [∀ n, NullSingletonClass ((Λ n).restrict (W n))]
    [∀ n, IsProbabilityMeasure (poissonConfigLaw (Λ n) (W n))]
    (f : ℕ → S → EuclideanSpace ℝ ι) (hfm : ∀ n, Measurable (f n))
    (hcov : ∀ n (v : EuclideanSpace ℝ ι), ∫ u in W n, ⟪v, f n u⟫ ^ 2 ∂Λ n = ‖v‖ ^ 2)
    (hL : ∀ ε > 0, Tendsto (fun n ↦ ∫⁻ u in W n ∩ {u | ε < ‖f n u‖}, ‖f n u‖ₑ ^ 2 ∂Λ n)
      atTop (𝓝 0)) :
    TendstoInDistribution (fun n ↦ poissonIntegral (Λ n) (W n) (f n)) atTop id
      (fun n ↦ poissonConfigLaw (Λ n) (W n)) (multivariateGaussian 0 1) := by
  simpa only [multivariateGaussian_zero_one] using
    tendstoInDistribution_poissonIntegral_stdGaussian Λ W f hfm hcov hL

end TauCeti
