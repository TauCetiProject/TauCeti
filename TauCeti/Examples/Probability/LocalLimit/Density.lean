/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import TauCeti.Probability.Distributions.IrwinHall.PDF
public import TauCeti.Probability.LocalLimit.Density
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.WithDensity
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Distributions.Uniform.Affine
import TauCeti.Probability.Distributions.Uniform.CharFun
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Exact densities for the local limit theorem for densities

`TauCeti.Probability.localLimit_density` says that, under the smoothing condition, the inversion
densities of the normalized sums `Zₙ = (Sₙ - n m) / √n` converge uniformly to a normal density. For
three families of summands the density of `Zₙ` is known exactly, and the theorem becomes a statement
about explicit functions.

* Gaussian summands: the density of `Zₙ` is the limiting normal density for every `n ≥ 1`
  (`charFunDensity_gaussian`).
* Exponential summands of rate `r`: for `n ≥ 2` the density of `Zₙ` is a rescaled Gamma density
  (`charFunDensity_exponential`), so rescaled Gamma densities converge uniformly to the normal
  density with variance `r⁻²` (`eventually_abs_gammaPDFReal_sub_gaussianPDFReal_le`).
* Uniform summands on an interval of length `ℓ`: for `n ≥ 2` the density of `Zₙ` is a rescaled
  Irwin–Hall density (`charFunDensity_uniform`), so rescaled Irwin–Hall densities converge uniformly
  to the normal density with variance `ℓ² / 12`
  (`eventually_abs_irwinHallPDFReal_sub_gaussianPDFReal_le`). At `n = 1` the inversion density is
  the zero function, although `Z₁` has a density: the exponent `ν = 2` of the smoothing condition
  cannot be replaced by `1`.

For Bernoulli summands the smoothing condition fails, the inversion density of every `Zₙ` is the
zero function, and the conclusion of the local limit theorem fails with it.

## References

* Sergey G. Bobkov and Arnaud Marsiglietti, *Asymptotic behavior of Rényi entropy in the central
  limit theorem* (extended version), arXiv:1802.10212v1 (2018), §2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real TauCeti.Probability unitInterval
open scoped NNReal

namespace TauCeti.Examples.LocalLimitDensity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The coordinates of an infinite power of a law on `ℝ` are independent with that law. -/
private theorem iIndepFun_and_hasLaw_infinitePi (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ : ℕ ↦ μ) ∧
      ∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  ⟨iIndepFun_infinitePi (X := fun _ x ↦ x) (by fun_prop),
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i).hasLaw⟩

/-- A law with a bounded density satisfies the smoothing condition with exponent `2`. -/
private theorem integrable_norm_charFun_sq {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, f x ≤ C) (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    Integrable fun t ↦ ‖charFun μ t‖ ^ 2 := by
  have h := memLp_charFun_withDensity_two_of_ae_le hf.ennreal_ofReal.aemeasurable
    (C := C.toNNReal) (ae_of_all _ fun x ↦ ENNReal.ofReal_le_ofReal (hC x))
  rw [← hμ] at h
  exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

/-! ## Gaussian summands -/

/-- For independent `N(m, v)` summands the inversion density of `Zₙ` is the normal density with mean
`0` and variance `v`, for every `n ≥ 1`: the error in the local limit theorem is `0`. -/
theorem charFunDensity_gaussian {m : ℝ} {v : ℝ≥0} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (gaussianReal m v) P) {n : ℕ} (hn : n ≠ 0) :
    Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * m)) =
      gaussianPDFReal 0 v := by
  have hsum := hindep.hasLaw_finset_sum_convolutionPower hX (Finset.range n)
  rw [Finset.card_range, gaussianReal_convolutionPower] at hsum
  have h := gaussianReal_const_mul (gaussianReal_sub_const hsum (n * m)) (√(n : ℝ))⁻¹
  have hv : (.mk ((√(n : ℝ))⁻¹ ^ 2) (sq_nonneg _) * (n * v) : ℝ≥0) = v := by
    ext
    push_cast
    rw [inv_pow, Real.sq_sqrt n.cast_nonneg]
    field_simp
  rw [sub_self, mul_zero, hv] at h
  rw [← charFunDensity_gaussianReal, ← h.map_eq]
  simp only [Finset.sum_apply]

/-! ## Exponential summands -/

/-- The exponential law satisfies the smoothing condition with exponent `2`. -/
private theorem integrable_norm_charFun_expMeasure_sq {r : ℝ} (hr : 0 < r) :
    Integrable fun t ↦ ‖charFun (expMeasure r) t‖ ^ 2 := by
  refine integrable_norm_charFun_sq (measurable_exponentialPDFReal r) (C := r) (fun x ↦ ?_) rfl
  rw [exponentialPDFReal, gammaPDFReal]
  split_ifs with hx
  · simpa using mul_le_of_le_one_right hr.le
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr.le hx)))
  · exact hr.le

/-- For independent exponential summands of rate `r` and `n ≥ 2`, the inversion density of
`Zₙ = (Sₙ - n / r) / √n` is the Gamma density of shape `n` and rate `r`, recentred and rescaled. -/
theorem charFunDensity_exponential {r : ℝ} (hr : 0 < r) (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (expMeasure r) P) {n : ℕ} (hn : 2 ≤ n) :
    Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * r⁻¹)) =
      fun x ↦ √(n : ℝ) * gammaPDFReal n r (n * r⁻¹ + √(n : ℝ) * x) := by
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have hsum := hindep.hasLaw_sum_gammaMeasure (a := fun _ ↦ (1 : ℝ)) (s := Finset.range n) hr
    (Finset.nonempty_range_iff.2 (by omega)) (fun _ _ ↦ one_pos) (fun i _ ↦ hX i)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  refine charFunDensity_map_inv_sqrt_mul_sum_sub X hindep (fun i ↦ (hX i).identDistrib (hX 0))
    (ν := 2) ?_ _ hn (continuous_gammaPDFReal hn₁ r)
    (gammaPDFReal_nonneg (one_pos.trans hn₁) hr) ?_
  · rw [(hX 0).map_eq]
    exact integrable_norm_charFun_expMeasure_sq hr
  · rw [hsum.map_eq, gammaMeasure_eq_withDensity_ofReal]

/-- The density of `Zₙ` for exponential summands of rate `1`, written out: on `[-√n, ∞)` it is
`√n (n + √n x)^(n - 1) exp (-(n + √n x)) / (n - 1)!`. -/
example (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure 1) P) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : 0 ≤ n + √(n : ℝ) * x) :
    Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * 1)) x =
      √(n : ℝ) * ((n + √(n : ℝ) * x) ^ (n - 1) * exp (-(n + √(n : ℝ) * x)) /
        (n - 1).factorial) := by
  have h := congrFun (charFunDensity_exponential one_pos hindep hX hn) x
  rw [inv_one] at h
  rw [h, mul_one, gammaPDFReal_nat_eq (by omega) hx]
  simp only [one_pow, one_mul]
  ring

/-- **Local limit theorem for Gamma densities.** The Gamma densities of shape `n` and rate `r`,
recentred at their mean `n / r` and rescaled by `√n`, converge uniformly on the line to the normal
density with mean `0` and variance `r⁻²`. -/
theorem eventually_abs_gammaPDFReal_sub_gaussianPDFReal_le {r : ℝ} (hr : 0 < r) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |√(n : ℝ) * gammaPDFReal n r (n * r⁻¹ + √(n : ℝ) * x) -
        gaussianPDFReal 0 (r⁻¹ ^ 2).toNNReal x| ≤ ε := by
  intro ε hε
  have := isProbabilityMeasure_expMeasure hr
  obtain ⟨hindep, hX⟩ := iIndepFun_and_hasLaw_infinitePi (expMeasure r)
  have hν := integrable_norm_charFun_expMeasure_sq hr
  rw [← (hX 0).map_eq] at hν
  have h := (localLimit_density _ hindep (fun i ↦ (hX i).identDistrib (hX 0)) 2 hν).2 ε hε
  rw [(hX 0).integral_eq, integral_id_expMeasure hr, (hX 0).variance_eq,
    variance_id_expMeasure hr] at h
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn₂ x
  simpa [charFunDensity_exponential hr hindep hX hn₂] using hn x

/-! ## Uniform summands -/

/-- A uniform law on an interval satisfies the smoothing condition with exponent `2`. -/
private theorem integrable_norm_charFun_uniformMeasure_sq {a b : ℝ} (hab : a < b) :
    Integrable fun t ↦ ‖charFun (uniformMeasure a b) t‖ ^ 2 := by
  refine integrable_norm_charFun_sq (measurable_uniformPDFReal (a := a) (b := b))
    (C := (b - a)⁻¹) (fun x ↦ ?_) ?_
  · by_cases hx : x ∈ Set.Ioc a b
    · rw [uniformPDFReal_of_mem hx]
    · rw [uniformPDFReal_of_notMem hx]
      exact inv_nonneg.2 (sub_nonneg.2 hab.le)
  · simp_rw [uniformMeasure_eq_withDensity, uniformPDF_eq_ofReal_uniformPDFReal]

/-- The sum of `n ≥ 1` independent uniform variables on `(a, b]` has the Irwin–Hall density,
translated by `n a` and scaled by `b - a`. -/
private theorem map_sum_uniform {a b : ℝ} (hab : a < b) (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformMeasure a b) P) {n : ℕ} (hn : 0 < n) :
    P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = volume.withDensity fun y ↦
      ENNReal.ofReal ((b - a)⁻¹ * irwinHallPDFReal n ((y - n * a) / (b - a))) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hsum := (hindep.hasLaw_finset_sum_convolutionPower hX (Finset.range n)).map_eq
  have hunif : uniformMeasure a b = (uniformMeasure 0 1).map fun x ↦ (b - a) • x + a := by
    simpa [add_comm] using (uniformMeasure_map_affine_pos 0 1 a hba).symm
  rw [Finset.card_range, hunif, Measure.convolutionPower_map_smul_add, ← irwinHallMeasure_def,
    irwinHallMeasure_eq_withDensity hn] at hsum
  have haff := map_affine_withDensity_volume (a := n * a) (irwinHallPDF n) hba.ne'
  simp only [smul_eq_mul, nsmul_eq_mul, add_comm _ ((n : ℝ) * a), haff] at hsum
  simp only [← Finset.sum_apply]
  refine hsum.trans (congrArg _ (funext fun y ↦ ?_))
  rw [affineDensity_apply, abs_of_pos hba, irwinHallPDF_eq_ofReal,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hba.le)]

/-- For independent uniform summands on `(a, b]` and `n ≥ 2`, the inversion density of
`Zₙ = (Sₙ - n (a + b) / 2) / √n` is the Irwin–Hall density of order `n`, recentred at `n / 2` and
rescaled by `√n / (b - a)`. -/
theorem charFunDensity_uniform {a b : ℝ} (hab : a < b) (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformMeasure a b) P) {n : ℕ} (hn : 2 ≤ n) :
    Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * ((a + b) / 2))) =
      fun x ↦ √(n : ℝ) / (b - a) * irwinHallPDFReal n (n / 2 + √(n : ℝ) / (b - a) * x) := by
  have hba : 0 < b - a := sub_pos.2 hab
  rw [charFunDensity_map_inv_sqrt_mul_sum_sub X hindep (fun i ↦ (hX i).identDistrib (hX 0))
    (ν := 2) (by simpa only [(hX 0).map_eq] using integrable_norm_charFun_uniformMeasure_sq hab)
    _ hn (((continuous_irwinHallPDFReal hn).comp (by fun_prop)).const_mul _)
    (fun y ↦ mul_nonneg (inv_nonneg.2 hba.le) (irwinHallPDFReal_nonneg n _))
    (map_sum_uniform hab hindep hX (by omega))]
  funext x
  have harg : (n * ((a + b) / 2) + √(n : ℝ) * x - n * a) / (b - a) =
      n / 2 + √(n : ℝ) / (b - a) * x := by
    field_simp
    ring
  rw [Function.comp_apply, harg, ← mul_assoc, ← div_eq_mul_inv]

/-- **Local limit theorem for Irwin–Hall densities.** The Irwin–Hall densities of order `n`,
recentred at their mean `n / 2` and rescaled by `√n / ℓ`, converge uniformly on the line to the
normal density with mean `0` and variance `ℓ² / 12`. -/
theorem eventually_abs_irwinHallPDFReal_sub_gaussianPDFReal_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |√(n : ℝ) / ℓ * irwinHallPDFReal n (n / 2 + √(n : ℝ) / ℓ * x) -
        gaussianPDFReal 0 (ℓ ^ 2 / 12).toNNReal x| ≤ ε := by
  intro ε hε
  have := isProbabilityMeasure_uniformMeasure hℓ
  obtain ⟨hindep, hX⟩ := iIndepFun_and_hasLaw_infinitePi (uniformMeasure 0 ℓ)
  have hν := integrable_norm_charFun_uniformMeasure_sq hℓ
  rw [← (hX 0).map_eq] at hν
  have h := (localLimit_density _ hindep (fun i ↦ (hX i).identDistrib (hX 0)) 2 hν).2 ε hε
  rw [(hX 0).integral_eq, integral_id_uniformMeasure hℓ, (hX 0).variance_eq,
    variance_id_uniformMeasure hℓ.le] at h
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn₂ x
  simpa only [charFunDensity_uniform hℓ hindep hX hn₂, sub_zero] using hn x

/-- For two uniform summands on `(-√3, √3]`, which have variance `1`, the density of `Z₂` at `0` is
`√2 / (2 √3) = 0.408…`, against the value `1 / √(2π) = 0.398…` of the standard normal density. -/
example (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (uniformMeasure (-√3) √3) P) :
    Measure.charFunDensity (P.map fun ω ↦ (√((2 : ℕ) : ℝ))⁻¹ *
      (∑ i ∈ Finset.range 2, X i ω - (2 : ℕ) * ((-√3 + √3) / 2))) 0 = √2 / (2 * √3) := by
  have h3 : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  rw [charFunDensity_uniform (by linarith) hindep hX le_rfl]
  simp only [irwinHallPDFReal_eq le_rfl]
  norm_num [Finset.sum_range_succ]
  ring

/-- For one uniform summand the inversion density of `Z₁` is the zero function, although `Z₁` has a
bounded density: its characteristic function is not integrable. -/
example {a b : ℝ} (hab : a < b) {Y : Ω → ℝ} (hY : HasLaw Y (uniformMeasure a b) P) (m : ℝ) :
    P.map (fun ω ↦ Y ω - m) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (uniformPDFReal (a - m) (b - m) x)) ∧
      Measure.charFunDensity (P.map fun ω ↦ Y ω - m) = 0 := by
  have hlaw : P.map (fun ω ↦ Y ω - m) = uniformMeasure (a - m) (b - m) := by
    have h := uniformMeasure_map_affine_pos a b (-m) one_pos
    simp only [one_mul, neg_add_eq_sub] at h
    rw [← h, ← hY.map_eq, AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]
    rfl
  rw [hlaw]
  refine ⟨?_, funext (Measure.charFunDensity_of_not_integrable
    (not_integrable_charFun_uniformMeasure (sub_lt_sub_right hab m)))⟩
  simp_rw [uniformMeasure_eq_withDensity, uniformPDF_eq_ofReal_uniformPDFReal]

/-! ## Bernoulli summands: the smoothing condition is needed -/

/-- For Bernoulli summands the normalized sums are discrete, so their inversion densities vanish.
No independence is needed. -/
theorem charFunDensity_bernoulli {p : I} (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P)
    (m : ℝ) (n : ℕ) :
    Measure.charFunDensity
      (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * m)) = 0 := by
  have := (hX 0).isProbabilityMeasure
  refine Measure.charFunDensity_of_not_absolutelyContinuous fun hac ↦ ?_
  -- The normalized sum takes values in a countable set.
  set s := Set.range fun k : ℕ ↦ (√(n : ℝ))⁻¹ * ((k : ℝ) - n * m)
  have hs : s.Countable := Set.countable_range _
  have hm : AEMeasurable (fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * m)) P :=
    ((Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).aemeasurable).sub_const _).const_mul _
  have hnull := hac (hs.measure_zero volume)
  rw [Measure.map_apply_of_aemeasurable hm hs.measurableSet] at hnull
  have hval : ∀ᵐ ω ∂P, ∀ i, X i ω = 1 ∨ X i ω = 0 := ae_all_iff.2 fun i ↦ by
    have hs₂ : MeasurableSet {x : ℝ | x = 1 ∨ x = 0} :=
      (measurableSet_singleton 1).union (measurableSet_singleton 0)
    refine (ae_map_iff (hX i).aemeasurable hs₂).1 ?_
    rw [(hX i).map_eq]
    exact ae_iff.2 (bernoulliMeasure_apply_of_notMem_of_notMem p hs₂.compl (by simp) (by simp))
  obtain ⟨ω, hω, h⟩ := ((measure_eq_zero_iff_ae_notMem.1 hnull).and hval).exists
  have hsum : ∑ i ∈ Finset.range n, X i ω ∈ (Nat.castRingHom ℝ).rangeS :=
    sum_mem fun i _ ↦ by
      rcases h i with h | h
      · rw [h]; exact one_mem _
      · rw [h]; exact zero_mem _
  obtain ⟨k, hk⟩ := hsum
  exact hω ⟨k, by simp only [← hk, Nat.coe_castRingHom]⟩

/-- For nondegenerate Bernoulli summands the conclusion of the local limit theorem for densities
fails: the inversion densities are `0`, and the normal density is positive at `0`. -/
theorem not_localLimit_density_bernoulli {p : I} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) (hX : ∀ i, HasLaw (X i) Ber((1 : ℝ), 0, p) P) :
    ¬ ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |Measure.charFunDensity
          (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * P[X 0])) x -
        gaussianPDFReal 0 (Var[X 0; P]).toNNReal x| ≤ ε := by
  intro h
  have hv : (Var[X 0; P]).toNNReal ≠ 0 := by
    rw [variance_of_hasLaw_bernoulliMeasure (hX 0)]
    simpa using mul_pos hp₀ (sub_pos.2 hp₁)
  have hpos := gaussianPDFReal_pos 0 _ 0 hv
  obtain ⟨n, hn⟩ := (h _ (half_pos hpos)).exists
  have h₀ := hn 0
  rw [charFunDensity_bernoulli hX, Pi.zero_apply, zero_sub, abs_neg, abs_of_pos hpos] at h₀
  linarith

/-- No power of the modulus of the characteristic function of a nondegenerate Bernoulli law is
integrable: otherwise the local limit theorem for densities would apply. -/
example {p : I} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1) (ν : ℕ) :
    ¬ Integrable fun t ↦ ‖charFun Ber((1 : ℝ), 0, p) t‖ ^ ν := by
  intro hν
  obtain ⟨hindep, hX⟩ := iIndepFun_and_hasLaw_infinitePi Ber((1 : ℝ), 0, p)
  rw [← (hX 0).map_eq] at hν
  exact not_localLimit_density_bernoulli hp₀ hp₁ hX
    (localLimit_density _ hindep (fun i ↦ (hX i).identDistrib (hX 0)) ν hν).2

end TauCeti.Examples.LocalLimitDensity
