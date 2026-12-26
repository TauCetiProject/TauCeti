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
import Mathlib.Probability.HasLawExists
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.CharFun
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.CharFun
import TauCeti.Probability.Distributions.Gaussian.Sum.Real
import TauCeti.Probability.Distributions.Sums
import TauCeti.Probability.Distributions.Uniform.Affine
import TauCeti.Probability.Distributions.Uniform.CharFun
import TauCeti.Probability.HasLaw

/-!
# Exact densities for the local limit theorem for densities

`TauCeti.Probability.localLimit_density` says that, for independent identically distributed real
summands with mean `m` and variance `σ²` satisfying the smoothing condition, the inversion densities
of the normalized sums `Zₙ = (Sₙ - n m) / √n` converge uniformly to the normal density with mean `0`
and variance `σ²`. If the summands are not square integrable, then `σ² = 0` by Mathlib's convention
and the limit is the zero function. For three families of summands, all with finite variance, the
density of `Zₙ` is known exactly, and the theorem becomes a statement about explicit functions.

* Gaussian summands of variance `v ≠ 0`: the density of `Zₙ` is the limiting normal density for
  every `n ≥ 1` (`charFunDensity_gaussian`). For `v = 0` the law of `Zₙ` is a point mass, and the
  inversion density and `gaussianPDFReal 0 0` are both zero by convention.
* Exponential summands of rate `r`: for `n ≥ 2` the density of `Zₙ` is a rescaled Gamma density
  (`charFunDensity_exponential`), so rescaled Gamma densities converge uniformly to the normal
  density with variance `r⁻²` (`eventually_abs_gammaPDFReal_sub_gaussianPDFReal_le`).
* Uniform summands on an interval of length `ℓ`: for `n ≥ 2` the density of `Zₙ` is a rescaled
  Irwin–Hall density (`charFunDensity_uniform`), so rescaled Irwin–Hall densities converge uniformly
  to the normal density with variance `ℓ² / 12`
  (`eventually_abs_irwinHallPDFReal_sub_gaussianPDFReal_le`). At `n = 1 < ν = 2` the inversion
  density is the zero function although `Z₁` has a density, so the conclusion needs `n ≥ ν`; here
  `ν = 1` is unavailable because the characteristic function of a uniform law is not integrable
  (`not_integrable_charFun_uniformMeasure`).

For Bernoulli summands the smoothing condition fails
(`not_integrable_norm_charFun_bernoulliMeasure_pow`) and the inversion density of every `Zₙ` is the
zero function. For nondegenerate Bernoulli summands, with `0 < p < 1`, the conclusion of the local
limit theorem therefore fails (`not_localLimit_density_bernoulli`).

## References

* Sergey G. Bobkov and Arnaud Marsiglietti, *Asymptotic behavior of Rényi entropy in the central
  limit theorem* (extended version), arXiv:1802.10212v1 (2018), §2.
-/

public section

open MeasureTheory ProbabilityTheory Filter Real TauCeti.Probability unitInterval
open scoped NNReal

namespace TauCeti.Examples.LocalLimitDensity

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- For a probability law `μ` satisfying the smoothing condition there is an independent sequence
with law `μ`, and for it the local limit theorem for densities holds with the mean and variance of
`μ`. -/
private theorem exists_iid_localLimit_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {ν : ℕ}
    (hν : Integrable fun t ↦ ‖charFun μ t‖ ^ ν) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ X : ℕ → Ω → ℝ,
      iIndepFun X P ∧ (∀ i, HasLaw (X i) μ P) ∧
      ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
        |Measure.charFunDensity
            (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * ∫ y, y ∂μ)) x -
          gaussianPDFReal 0 (Var[id; μ]).toNNReal x| ≤ ε := by
  obtain ⟨Ω, _, P, X, -, hX, hindep, _⟩ := exists_iid ℕ μ
  rw [← (hX 0).map_eq] at hν
  refine ⟨Ω, _, P, X, hindep, hX, ?_⟩
  simpa only [(hX 0).integral_eq, (hX 0).variance_eq] using
    (localLimit_density _ hindep (fun i ↦ (hX i).identDistrib (hX 0)) ν hν).2

/-! ## Gaussian summands -/

/-- For independent `N(m, v)` summands the inversion density of `Zₙ` is the normal density with mean
`0` and variance `v`, for every `n ≥ 1`: for `v ≠ 0` the error in the local limit theorem is `0`.
For `v = 0` the law of `Zₙ` is the point mass at `0`, which has no density; both sides are then the
zero function by convention. -/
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

/-- For independent exponential summands of rate `r` and `n ≥ 2`, the inversion density of
`Zₙ = (Sₙ - n / r) / √n` is the Gamma density of shape `n` and rate `r`, recentred and rescaled. -/
theorem charFunDensity_exponential {r : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (expMeasure r) P) {n : ℕ} (hn : 2 ≤ n) :
    Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * r⁻¹)) =
      fun x ↦ √(n : ℝ) * gammaPDFReal n r (n * r⁻¹ + √(n : ℝ) * x) := by
  have := hindep.isProbabilityMeasure
  have hr := pos_of_hasLaw_expMeasure (hX 0)
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hsum := iIndepFun.hasLaw_sum_expMeasure
    (hindep.precomp (Fin.val_injective (n := n))) hr fun i ↦ hX i
  have hrange : (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = fun ω ↦ ∑ i : Fin n, X i ω :=
    funext fun ω ↦ Finset.sum_range _
  refine charFunDensity_map_inv_sqrt_mul_sum_sub X hindep (fun i ↦ (hX i).identDistrib (hX 0))
    (ν := 2) ?_ _ hn (continuous_gammaPDFReal hn₁ r)
    (gammaPDFReal_nonneg (one_pos.trans hn₁) hr) ?_
  · rw [(hX 0).map_eq]
    exact integrable_norm_charFun_expMeasure_sq r
  · rw [hrange, hsum.map_eq, Fintype.card_fin, gammaMeasure_eq_withDensity_ofReal]

/-- The density of `Zₙ` for exponential summands of rate `1`, written out: on `[-√n, ∞)` it is
`√n (n + √n x)^(n - 1) exp (-(n + √n x)) / (n - 1)!`. -/
example (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (expMeasure 1) P) {n : ℕ} (hn : 2 ≤ n)
    {x : ℝ} (hx : 0 ≤ n + √(n : ℝ) * x) :
    Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * 1)) x =
      √(n : ℝ) * ((n + √(n : ℝ) * x) ^ (n - 1) * exp (-(n + √(n : ℝ) * x)) /
        (n - 1).factorial) := by
  have h := congrFun (charFunDensity_exponential hindep hX hn) x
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
  obtain ⟨Ω, _, P, X, hindep, hX, h⟩ :=
    exists_iid_localLimit_density (integrable_norm_charFun_expMeasure_sq r)
  rw [integral_id_expMeasure hr, variance_id_expMeasure hr, ← inv_pow] at h
  filter_upwards [h ε hε, eventually_ge_atTop 2] with n hn hn₂ x
  simpa only [charFunDensity_exponential hindep hX hn₂] using hn x

/-! ## Uniform summands -/

/-- For independent uniform summands on `(a, b]` and `n ≥ 2`, the inversion density of
`Zₙ = (Sₙ - n (a + b) / 2) / √n` is the Irwin–Hall density of order `n`, recentred at `n / 2` and
rescaled by `√n / (b - a)`. -/
theorem charFunDensity_uniform {a b : ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (uniformMeasure a b) P) {n : ℕ} (hn : 2 ≤ n) :
    Measure.charFunDensity
        (P.map fun ω ↦ (√(n : ℝ))⁻¹ * (∑ i ∈ Finset.range n, X i ω - n * ((a + b) / 2))) =
      fun x ↦ √(n : ℝ) / (b - a) * irwinHallPDFReal n (n / 2 + √(n : ℝ) / (b - a) * x) := by
  have := hindep.isProbabilityMeasure
  have hba : 0 < b - a := sub_pos.2 (lt_of_hasLaw_uniformMeasure (hX 0))
  have hsum := (hindep.precomp Subtype.val_injective).hasLaw_sum_uniformMeasure
    (s := Finset.range n) (fun i _ ↦ hX i) (Finset.nonempty_range_iff.2 (by omega))
  rw [Finset.card_range] at hsum
  rw [charFunDensity_map_inv_sqrt_mul_sum_sub X hindep (fun i ↦ (hX i).identDistrib (hX 0))
    (ν := 2) (by simpa only [(hX 0).map_eq] using integrable_norm_charFun_uniformMeasure_sq a b)
    _ hn (((continuous_irwinHallPDFReal hn).comp (by fun_prop)).const_mul _)
    (fun y ↦ mul_nonneg (inv_nonneg.2 hba.le) (irwinHallPDFReal_nonneg n _)) hsum.map_eq]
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
  obtain ⟨Ω, _, P, X, hindep, hX, h⟩ :=
    exists_iid_localLimit_density (integrable_norm_charFun_uniformMeasure_sq 0 ℓ)
  rw [integral_id_uniformMeasure hℓ, variance_id_uniformMeasure hℓ.le] at h
  filter_upwards [h ε hε, eventually_ge_atTop 2] with n hn hn₂ x
  simpa only [charFunDensity_uniform hindep hX hn₂, sub_zero] using hn x

/-- For two uniform summands on `(-√3, √3]`, which have variance `1`, the density of `Z₂` at `0` is
`√2 / (2 √3) = 0.408…`, against the value `1 / √(2π) = 0.398…` of the standard normal density. -/
example (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (uniformMeasure (-√3) √3) P) :
    Measure.charFunDensity (P.map fun ω ↦ (√((2 : ℕ) : ℝ))⁻¹ *
      (∑ i ∈ Finset.range 2, X i ω - (2 : ℕ) * ((-√3 + √3) / 2))) 0 = √2 / (2 * √3) := by
  rw [charFunDensity_uniform hindep hX le_rfl]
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
    simpa only [one_mul, neg_add_eq_sub] using (hY.affine_pos_uniformMeasure (-m) one_pos).map_eq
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
  -- Each summand is almost surely a natural number, so the normalized sum is discrete.
  have hnat : ∀ i, ∀ᵐ ω ∂P, ∃ k : ℕ, X i ω = k := fun i ↦
    HasLaw.ae_exists_nat_eq_of_map_natCast <| by
      rw [(hasLaw_natCast_bernoulliMeasure p).map_eq]
      exact hX i
  exact Measure.charFunDensity_of_not_absolutelyContinuous
    (not_absolutelyContinuous_map_comp_sum_of_ae_int (fun i _ ↦ (hX i).aemeasurable)
      (fun i _ ↦ (hnat i).mono fun ω ⟨k, hk⟩ ↦ ⟨k, by simp [hk]⟩)
      fun y ↦ (√(n : ℝ))⁻¹ * (y - n * m))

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

/-- No power of the modulus of the characteristic function of a Bernoulli law is integrable:
otherwise the local limit theorem for densities would give the normalized sums of independent
Bernoulli variables their inversion density, which vanishes, as a density. -/
theorem not_integrable_norm_charFun_bernoulliMeasure_pow (p : I) (ν : ℕ) :
    ¬ Integrable fun t ↦ ‖charFun Ber((1 : ℝ), 0, p) t‖ ^ ν := by
  intro hν
  obtain ⟨Ω, _, P, X, -, hX, hindep, _⟩ := exists_iid ℕ Ber((1 : ℝ), 0, p)
  rw [← (hX 0).map_eq] at hν
  have h := (localLimit_density _ hindep (fun i ↦ (hX i).identDistrib (hX 0)) ν hν).1 ν le_rfl
  -- The law of the normalized sum is a probability measure, but its density is `0`.
  simp only [charFunDensity_bernoulli hX, Pi.zero_apply, ENNReal.ofReal_zero,
    ← Pi.zero_def, withDensity_zero] at h
  exact NeZero.ne _ h

end TauCeti.Examples.LocalLimitDensity
