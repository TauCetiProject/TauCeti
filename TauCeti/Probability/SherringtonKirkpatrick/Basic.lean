/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import TauCeti.Probability.Distributions.Gibbs.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Matrix.PosSemidef.PowerSeries

/-!
# The Sherrington–Kirkpatrick model and the mixed `p`-spin models

A configuration of spins on a finite set `ι` of `N` sites is `x : ι → Bool`, with spins
`σ_i = spin x i = ±1`. In a mixed `p`-spin model the energies `H(x)` of the `2^N` configurations
form a centred Gaussian vector of covariance `E H(x) H(y) = N ξ(R(x, y))`, where
`R(x, y) = (1/N) Σ_i σ_i(x) σ_i(y)` is the overlap and `ξ(t) = Σ_p β_p² t^p`. Together with
independent external fields `h_i` of law `κ`, a configuration has Gibbs weight
`exp(H(x) + Σ_i h_i σ_i(x))`, with a plus sign. The Sherrington–Kirkpatrick model at inverse
temperature `β` is the mixture `ξ(t) = β² t² / 2`.

This file defines the objects of the model and proves that its covariance is a covariance.

* `TauCeti.SherringtonKirkpatrick.Mixture` is a sequence `(β_p)` with `β_0 = 0` and
  `Σ_p 2^p β_p² < ∞`, and `TauCeti.SherringtonKirkpatrick.Mixture.covarianceFunction` is its
  function `ξ`. The series of `ξ` converges absolutely on `[-2, 2]`
  (`TauCeti.SherringtonKirkpatrick.Mixture.summable_coeff_sq_mul_pow`), and it can be
  differentiated termwise on `(-2, 2)`
  (`TauCeti.SherringtonKirkpatrick.Mixture.hasDerivAt_covarianceFunction`); the derivative `ξ'`
  is Mathlib's `deriv`.
* `TauCeti.SherringtonKirkpatrick.Mixture.sherringtonKirkpatrick β` is the
  Sherrington–Kirkpatrick mixture, with `ξ(t) = β² t² / 2` and `ξ'(t) = β² t`.
* `TauCeti.SherringtonKirkpatrick.overlap`, with values in `[-1, 1]`
  (`TauCeti.SherringtonKirkpatrick.abs_overlap_le_one`) and, when there is at least one site,
  equal to `1` on the diagonal.
* `TauCeti.SherringtonKirkpatrick.energyCovariance ξ ι` is the matrix `(N ξ(R(x, y)))_{x, y}`,
  and `TauCeti.SherringtonKirkpatrick.disorderLaw ξ κ ι` is the law of the disorder `(H, h)`: the
  Gaussian law of covariance `energyCovariance ξ ι` times the product of `N` copies of `κ`.
* `TauCeti.SherringtonKirkpatrick.exponent`, the exponent `H(x) + Σ_i h_i σ_i(x)` of the Gibbs
  weight; `TauCeti.SherringtonKirkpatrick.partitionFunction`; the Gibbs law
  `TauCeti.SherringtonKirkpatrick.gibbsLaw` (`TauCeti.gibbs` applied to
  `-(H(x) + Σ_i h_i σ_i(x))` at inverse temperature `1`); and the free energy
  `TauCeti.SherringtonKirkpatrick.freeEnergy ξ κ N = (1/N) E log Z_N` on the sites `Fin N`.

## Main results

* `TauCeti.SherringtonKirkpatrick.posSemidef_energyCovariance`: the matrix `N ξ(R)` is positive
  semidefinite. The overlap matrix is `1/N` times a Gram matrix
  (`TauCeti.SherringtonKirkpatrick.posSemidef_overlap`), and a power series with nonnegative
  coefficients applied entrywise keeps it positive semidefinite
  (`Matrix.PosSemidef.tsum_mul_pow`).
* `TauCeti.SherringtonKirkpatrick.covariance_energy_disorderLaw`: so under the disorder law the
  energies have covariance `N ξ(R(x, y))`.

## References

* D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, 2013,
  Section 1.1 and (3.2)–(3.3). Its Sherrington–Kirkpatrick model has the coupling `b / √N` for
  all ordered pairs, so `ξ(t) = b² t²` and `b = β / √2`.
* M. Talagrand, *Mean Field Models for Spin Glasses. Volume I: Basic Examples*, Springer, 2011,
  Section 1.1, where the Hamiltonian carries a minus sign.
-/

noncomputable section

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ComplexOrder

namespace TauCeti.SherringtonKirkpatrick

/-- The coefficients `β_p` of a mixed `p`-spin model: `β_0 = 0` and `Σ_p 2^p β_p² < ∞`. -/
@[ext]
structure Mixture where
  /-- The inverse temperature `β_p` of the pure `p`-spin term. -/
  coeff : ℕ → ℝ
  coeff_zero : coeff 0 = 0
  summable : Summable fun p ↦ 2 ^ p * coeff p ^ 2

namespace Mixture

variable (ξ : Mixture)

/-- The covariance function `ξ(t) = Σ_p β_p² t^p` of the mixture: the energies of two
configurations with overlap `R` have covariance `N ξ(R)`. -/
def covarianceFunction (t : ℝ) : ℝ := ∑' p, ξ.coeff p ^ 2 * t ^ p

theorem covarianceFunction_def (t : ℝ) : ξ.covarianceFunction t = ∑' p, ξ.coeff p ^ 2 * t ^ p :=
  (rfl)

/-- The series of `ξ(t)` converges absolutely for `|t| ≤ 2`. -/
theorem summable_coeff_sq_mul_pow {t : ℝ} (ht : |t| ≤ 2) :
    Summable fun p ↦ ξ.coeff p ^ 2 * t ^ p := by
  refine Summable.of_norm_bounded ξ.summable fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht p) (sq_nonneg _)

/-- **The covariance function can be differentiated termwise** on `(-2, 2)`:
`ξ'(t) = Σ_p p β_p² t^(p-1)`. -/
theorem hasDerivAt_covarianceFunction {t : ℝ} (ht : |t| < 2) :
    HasDerivAt ξ.covarianceFunction (∑' p : ℕ, ξ.coeff p ^ 2 * (p * t ^ (p - 1))) t := by
  have hrad := FormalMultilinearSeries.le_radius_ofScalars_of_summable_at
    (ξ.summable_coeff_sq_mul_pow (t := 2) abs_two.le)
  have ht2 : ‖t‖ₑ < ‖(2 : ℝ)‖₊ := ENNReal.coe_lt_coe.2 (NNReal.coe_lt_coe.1 (by simpa using ht))
  rw [show ξ.covarianceFunction = fun z ↦ ∑' p, ξ.coeff p ^ 2 * z ^ p from
    funext ξ.covarianceFunction_def]
  exact hasDerivAt_tsum_mul_pow _ (ht2.trans_le hrad)

/-- The Sherrington–Kirkpatrick mixture at inverse temperature `β`: the only nonzero coefficient
is `β_2 = β / √2`, so that `ξ(t) = β² t² / 2`. -/
def sherringtonKirkpatrick (β : ℝ) : Mixture where
  coeff p := if p = 2 then β / √2 else 0
  coeff_zero := by simp
  summable := summable_of_ne_finset_zero (s := {2}) fun p hp ↦ by
    simp [show p ≠ 2 by simpa using hp]

theorem sherringtonKirkpatrick_coeff (β : ℝ) (p : ℕ) :
    (sherringtonKirkpatrick β).coeff p = if p = 2 then β / √2 else 0 :=
  (rfl)

@[simp]
theorem covarianceFunction_sherringtonKirkpatrick (β t : ℝ) :
    (sherringtonKirkpatrick β).covarianceFunction t = β ^ 2 * t ^ 2 / 2 := by
  rw [covarianceFunction_def,
    tsum_eq_single 2 fun p hp ↦ by simp [sherringtonKirkpatrick_coeff, hp]]
  have h2 : (β / √2) ^ 2 = β ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt zero_le_two]
  simp only [sherringtonKirkpatrick_coeff, ↓reduceIte, h2]
  ring

@[simp]
theorem deriv_covarianceFunction_sherringtonKirkpatrick (β t : ℝ) :
    deriv (sherringtonKirkpatrick β).covarianceFunction t = β ^ 2 * t := by
  have h : (sherringtonKirkpatrick β).covarianceFunction = fun t ↦ β ^ 2 * t ^ 2 / 2 :=
    funext (covarianceFunction_sherringtonKirkpatrick β)
  rw [h]
  simp only [deriv_div_const, deriv_const_mul_field', deriv_pow_field]
  push_cast
  ring

end Mixture

variable {ι : Type*} [Fintype ι]

/-- The overlap `R(x, y) = (1/N) Σ_i σ_i(x) σ_i(y)` of two configurations of the `N` sites `ι`, the
normalized dot product of their spin vectors; it is `0` when there are no sites. -/
def overlap (x y : ι → Bool) : ℝ := spin x ⬝ᵥ spin y / Fintype.card ι

theorem overlap_def (x y : ι → Bool) : overlap x y = spin x ⬝ᵥ spin y / Fintype.card ι :=
  (rfl)

theorem overlap_comm (x y : ι → Bool) : overlap x y = overlap y x := by
  rw [overlap_def, overlap_def, dotProduct_comm]

@[simp]
theorem overlap_self [Nonempty ι] (x : ι → Bool) : overlap x x = 1 := by
  simp [overlap_def, dotProduct, Fintype.card_ne_zero]

theorem abs_overlap_le_one (x y : ι → Bool) : |overlap x y| ≤ 1 := by
  rw [overlap_def, abs_div, Nat.abs_cast, dotProduct]
  refine div_le_one_of_le₀ ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg _)
  simp [abs_mul, abs_spin]

/-- The overlap matrix `(R(x, y))_{x, y}` is positive semidefinite: it is `1/N` times the Gram
matrix of the spin vectors. -/
theorem posSemidef_overlap : (Matrix.of fun x y : ι → Bool ↦ overlap x y).PosSemidef := by
  let A : Matrix ι (ι → Bool) ℝ := Matrix.of fun i x ↦ spin x i
  have h : (Matrix.of fun x y : ι → Bool ↦ overlap x y) =
      ((Fintype.card ι : ℝ)⁻¹) • (Aᴴ * A) := by
    ext x y
    simp [A, overlap_def, dotProduct, Matrix.mul_apply, div_eq_inv_mul]
  rw [h]
  exact (posSemidef_conjTranspose_mul_self A).smul (by positivity)

/-- The covariance matrix `N ξ(R(x, y))` of the energy field. -/
def energyCovariance (ξ : Mixture) (ι : Type*) [Fintype ι] :
    Matrix (ι → Bool) (ι → Bool) ℝ :=
  Matrix.of fun x y ↦ Fintype.card ι * ξ.covarianceFunction (overlap x y)

theorem energyCovariance_apply (ξ : Mixture) (x y : ι → Bool) :
    energyCovariance ξ ι x y = Fintype.card ι * ξ.covarianceFunction (overlap x y) :=
  (rfl)

/-- **The covariance of the energy field is positive semidefinite**, so that a centred Gaussian
energy field with this covariance exists. -/
theorem posSemidef_energyCovariance (ξ : Mixture) : (energyCovariance ξ ι).PosSemidef := by
  have h : energyCovariance ξ ι = Matrix.of fun x y ↦
      ∑' p, (Fintype.card ι * ξ.coeff p ^ 2) * overlap x y ^ p := by
    ext x y
    simp only [energyCovariance_apply, Matrix.of_apply, Mixture.covarianceFunction_def, mul_assoc,
      tsum_mul_left]
  rw [h]
  refine posSemidef_overlap.tsum_mul_pow (fun p ↦ by positivity) fun x y ↦ ?_
  simp only [mul_assoc]
  exact (ξ.summable_coeff_sq_mul_pow ((abs_overlap_le_one x y).trans one_le_two)).mul_left _

/-- A realisation of the disorder on the sites `ι`: the energy field `H`, indexed by the
configurations, and the external fields `h`. -/
abbrev Disorder (ι : Type*) : Type _ :=
  EuclideanSpace ℝ (ι → Bool) × (ι → ℝ)

/-- The exponent `H(x) + Σ_i h_i σ_i(x)` of the Gibbs weight of a configuration (Panchenko's
Hamiltonian): the Gibbs weight of `x` is `exp` of it, so `TauCeti.gibbs` is applied to its
negative. -/
def exponent (ω : Disorder ι) (x : ι → Bool) : ℝ := ω.1 x + ∑ i, ω.2 i * spin x i

theorem exponent_def (ω : Disorder ι) (x : ι → Bool) :
    exponent ω x = ω.1 x + ∑ i, ω.2 i * spin x i :=
  (rfl)

variable [DecidableEq ι]

/-- The law of the disorder: a centred Gaussian field of covariance `N ξ(R)` and independent
external fields of law `κ`. -/
def disorderLaw (ξ : Mixture) (κ : Measure ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure (Disorder ι) :=
  (multivariateGaussian 0 (energyCovariance ξ ι)).prod (Measure.pi fun _ ↦ κ)

theorem disorderLaw_def (ξ : Mixture) (κ : Measure ℝ) :
    disorderLaw ξ κ ι =
      (multivariateGaussian 0 (energyCovariance ξ ι)).prod (Measure.pi fun _ ↦ κ) :=
  (rfl)

instance isProbabilityMeasure_disorderLaw (ξ : Mixture) (κ : Measure ℝ)
    [IsProbabilityMeasure κ] : IsProbabilityMeasure (disorderLaw ξ κ ι) :=
  inferInstanceAs (IsProbabilityMeasure ((multivariateGaussian _ _).prod (Measure.pi _)))

/-- **The covariance of the energy field.** Under the disorder law, the energies of two
configurations have covariance `N ξ(R(x, y))`. -/
theorem covariance_energy_disorderLaw (ξ : Mixture) (κ : Measure ℝ) [IsProbabilityMeasure κ]
    (x y : ι → Bool) :
    cov[fun ω : Disorder ι ↦ ω.1 x, fun ω ↦ ω.1 y; disorderLaw ξ κ ι] =
      Fintype.card ι * ξ.covarianceFunction (overlap x y) := by
  have hfst : (disorderLaw ξ κ ι).map Prod.fst =
      multivariateGaussian 0 (energyCovariance ξ ι) := by
    simp [disorderLaw_def]
  rw [← energyCovariance_apply,
    ← covariance_eval_multivariateGaussian (μ := 0) (posSemidef_energyCovariance ξ), ← hfst,
    covariance_map_fun (by fun_prop) (by fun_prop) measurable_fst.aemeasurable]

/-- The partition function `Z = Σ_x exp(H(x) + Σ_i h_i σ_i(x))`. -/
def partitionFunction (ω : Disorder ι) : ℝ := ∑ x, Real.exp (exponent ω x)

theorem partitionFunction_def (ω : Disorder ι) :
    partitionFunction ω = ∑ x, Real.exp (exponent ω x) :=
  (rfl)

theorem partitionFunction_pos (ω : Disorder ι) : 0 < partitionFunction ω :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨fun _ ↦ false, Finset.mem_univ _⟩

/-- The Gibbs law, of mass proportional to `exp(H(x) + Σ_i h_i σ_i(x))`. -/
def gibbsLaw (ω : Disorder ι) : Measure (ι → Bool) := gibbs (fun x ↦ -exponent ω x) 1

omit [DecidableEq ι] in
theorem gibbsLaw_def (ω : Disorder ι) : gibbsLaw ω = gibbs (fun x ↦ -exponent ω x) 1 :=
  (rfl)

instance isProbabilityMeasure_gibbsLaw (ω : Disorder ι) : IsProbabilityMeasure (gibbsLaw ω) :=
  inferInstanceAs (IsProbabilityMeasure (gibbs _ _))

theorem gibbsLaw_real_singleton (ω : Disorder ι) (x : ι → Bool) :
    (gibbsLaw ω).real {x} = Real.exp (exponent ω x) / partitionFunction ω := by
  simp only [gibbsLaw_def, gibbs_real_singleton, partitionFunction_def, one_mul, neg_neg]

/-- The free energy `F_N = (1/N) E log Z_N` of the model on `N` sites. -/
def freeEnergy (ξ : Mixture) (κ : Measure ℝ) (N : ℕ) : ℝ :=
  (∫ ω, Real.log (partitionFunction ω) ∂disorderLaw ξ κ (Fin N)) / N

theorem freeEnergy_def (ξ : Mixture) (κ : Measure ℝ) (N : ℕ) :
    freeEnergy ξ κ N = (∫ ω, Real.log (partitionFunction ω) ∂disorderLaw ξ κ (Fin N)) / N :=
  (rfl)

end TauCeti.SherringtonKirkpatrick
