/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.SpecialFunctions.Pow.Vandermonde
import TauCeti.Data.Fin.StrictAnti
import TauCeti.LinearAlgebra.Vandermonde
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Topology.Order.FiniteFamily

/-!
# Beta ensembles with a general one-particle weight

For a real exponent `β`, a one-particle weight `w : ℝ → ℝ` and a size `n`, this file studies the
measure on `Fin n → ℝ` whose density with respect to Lebesgue measure is the weight

`∏ᵢ w(xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β`

divided by its integral `Z`, the partition function. Write `W` for the weight. For a one-particle
weight `w` that takes negative values the density is `max (W(x) / Z) 0`, since a measure has a
nonnegative density.

The Laguerre ensemble has `w(t) = 1_{t > 0} t ^ α e^{-β t / 2}`
(`TauCeti.Probability.laguerreBetaEnsemble`) and the Jacobi ensemble has
`w(t) = 1_{0 < t < 1} t ^ a (1 - t) ^ b` (`TauCeti.Probability.jacobiBetaEnsemble`). This file
proves the results that do not depend on the choice of the weight.

## Main definitions

* `TauCeti.Probability.oneBodyBetaWeight`: the unnormalized weight.
* `TauCeti.Probability.oneBodyBetaPartition`: its integral, the partition function.
* `TauCeti.Probability.oneBodyBetaEnsemble`: the measure with density `max (W(x) / Z) 0`.

## Main results

* `TauCeti.Probability.isProbabilityMeasure_oneBodyBetaEnsemble`: the ensemble is a probability
  measure when `w` is nonnegative and the partition function is positive.
* `TauCeti.Probability.oneBodyBetaPartition_const_mul`,
  `TauCeti.Probability.oneBodyBetaPartition_eq_rpow_mul_comp_const_mul`: the partition functions for
  the one-particle weights `a w(t)` and `w(c t)`.
* `TauCeti.Probability.oneBodyBetaEnsemble_zero_size`: the ensemble without particles.
* `TauCeti.Probability.oneBodyBetaEnsemble_zero_left`: for `β = 0` and an almost everywhere
  nonnegative weight `w` the ensemble is the product of copies of the measure with the density
  `w / ∫ w`. So for `0 < ∫ w` the particles are independent, each with this density.
* `TauCeti.Probability.withDensity_prod_oneBodyBetaEnsemble`: a density `∏ᵢ u(xᵢ)` replaces the
  one-particle weight `w` by `w u`, up to the quotient of the partition functions.
* `TauCeti.Probability.measurePreserving_comp_perm_oneBodyBetaEnsemble`: permutation invariance.
* `TauCeti.Probability.oneBodyBetaEnsemble_setOf_strictAnti`: the strictly decreasing chamber has
  mass `1 / n!` when the ensemble is a probability measure, and then
  `TauCeti.Probability.isProbabilityMeasure_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble`:
  `n!` times the restriction to the chamber is a probability measure.
* `TauCeti.Probability.map_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble`: the law of a
  symmetric statistic.
* `TauCeti.Probability.smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble_eq_withDensity` and
  `TauCeti.Probability.smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble_indicator_eq_withDensity`:
  the density of `n!` times the restriction to the chamber, for a general weight and for a weight
  supported on a given set.
* `TauCeti.Probability.lintegral_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble`: integrals
  against `n!` times the restriction to the chamber.
* `TauCeti.Probability.oneBodyBetaEnsemble_one_map_eval_zero`: for `n = 1` the ensemble has
  the density `max (w(t) / ∫ w) 0`.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010),
  Chapters 1 and 3.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.Probability

variable {β : ℝ} {w : ℝ → ℝ} {n : ℕ}

/-- The **unnormalized beta weight** `∏ᵢ w(xᵢ) * |det V(x)| ^ β` on `Fin n → ℝ` with one-particle
weight `w`, where `V(x)` is the Vandermonde matrix of `x`, so that
`|det V(x)| = ∏_{i<j} |xᵢ - xⱼ|`. -/
def oneBodyBetaWeight (β : ℝ) (w : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∏ i, w (x i)) * |(Matrix.vandermonde x).det| ^ β

/-- Defining formula for `TauCeti.Probability.oneBodyBetaWeight`. -/
theorem oneBodyBetaWeight_def (β : ℝ) (w : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) :
    oneBodyBetaWeight β w n x = (∏ i, w (x i)) * |(Matrix.vandermonde x).det| ^ β := (rfl)

/-- The beta weight is nonnegative when the one-particle weight is. -/
theorem oneBodyBetaWeight_nonneg (hw : ∀ t, 0 ≤ w t) (x : Fin n → ℝ) :
    0 ≤ oneBodyBetaWeight β w n x := by
  rw [oneBodyBetaWeight_def]
  have := Finset.prod_nonneg fun i (_ : i ∈ Finset.univ) ↦ hw (x i)
  positivity

/-- The beta weight is invariant under permutations of the coordinates. -/
@[simp]
theorem oneBodyBetaWeight_comp_perm (β : ℝ) (w : ℝ → ℝ) (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    oneBodyBetaWeight β w n (x ∘ σ) = oneBodyBetaWeight β w n x := by
  rw [oneBodyBetaWeight_def, oneBodyBetaWeight_def, abs_det_vandermonde_comp_perm]
  simp only [Function.comp_apply, Equiv.prod_comp σ fun i ↦ w (x i)]

/-- The beta weight is measurable when the one-particle weight is. -/
@[fun_prop]
theorem measurable_oneBodyBetaWeight (hw : Measurable w) :
    Measurable (oneBodyBetaWeight β w n) := by
  unfold oneBodyBetaWeight
  fun_prop

/-- The **partition function**, the integral of `TauCeti.Probability.oneBodyBetaWeight` over
`Fin n → ℝ`. -/
def oneBodyBetaPartition (β : ℝ) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, oneBodyBetaWeight β w n x

/-- Defining formula for `TauCeti.Probability.oneBodyBetaPartition`. -/
theorem oneBodyBetaPartition_def (β : ℝ) (w : ℝ → ℝ) (n : ℕ) :
    oneBodyBetaPartition β w n = ∫ x, oneBodyBetaWeight β w n x := (rfl)

/-- The partition function is nonnegative when the one-particle weight is, almost everywhere. -/
theorem oneBodyBetaPartition_nonneg (β : ℝ) (hw : 0 ≤ᵐ[volume] w) (n : ℕ) :
    0 ≤ oneBodyBetaPartition β w n := by
  refine integral_nonneg_of_ae ((Measure.ae_le_pi fun _ : Fin n ↦ hw).mono fun x hx ↦ ?_)
  rw [oneBodyBetaWeight_def]
  exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ hx i) (by positivity)

/-- Multiplying the one-particle weight by a constant `a` multiplies the partition function of `n`
particles by `a ^ n`. -/
theorem oneBodyBetaPartition_const_mul (β a : ℝ) (w : ℝ → ℝ) (n : ℕ) :
    oneBodyBetaPartition β (fun t ↦ a * w t) n = a ^ n * oneBodyBetaPartition β w n := by
  simp only [oneBodyBetaPartition_def, oneBodyBetaWeight_def, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, integral_const_mul]

/-- **Scaling of the partition function.** For `c ≠ 0`, the substitution `x = c y` expresses the
partition function of `n` particles for the one-particle weight `w(t)` as
`|c| ^ (n + β n (n - 1) / 2)` times the one for `w(c t)`, whether or not the weight is
integrable. -/
theorem oneBodyBetaPartition_eq_rpow_mul_comp_const_mul (β : ℝ) (w : ℝ → ℝ) {c : ℝ} (hc : c ≠ 0)
    (n : ℕ) :
    oneBodyBetaPartition β w n =
      |c| ^ (n + β * (n * (n - 1) / 2)) * oneBodyBetaPartition β (fun t ↦ w (c * t)) n := by
  have hc' : 0 < |c| := abs_pos.2 hc
  have hweight (x : Fin n → ℝ) : oneBodyBetaWeight β w n (c • x) =
      |c| ^ (β * (n * (n - 1) / 2)) * oneBodyBetaWeight β (fun t ↦ w (c * t)) n x := by
    have hV := abs_det_vandermonde_const_mul_add_rpow c 0 x β
    simp only [add_zero] at hV
    simp only [oneBodyBetaWeight_def, Pi.smul_def, smul_eq_mul, hV]
    ring
  have h := Measure.integral_comp_smul volume (oneBodyBetaWeight β w n) c
  simp only [hweight, integral_const_mul, ← oneBodyBetaPartition_def, Module.finrank_fin_fun,
    smul_eq_mul, abs_inv, abs_pow] at h
  rw [Real.rpow_add hc', Real.rpow_natCast, mul_assoc, h, mul_inv_cancel_left₀ (by positivity)]

/-- The **beta ensemble with one-particle weight `w`**: the measure on `Fin n → ℝ` whose density
with respect to Lebesgue measure is the positive part of the quotient of
`TauCeti.Probability.oneBodyBetaWeight β w n` by the partition function. For a nonnegative `w` it is
a probability measure when the partition function is positive
(`TauCeti.Probability.isProbabilityMeasure_oneBodyBetaEnsemble`). -/
def oneBodyBetaEnsemble (β : ℝ) (w : ℝ → ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.withDensity fun x ↦
    ENNReal.ofReal ((oneBodyBetaPartition β w n)⁻¹ * oneBodyBetaWeight β w n x)

/-- Defining formula for `TauCeti.Probability.oneBodyBetaEnsemble`. -/
theorem oneBodyBetaEnsemble_def (β : ℝ) (w : ℝ → ℝ) (n : ℕ) :
    oneBodyBetaEnsemble β w n = volume.withDensity fun x ↦
      ENNReal.ofReal ((oneBodyBetaPartition β w n)⁻¹ * oneBodyBetaWeight β w n x) := (rfl)

/-- Without particles, the beta ensemble is the point mass at the empty configuration. -/
@[simp]
theorem oneBodyBetaEnsemble_zero_size (β : ℝ) (w : ℝ → ℝ) :
    oneBodyBetaEnsemble β w 0 = Measure.dirac 0 := by
  have h (y : Fin 0 → ℝ) : oneBodyBetaWeight β w 0 y = 1 := by simp [oneBodyBetaWeight_def]
  simp [oneBodyBetaEnsemble_def, oneBodyBetaPartition_def, h, Measure.volume_pi_eq_dirac 0]

/-- Without interaction, that is for `β = 0`, the beta ensemble with an almost everywhere
nonnegative one-particle weight `w` is the product of `n` copies of the measure with the density
`w(t) / ∫ w`. If `0 < ∫ w`, then this measure is a probability measure, so the particles are
independent and each has this law. Otherwise `w` is not integrable or has integral zero; then the
measure is zero, and so is the ensemble as soon as there is a particle. -/
theorem oneBodyBetaEnsemble_zero_left (hw : 0 ≤ᵐ[volume] w) (n : ℕ) :
    oneBodyBetaEnsemble 0 w n =
      Measure.pi fun _ ↦ volume.withDensity fun t ↦ ENNReal.ofReal ((∫ s, w s)⁻¹ * w t) := by
  rw [pi_withDensity₀ _ fun _ ↦
      TauCeti.MeasureTheory.aemeasurable_ofReal_inv_integral_mul w volume,
    ← volume_pi, oneBodyBetaEnsemble_def, oneBodyBetaPartition_def]
  simp only [oneBodyBetaWeight_def, Real.rpow_zero, mul_one]
  rw [integral_fintype_prod_volume_eq_pow w]
  refine withDensity_congr_ae ((Measure.ae_le_pi fun _ : Fin n ↦ hw).mono fun x hx ↦ ?_)
  dsimp only
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.2 (integral_nonneg_of_ae hw)) (hx i),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, inv_pow]

/-- For a nonnegative one-particle weight, the beta ensemble is a probability measure when its
partition function is positive. -/
theorem isProbabilityMeasure_oneBodyBetaEnsemble (hw : ∀ t, 0 ≤ w t)
    (hZ : 0 < oneBodyBetaPartition β w n) : IsProbabilityMeasure (oneBodyBetaEnsemble β w n) := by
  rw [oneBodyBetaEnsemble_def]
  refine TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (.of_forall fun x ↦ mul_nonneg (inv_nonneg.2 hZ.le) (oneBodyBetaWeight_nonneg hw x)) ?_
  rw [integral_const_mul, ← oneBodyBetaPartition_def, inv_mul_cancel₀ hZ.ne']

/-- **Reweighting the particles.** If `u ≥ 0` and the partition functions of the one-particle
weights `w` and `w u` are nonnegative and positive respectively, then the density `∏ᵢ u(xᵢ)` turns
the beta ensemble with one-particle weight `w` into a multiple of the beta ensemble with
one-particle weight `w u`. The factor is the quotient of the partition functions. -/
theorem withDensity_prod_oneBodyBetaEnsemble {u : ℝ → ℝ} (hu : ∀ t, 0 ≤ u t)
    (hZ : 0 ≤ oneBodyBetaPartition β w n)
    (hZu : 0 < oneBodyBetaPartition β (fun t ↦ w t * u t) n) :
    (oneBodyBetaEnsemble β w n).withDensity (fun x ↦ ENNReal.ofReal (∏ i, u (x i))) =
      ENNReal.ofReal (oneBodyBetaPartition β (fun t ↦ w t * u t) n / oneBodyBetaPartition β w n) •
        oneBodyBetaEnsemble β (fun t ↦ w t * u t) n := by
  -- A nonzero partition function makes its weight integrable, hence almost everywhere measurable.
  have hmeas {v : ℝ → ℝ} (hv : 0 < oneBodyBetaPartition β v n) :
      AEMeasurable fun x ↦ (oneBodyBetaPartition β v n)⁻¹ * oneBodyBetaWeight β v n x :=
    ((not_imp_comm.1 integral_undef
      (oneBodyBetaPartition_def β v n ▸ hv.ne')).const_mul _).aestronglyMeasurable.aemeasurable
  rw [oneBodyBetaEnsemble_def, oneBodyBetaEnsemble_def]
  rcases hZ.eq_or_lt with hZ₀ | hZ₀
  · simp [← hZ₀]
  have hmul (x : Fin n → ℝ) : ENNReal.ofReal ((oneBodyBetaPartition β w n)⁻¹ *
      oneBodyBetaWeight β w n x) * ENNReal.ofReal (∏ i, u (x i)) =
        ENNReal.ofReal (oneBodyBetaPartition β (fun t ↦ w t * u t) n / oneBodyBetaPartition β w n) *
          ENNReal.ofReal ((oneBodyBetaPartition β (fun t ↦ w t * u t) n)⁻¹ *
            oneBodyBetaWeight β (fun t ↦ w t * u t) n x) := by
    rw [← ENNReal.ofReal_mul' (Finset.prod_nonneg fun i _ ↦ hu (x i)),
      ← ENNReal.ofReal_mul (div_nonneg hZu.le hZ), oneBodyBetaWeight_def, oneBodyBetaWeight_def,
      Finset.prod_mul_distrib]
    congr 1
    field_simp
  have hu' : AEMeasurable (fun x ↦ ENNReal.ofReal (∏ i, u (x i))) (volume.withDensity fun x ↦
      ENNReal.ofReal ((oneBodyBetaPartition β w n)⁻¹ * oneBodyBetaWeight β w n x)) :=
    (aemeasurable_withDensity_ennreal_iff' (hmeas hZ₀).real_toNNReal).2
      (((hmeas hZu).ennreal_ofReal.const_mul _).congr (.of_forall fun x ↦ (hmul x).symm))
  ext s hs
  rw [withDensity_apply _ hs, restrict_withDensity hs, lintegral_withDensity_eq_lintegral_mul₀'
      (hmeas hZ₀).ennreal_ofReal.restrict (restrict_withDensity hs _ ▸ hu'.restrict), smul_apply,
    withDensity_apply _ hs, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr hmul

/-- If the one-particle weight vanishes off a set `s`, then the particles almost surely lie in
`s`. -/
theorem ae_forall_mem_oneBodyBetaEnsemble {s : Set ℝ} (hs : ∀ t ∉ s, w t = 0) :
    ∀ᵐ x ∂oneBodyBetaEnsemble β w n, ∀ i, x i ∈ s := by
  have h := TauCeti.MeasureTheory.aemeasurable_ofReal_inv_integral_mul
    (oneBodyBetaWeight β w n) volume
  rw [← oneBodyBetaPartition_def] at h
  rw [oneBodyBetaEnsemble_def, ae_withDensity_iff' h]
  refine .of_forall fun x hx i ↦ by_contra fun hi ↦ hx ?_
  rw [oneBodyBetaWeight_def, Finset.prod_eq_zero (Finset.mem_univ i) (hs _ hi), zero_mul, mul_zero,
    ENNReal.ofReal_zero]

/-- The particles are almost surely distinct, since the ensemble has a density with respect to
Lebesgue measure. -/
theorem ae_injective_oneBodyBetaEnsemble (β : ℝ) (w : ℝ → ℝ) (n : ℕ) :
    ∀ᵐ x ∂oneBodyBetaEnsemble β w n, Function.Injective x :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_injective_pi fun _ : Fin n ↦ volume)

/-- The beta ensemble is invariant under permutations of the coordinates. -/
theorem measurePreserving_comp_perm_oneBodyBetaEnsemble (β : ℝ) (w : ℝ → ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun x : Fin n → ℝ ↦ x ∘ σ) (oneBodyBetaEnsemble β w n)
      (oneBodyBetaEnsemble β w n) := by
  rw [oneBodyBetaEnsemble_def]
  exact measurePreserving_comp_perm_withDensity_pi fun x ↦ by rw [oneBodyBetaWeight_comp_perm]

/-- The beta ensemble has `n!` times the mass of the strictly decreasing chamber. -/
theorem oneBodyBetaEnsemble_univ_eq_factorial_mul_setOf_strictAnti (β : ℝ) (w : ℝ → ℝ) (n : ℕ) :
    oneBodyBetaEnsemble β w n univ =
      n.factorial * oneBodyBetaEnsemble β w n {x | StrictAnti x} := by
  have h := measure_eq_factorial_mul_measure_inter_setOf_strictMono_comp
    (measurePreserving_comp_perm_oneBodyBetaEnsemble β w n)
    (ae_injective_oneBodyBetaEnsemble β w n) (S := univ) (fun _ _ ↦ Iff.rfl) Fin.revPerm
  rwa [univ_inter, setOf_strictMono_comp_revPerm] at h

/-- When the beta ensemble is a probability measure, the strictly decreasing chamber has mass
`1 / n!`. -/
theorem oneBodyBetaEnsemble_setOf_strictAnti (β : ℝ) (w : ℝ → ℝ) (n : ℕ)
    [IsProbabilityMeasure (oneBodyBetaEnsemble β w n)] :
    oneBodyBetaEnsemble β w n {x | StrictAnti x} = (n.factorial : ℝ≥0∞)⁻¹ :=
  ENNReal.eq_inv_of_mul_eq_one_left <| by
    rw [mul_comm, ← oneBodyBetaEnsemble_univ_eq_factorial_mul_setOf_strictAnti, measure_univ]

/-- When the beta ensemble is a probability measure, so is `n!` times its restriction to the
strictly decreasing chamber, the law of the decreasing rearrangement of its particles. -/
theorem isProbabilityMeasure_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble (β : ℝ) (w : ℝ → ℝ)
    (n : ℕ) [IsProbabilityMeasure (oneBodyBetaEnsemble β w n)] :
    IsProbabilityMeasure
      ((n.factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β w n).restrict {x | StrictAnti x}) :=
  ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ← oneBodyBetaEnsemble_univ_eq_factorial_mul_setOf_strictAnti, measure_univ]⟩

/-- A permutation-invariant statistic has the same law under the beta ensemble as under `n!` times
its restriction to the strictly decreasing chamber. -/
theorem map_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble (β : ℝ) (w : ℝ → ℝ) {X : Type*}
    [MeasurableSpace X] {F : (Fin n → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ), F (x ∘ σ) = F x) :
    ((n.factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β w n).restrict {x | StrictAnti x}).map F =
      (oneBodyBetaEnsemble β w n).map F := by
  rw [Measure.map_smul _ hF.aemeasurable, map_eq_nsmul_map_restrict_setOf_strictMono_comp
    (measurePreserving_comp_perm_oneBodyBetaEnsemble β w n)
    (ae_injective_oneBodyBetaEnsemble β w n) hF hFσ Fin.revPerm, setOf_strictMono_comp_revPerm,
    Nat.cast_smul_eq_nsmul]

/-- **The ordered density.** The measure `n!` times the beta ensemble on the strictly decreasing
chamber, the law of the decreasing rearrangement of its particles when the ensemble is a probability
measure, has as its density the positive part of `n! Z⁻¹ ∏ᵢ w(xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β` on the
strictly decreasing tuples and zero elsewhere, where
`Z = TauCeti.Probability.oneBodyBetaPartition β w n`. -/
theorem smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble_eq_withDensity (β : ℝ) (w : ℝ → ℝ)
    (n : ℕ) :
    (n.factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β w n).restrict {x | StrictAnti x} =
      volume.withDensity ({x : Fin n → ℝ | StrictAnti x}.indicator fun x ↦
        ENNReal.ofReal (n.factorial / oneBodyBetaPartition β w n * (∏ i, w (x i)) *
          ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β)) := by
  rw [oneBodyBetaEnsemble_def, restrict_withDensity isOpen_setOf_strictAnti.measurableSet,
    ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _),
    withDensity_indicator isOpen_setOf_strictAnti.measurableSet]
  refine congrArg _ (funext fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, oneBodyBetaWeight_def, abs_det_vandermonde_rpow_eq_prod,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  ring_nf

/-- **The ordered density for a weight supported on a set `s`.** If the one-particle weight is `w`
on `s` and zero off `s`, then `n!` times the beta ensemble on the strictly decreasing chamber has as
its density the positive part of `n! Z⁻¹ ∏ᵢ w(xᵢ) ∏_{i<j} |xᵢ - xⱼ| ^ β` on the strictly decreasing
tuples with entries in `s` and zero elsewhere, where `Z` is the partition function. -/
theorem smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble_indicator_eq_withDensity (β : ℝ)
    (s : Set ℝ) (w : ℝ → ℝ) (n : ℕ) :
    (n.factorial : ℝ≥0∞) •
        (oneBodyBetaEnsemble β (s.indicator w) n).restrict {x | StrictAnti x} =
      volume.withDensity ({x : Fin n → ℝ | StrictAnti x ∧ ∀ i, x i ∈ s}.indicator fun x ↦
        ENNReal.ofReal (n.factorial / oneBodyBetaPartition β (s.indicator w) n *
          (∏ i, w (x i)) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β)) := by
  rw [smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble_eq_withDensity]
  refine congrArg _ (funext fun x ↦ ?_)
  classical
  simp only [indicator_apply, Fintype.prod_ite_zero, mem_ofPred_eq, ite_and, mul_ite, ite_mul,
    mul_zero, zero_mul, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]

/-- Integrals against `n!` times the restriction of the beta ensemble to the strictly decreasing
chamber as integrals against the positive part of the unnormalized weight. The partition function
has to be nonnegative, as it is for an almost everywhere nonnegative one-particle weight
(`TauCeti.Probability.oneBodyBetaPartition_nonneg`). -/
theorem lintegral_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble
    (hZ : 0 ≤ oneBodyBetaPartition β w n) (f : (Fin n → ℝ) → ℝ≥0∞) :
    ∫⁻ x, f x ∂((n.factorial : ℝ≥0∞) • (oneBodyBetaEnsemble β w n).restrict {x | StrictAnti x}) =
      n.factorial * ENNReal.ofReal (oneBodyBetaPartition β w n)⁻¹ *
        ∫⁻ x in {x | StrictAnti x}, ENNReal.ofReal (oneBodyBetaWeight β w n x) * f x := by
  have h := TauCeti.MeasureTheory.aemeasurable_ofReal_inv_integral_mul
    (oneBodyBetaWeight β w n) volume
  rw [← oneBodyBetaPartition_def] at h
  rw [lintegral_smul_measure, smul_eq_mul, oneBodyBetaEnsemble_def,
    setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ _ h.restrict f
      isOpen_setOf_strictAnti.measurableSet (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    mul_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (lintegral_congr fun x ↦ ?_)
  rw [Pi.mul_apply, ENNReal.ofReal_mul (inv_nonneg.2 hZ), mul_assoc]

/-- The one-point beta weight is the one-particle weight. -/
@[simp]
theorem oneBodyBetaWeight_one (β : ℝ) (w : ℝ → ℝ) (x : Fin 1 → ℝ) :
    oneBodyBetaWeight β w 1 x = w (x 0) := by
  simp [oneBodyBetaWeight_def, Matrix.det_unique]

/-- The partition function of the one-point beta ensemble is the integral of the one-particle
weight. -/
theorem oneBodyBetaPartition_one (β : ℝ) (w : ℝ → ℝ) : oneBodyBetaPartition β w 1 = ∫ t, w t := by
  simp only [oneBodyBetaPartition_def, oneBodyBetaWeight_one]
  have hvol : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  simpa only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero] using hvol.integral_comp' w

/-- The particle of the one-point beta ensemble has the density `max (w(t) / ∫ w) 0`. -/
theorem oneBodyBetaEnsemble_one_map_eval_zero (β : ℝ) (w : ℝ → ℝ) :
    (oneBodyBetaEnsemble β w 1).map (fun x ↦ x 0) =
      volume.withDensity fun t ↦ ENNReal.ofReal ((∫ s, w s)⁻¹ * w t) := by
  have hvol : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    volume_preserving_funUnique (Fin 1) ℝ
  have h := (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding.map_withDensity_comp
    (μ := volume) fun t ↦ ENNReal.ofReal ((∫ s, w s)⁻¹ * w t)
  rw [hvol.map_eq] at h
  simpa only [oneBodyBetaEnsemble_def, oneBodyBetaPartition_one, oneBodyBetaWeight_one,
    Function.comp_def, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero] using h

end TauCeti.Probability
