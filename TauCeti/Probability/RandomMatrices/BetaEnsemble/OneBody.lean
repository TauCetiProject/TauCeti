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

divided by its integral, the partition function. For a weight `w` that takes negative values the
density is the positive part of this quotient, since a measure has a nonnegative density.

The Laguerre ensemble has `w(t) = 1_{t > 0} t ^ α e^{-β t / 2}`
(`TauCeti.Probability.laguerreBetaEnsemble`) and the Jacobi ensemble has
`w(t) = 1_{0 < t < 1} t ^ a (1 - t) ^ b` (`TauCeti.Probability.jacobiBetaEnsemble`). What the two
have in common does not depend on the weight: the measure is invariant under permutations of the
coordinates and charges no collision, so when it is a probability measure the strictly decreasing
chamber has mass `1 / n!`, and a statistic that does not depend on the order of the particles has
the same law under the ensemble and under `n!` times its restriction to the chamber.

For a nonnegative `w` the measure is a probability measure as soon as the partition function is
positive (`TauCeti.Probability.isProbabilityMeasure_oneBodyBetaEnsemble`).

## Main definitions

* `TauCeti.Probability.oneBodyBetaWeight`: the unnormalized weight.
* `TauCeti.Probability.oneBodyBetaPartition`: its integral, the partition function.
* `TauCeti.Probability.oneBodyBetaEnsemble`: the measure whose density is the positive part of the
  weight divided by the partition function.

## Main results

* `TauCeti.Probability.measurePreserving_comp_perm_oneBodyBetaEnsemble`: permutation invariance.
* `TauCeti.Probability.oneBodyBetaEnsemble_setOf_strictAnti`: the chamber has mass `1 / n!`.
* `TauCeti.Probability.map_smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble`: the law of a
  symmetric statistic.
* `TauCeti.Probability.smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble_eq_withDensity` and
  `TauCeti.Probability.smul_restrict_setOf_strictAnti_oneBodyBetaEnsemble_indicator_eq_withDensity`:
  the density of `n!` times the restriction to the chamber, for a general weight and for a weight
  supported on a given set.
* `TauCeti.Probability.oneBodyBetaEnsemble_one_map_eval_zero`: for `n = 1` the ensemble has as its
  density the positive part of `w` divided by its integral.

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
  have hdet : Continuous fun x : Fin n → ℝ ↦ (Matrix.vandermonde x).det := by
    simp_rw [Matrix.det_vandermonde]
    fun_prop
  exact (Finset.measurable_prod _ fun i _ ↦ hw.comp (measurable_pi_apply i)).mul
    (hdet.abs.measurable.pow_const β)

/-- The **partition function**, the integral of `TauCeti.Probability.oneBodyBetaWeight` over
`Fin n → ℝ`. -/
def oneBodyBetaPartition (β : ℝ) (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x, oneBodyBetaWeight β w n x

/-- Defining formula for `TauCeti.Probability.oneBodyBetaPartition`. -/
theorem oneBodyBetaPartition_def (β : ℝ) (w : ℝ → ℝ) (n : ℕ) :
    oneBodyBetaPartition β w n = ∫ x, oneBodyBetaWeight β w n x := (rfl)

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

/-- For a nonnegative one-particle weight, the beta ensemble is a probability measure when its
partition function is positive. -/
theorem isProbabilityMeasure_oneBodyBetaEnsemble (hw : ∀ t, 0 ≤ w t)
    (hZ : 0 < oneBodyBetaPartition β w n) : IsProbabilityMeasure (oneBodyBetaEnsemble β w n) := by
  rw [oneBodyBetaEnsemble_def]
  refine TauCeti.MeasureTheory.isProbabilityMeasure_withDensity_ofReal
    (.of_forall fun x ↦ mul_nonneg (inv_nonneg.2 hZ.le) (oneBodyBetaWeight_nonneg hw x)) ?_
  rw [integral_const_mul, ← oneBodyBetaPartition_def, inv_mul_cancel₀ hZ.ne']

/-- If the one-particle weight vanishes off a set `s`, then the particles almost surely lie in
`s`. -/
theorem ae_forall_mem_oneBodyBetaEnsemble (hw : Measurable w) {s : Set ℝ}
    (hs : ∀ t ∉ s, w t = 0) : ∀ᵐ x ∂oneBodyBetaEnsemble β w n, ∀ i, x i ∈ s := by
  rw [oneBodyBetaEnsemble_def, ae_withDensity_iff
    ((measurable_oneBodyBetaWeight hw).const_mul _).ennreal_ofReal]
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

/-- When the beta ensemble is a probability measure, the strictly decreasing chamber has mass
`1 / n!`. -/
theorem oneBodyBetaEnsemble_setOf_strictAnti (β : ℝ) (w : ℝ → ℝ) (n : ℕ)
    [IsProbabilityMeasure (oneBodyBetaEnsemble β w n)] :
    oneBodyBetaEnsemble β w n {x | StrictAnti x} = (n.factorial : ℝ≥0∞)⁻¹ := by
  have h := measure_eq_factorial_mul_measure_inter_setOf_strictMono_comp
    (measurePreserving_comp_perm_oneBodyBetaEnsemble β w n)
    (ae_injective_oneBodyBetaEnsemble β w n) (S := Set.univ) (fun _ _ ↦ Iff.rfl) Fin.revPerm
  rw [Set.univ_inter, setOf_strictMono_comp_revPerm, measure_univ] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h.symm)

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
    ← withDensity_indicator isOpen_setOf_strictAnti.measurableSet,
    ← withDensity_smul' _ _ (ENNReal.natCast_ne_top _)]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ {x : Fin n → ℝ | StrictAnti x}
  · rw [indicator_of_mem hx, indicator_of_mem hx, oneBodyBetaWeight_def,
      abs_det_vandermonde_rpow_eq_prod, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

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
  by_cases hx : ∀ i, x i ∈ s
  · simp only [indicator_apply, mem_ofPred_eq, hx, implies_true, and_true, ite_true]
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    rw [indicator_of_notMem (s := {x : Fin n → ℝ | StrictAnti x ∧ _}) (by exact fun h ↦ hx h.2)]
    refine indicator_apply_eq_zero.2 fun _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), mul_zero, zero_mul,
      ENNReal.ofReal_zero]

/-- The one-point beta weight is the one-particle weight. -/
@[simp]
theorem oneBodyBetaWeight_one (β : ℝ) (w : ℝ → ℝ) (x : Fin 1 → ℝ) :
    oneBodyBetaWeight β w 1 x = w (x 0) := by
  simp [oneBodyBetaWeight_def, Matrix.det_unique]

/-- The partition function of the one-point beta ensemble is the integral of the one-particle
weight. -/
theorem oneBodyBetaPartition_one (β : ℝ) (w : ℝ → ℝ) : oneBodyBetaPartition β w 1 = ∫ t, w t := by
  simp only [oneBodyBetaPartition_def, oneBodyBetaWeight_one]
  exact (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (g := w)

/-- The particle of the one-point beta ensemble has as its density the positive part of `w` divided
by the integral of `w`. -/
theorem oneBodyBetaEnsemble_one_map_eval_zero (β : ℝ) (w : ℝ → ℝ) :
    (oneBodyBetaEnsemble β w 1).map (fun x ↦ x 0) =
      volume.withDensity fun t ↦ ENNReal.ofReal ((∫ s, w s)⁻¹ * w t) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : ⇑e = fun x ↦ x 0 := by
    rw [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
  have hvol : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
  have hpdf : (fun x : Fin 1 → ℝ ↦
      ENNReal.ofReal ((oneBodyBetaPartition β w 1)⁻¹ * oneBodyBetaWeight β w 1 x)) =
      (fun t ↦ ENNReal.ofReal ((∫ s, w s)⁻¹ * w t)) ∘ e := by
    funext x
    simp only [oneBodyBetaPartition_one, oneBodyBetaWeight_one, he, Function.comp_apply]
  rw [← he, oneBodyBetaEnsemble_def, hpdf, e.measurableEmbedding.map_withDensity_comp,
    hvol.map_eq]

end TauCeti.Probability
