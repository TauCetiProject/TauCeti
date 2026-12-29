/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gibbs.Basic
public import TauCeti.Probability.LatticeFieldTheory.GibbsMeasure
public import TauCeti.Probability.LatticeFieldTheory.SingleSite

import TauCeti.Algebra.Ring.Int.Units
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.Measure.Tilted
import TauCeti.Probability.Distributions.Rademacher.Int
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Finite-volume Ising Gibbs measures

The finite-volume Ising model on a finite set `V` with coupling `J : Sym2 V → ℝ` is the lattice
field with the Ising single-site measure `½ (δ₋₁ + δ₁)`, the Rademacher law
`TauCeti.Probability.rademacherMeasure`. Its Gibbs measure is
`TauCeti.LatticeFieldTheory.gibbsMeasure J rademacherMeasure`. This file identifies it with the
Gibbs law `TauCeti.gibbs` of the energy `s ↦ H_J(s)` on the finite set of spin configurations
`s : V → ℤˣ`. So the measure, its partition function and its expectations are finite sums over the
spin configurations with weights `exp (-H_J(s))`, which is the form in which Ising systems are
computed.

## Main declarations

* `gibbsMeasure_rademacherMeasure_eq_map_gibbs`: the Ising Gibbs measure is the image in `V → ℝ` of
  the Gibbs law of `H_J` on the spin configurations.
* `gibbsMeasure_rademacherMeasure_eq_sum`: the Ising Gibbs measure is the sum of the point masses
  at the spin configurations `s`, with weights `exp (-H_J(s)) / ∑_t exp (-H_J(t))`.
* `toReal_partitionFunction_rademacherMeasure`: the partition function is
  `2^{-|V|} ∑_s exp (-H_J(s))`.
* `integral_gibbsMeasure_rademacherMeasure`: the expectation of `F` is
  `(∑_s exp (-H_J(s)) F(s)) / ∑_s exp (-H_J(s))`.
* `isProbabilityMeasure_gibbsMeasure_rademacherMeasure`: the Ising Gibbs measure is a probability
  measure for every coupling.
* `ae_gibbsMeasure_rademacherMeasure_mem_range`: Ising configurations are almost surely spin
  configurations.
* `integral_mul_self_gibbsMeasure_rademacherMeasure`: the square of an Ising spin has expectation
  `1`.

## References

* M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), (1.16)–(1.17).
-/

public section

noncomputable section

open MeasureTheory Finset TauCeti.Probability
open scoped ENNReal

namespace TauCeti.LatticeFieldTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Ising Gibbs measure is a probability measure for every coupling. -/
instance isProbabilityMeasure_gibbsMeasure_rademacherMeasure (J : Sym2 V → ℝ) :
    IsProbabilityMeasure (gibbsMeasure J rademacherMeasure) :=
  isAdmissible_rademacherMeasure.isProbabilityMeasure_gibbsMeasure J

/-- The Ising Gibbs measure is the image in `V → ℝ` of the Gibbs law of the energy `H_J` on the
finite set of spin configurations `s : V → ℤˣ`, at inverse temperature `1`. -/
theorem gibbsMeasure_rademacherMeasure_eq_map_gibbs (J : Sym2 V → ℝ) :
    gibbsMeasure J rademacherMeasure =
      (gibbs (fun s : V → ℤˣ ↦ hamiltonian J fun x ↦ ((s x : ℤ) : ℝ)) 1).map
        fun s x ↦ ((s x : ℤ) : ℝ) := by
  -- The uniform law and the counting measure on the spin configurations have the same tilts.
  rw [gibbsMeasure_def, ← uniformOfFinset_univ_map_pi_val_eq_pi_rademacherMeasure,
    ← Measure.map_tilted _ Measurable.of_discrete (by fun_prop),
    Measure.uniformOfFinset_univ_eq_smul_count,
    Measure.tilted_smul_measure _ _ (by simp) (by simp), gibbs_eq_tilted]
  simp only [one_mul, Function.comp_def]

/-- **The Ising Gibbs measure as a finite sum.** It is the combination of the point masses at the
spin configurations `s : V → ℤˣ` with weights `exp (-H_J(s)) / ∑_t exp (-H_J(t))`. -/
theorem gibbsMeasure_rademacherMeasure_eq_sum (J : Sym2 V → ℝ) :
    gibbsMeasure J rademacherMeasure =
      ∑ s : V → ℤˣ, ENNReal.ofReal (Real.exp (-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ)) /
        ∑ t : V → ℤˣ, Real.exp (-hamiltonian J fun x ↦ ((t x : ℤ) : ℝ))) •
          Measure.dirac fun x ↦ ((s x : ℤ) : ℝ) := by
  have hcast : Measurable fun (s : V → ℤˣ) x ↦ ((s x : ℤ) : ℝ) := .of_discrete
  rw [gibbsMeasure_rademacherMeasure_eq_map_gibbs, gibbs_eq_sum_smul_dirac,
    Measure.map_finset_sum hcast.aemeasurable]
  simp_rw [Measure.map_smul _ hcast.aemeasurable, Measure.map_dirac' hcast, one_mul]

/-- The partition function of the Ising model is `2^{-|V|} ∑_s exp (-H_J(s))`, the average of the
Boltzmann weight over the spin configurations. -/
theorem toReal_partitionFunction_rademacherMeasure (J : Sym2 V → ℝ) :
    (partitionFunction J rademacherMeasure).toReal =
      (2 ^ Fintype.card V)⁻¹ * ∑ s : V → ℤˣ, Real.exp (-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ)) := by
  rw [toReal_partitionFunction, integral_pi_rademacherMeasure, smul_eq_mul]

/-- **Ising expectations.** The expectation of `F` under the Ising Gibbs measure is
`(∑_s exp (-H_J(s)) F(s)) / ∑_s exp (-H_J(s))`. -/
theorem integral_gibbsMeasure_rademacherMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (J : Sym2 V → ℝ) (F : (V → ℝ) → E) :
    ∫ σ, F σ ∂gibbsMeasure J rademacherMeasure =
      (∑ s : V → ℤˣ, Real.exp (-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ)))⁻¹ •
        ∑ s : V → ℤˣ, Real.exp (-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ)) •
          F fun x ↦ ((s x : ℤ) : ℝ) := by
  have : 0 ≤ ∑ s : V → ℤˣ, Real.exp (-hamiltonian J fun x ↦ ((s x : ℤ) : ℝ)) :=
    sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  rw [gibbsMeasure_rademacherMeasure_eq_sum, integral_finsetSum_measure fun s _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top, smul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (by positivity), smul_smul,
    div_eq_inv_mul]

/-- Under the Ising Gibbs measure, a configuration is almost surely a spin configuration, with
values `±1`. -/
theorem ae_gibbsMeasure_rademacherMeasure_mem_range (J : Sym2 V → ℝ) :
    ∀ᵐ σ ∂gibbsMeasure J rademacherMeasure,
      σ ∈ Set.range fun (s : V → ℤˣ) x ↦ ((s x : ℤ) : ℝ) := by
  rw [gibbsMeasure_rademacherMeasure_eq_sum, ae_finsetSum_measure_iff]
  refine fun s _ ↦ Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq, Filter.eventually_pure]
  exact ⟨s, rfl⟩

/-- The square of an Ising spin has expectation `1`. -/
@[simp]
theorem integral_mul_self_gibbsMeasure_rademacherMeasure (J : Sym2 V → ℝ) (x : V) :
    ∫ σ, σ x * σ x ∂gibbsMeasure J rademacherMeasure = 1 := by
  have h : ∀ᵐ σ ∂gibbsMeasure J rademacherMeasure, σ x * σ x = 1 := by
    filter_upwards [ae_gibbsMeasure_rademacherMeasure_mem_range J] with σ ⟨s, hs⟩
    rw [← hs, Int.cast_units_mul_self]
  rw [integral_congr_ae h, integral_const, probReal_univ, one_smul]

end TauCeti.LatticeFieldTheory
