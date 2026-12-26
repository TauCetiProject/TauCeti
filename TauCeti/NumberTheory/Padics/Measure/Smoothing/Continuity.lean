/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Measure.Smoothing.Numerator
public import TauCeti.NumberTheory.Padics.Measure.Topology.Amice

/-!
# Continuity of the smoothed Bernoulli measures in the smoothing unit

For a unit `u` of `ℤ_p`, the smoothed Bernoulli measure `μ_u = Units.padicSmoothedMeasure u` is the
integral measure on `ℤ_p` whose Amice transform is the binomial smoothing series `F_u`, the solution
of `T q_u F_u = q_u - u` for `q_u = ((1 + T) ^ u - 1) / T`. This file proves that `μ_u` and its
numerators `ν_u = Units.padicSmoothedNumerator u` and `λ_u = Units.padicIntrinsicNumerator u`
depend continuously on `u ∈ ℤ_pˣ`, on every continuous test:

`u ↦ μ_u(f)`, `u ↦ ν_u(f)` and `u ↦ λ_u(g)` are continuous for all continuous `f : ℤ_p → ℤ_p`
and `g : ℤ_pˣ → ℤ_p`.

Equivalently, `u ↦ μ_u`, `u ↦ ν_u` and `u ↦ λ_u` are continuous for the weak topology on measures.
Since the natural numbers prime to `p` are dense in `ℤ_pˣ`, an identity between integrals of these
measures that holds at the natural units and is continuous in `u` therefore holds at every unit.

The proof first treats binomial tests. The coefficients of `F_u` are determined by the recurrence
`u F_u[n] = choose u (n + 2) - ∑_{i < n} choose u (n - i + 1) F_u[i]`, and `u ↦ choose u k` and
`u ↦ u⁻¹` are continuous, so each coefficient is continuous in `u`: the map `u ↦ F_u` is continuous
for the coefficientwise topology on power series. The uniform bound `‖μ f‖ ≤ ‖f‖` on integral
measures and Mahler approximation then extend continuity to every continuous test
(`AbstractMeasure.continuous_amiceTransformEquiv_symm_apply`). The numerators are `μ_u` evaluated on
tests that do not depend on `u`.

## Main results

* `Units.continuous_amiceTransform_padicSmoothedMeasure`: `u ↦ F_u` is continuous for the
  coefficientwise topology.
* `Units.continuous_padicSmoothedMeasure_apply`, `Units.continuous_padicSmoothedNumerator_apply`,
  `Units.continuous_padicIntrinsicNumerator_apply`: continuity in `u` on every continuous test.
* `Units.continuous_padicSmoothedMeasure_weak`, `Units.continuous_padicSmoothedNumerator_weak`,
  `Units.continuous_padicIntrinsicNumerator_weak`: the same for the weak topology on measures.

## References

* J. Rodrigues Jacinto and C. Williams, *An introduction to p-adic L-functions*, Essential Number
  Theory 4 (2025), §3 (Mahler's theorem and the Amice transform) and §4.3.
-/

public section

open PowerSeries
open scoped AbstractMeasure PowerSeries.WithPiTopology

variable {p : ℕ} [Fact p.Prime]

namespace Units

open AbstractMeasure

/-- The coefficients of `F_u` are continuous in `u`, by strong induction on the coefficient
recurrence `u F_u[n] = choose u (n + 2) - ∑_{i < n} choose u (n - i + 1) F_u[i]`. -/
private theorem continuous_coeff_amiceTransform_padicSmoothedMeasure (n : ℕ) :
    Continuous fun u : ℤ_[p]ˣ ↦ coeff n (padicSmoothedMeasure u).amiceTransform := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hchoose (k : ℕ) : Continuous fun u : ℤ_[p]ˣ ↦ Ring.choose (u : ℤ_[p]) k :=
    (PadicInt.continuous_choose k).comp continuous_val
  have h (u : ℤ_[p]ˣ) : coeff n (padicSmoothedMeasure u).amiceTransform =
      ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (Ring.choose (u : ℤ_[p]) (n + 2) - ∑ i ∈ Finset.range n,
        Ring.choose (u : ℤ_[p]) (n - i + 1) * coeff i (padicSmoothedMeasure u).amiceTransform) := by
    have hrec := algebraMap_mul_coeff_binomialSmoothingSeries (A := ℤ_[p]) (u : ℤ_[p]) (by simp) n
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hrec
    rw [amiceTransform_padicSmoothedMeasure, ← hrec, ← mul_assoc, inv_mul, one_mul]
  refine (continuous_coe_inv.mul ((hchoose _).sub (continuous_finsetSum _ fun i hi ↦
    (hchoose _).mul (ih i (Finset.mem_range.1 hi))))).congr fun u ↦ (h u).symm

/-- The Amice transform `F_u` of the smoothed Bernoulli measure `μ_u` is continuous in `u ∈ ℤ_pˣ`
for the coefficientwise topology on power series. -/
theorem continuous_amiceTransform_padicSmoothedMeasure :
    Continuous fun u : ℤ_[p]ˣ ↦ (padicSmoothedMeasure u).amiceTransform := by
  refine continuous_iff_continuousAt.2 fun u ↦ ?_
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]
  exact fun n ↦ (continuous_coeff_amiceTransform_padicSmoothedMeasure n).continuousAt

/-- **Continuity of the smoothed Bernoulli measure in the smoothing unit**: for every continuous
test `f`, the integral `μ_u(f)` is continuous in `u ∈ ℤ_pˣ`. -/
theorem continuous_padicSmoothedMeasure_apply (f : C(ℤ_[p], ℤ_[p])) :
    Continuous fun u : ℤ_[p]ˣ ↦ padicSmoothedMeasure u f := by
  refine ((continuous_amiceTransformEquiv_symm_apply f).comp
    continuous_amiceTransform_padicSmoothedMeasure).congr fun u ↦ ?_
  rw [Function.comp_apply, ← amiceTransformEquiv_apply, LinearEquiv.symm_apply_apply]

/-- The smoothed Bernoulli measure `μ_u` is continuous in `u ∈ ℤ_pˣ` for the weak topology on
measures. -/
theorem continuous_padicSmoothedMeasure_weak :
    @Continuous _ _ _ (WeakTopology (X := ℤ_[p]) (R := ℤ_[p]) (E := ℤ_[p]))
      (padicSmoothedMeasure (p := p)) :=
  continuous_induced_rng.2 (continuous_pi continuous_padicSmoothedMeasure_apply)

/-- **Continuity of the inverse-weight numerator in the smoothing unit**: for every continuous
test `f`, the integral `ν_u(f)` is continuous in `u ∈ ℤ_pˣ`. -/
theorem continuous_padicSmoothedNumerator_apply (f : C(ℤ_[p], ℤ_[p])) :
    Continuous fun u : ℤ_[p]ˣ ↦ padicSmoothedNumerator u f := by
  simpa only [padicSmoothedNumerator_apply] using
    continuous_padicSmoothedMeasure_apply (ringInverse p ℤ_[p] * f)

/-- The inverse-weight numerator `ν_u` is continuous in `u ∈ ℤ_pˣ` for the weak topology on
measures. -/
theorem continuous_padicSmoothedNumerator_weak :
    @Continuous _ _ _ (WeakTopology (X := ℤ_[p]) (R := ℤ_[p]) (E := ℤ_[p]))
      (padicSmoothedNumerator (p := p)) :=
  continuous_induced_rng.2 (continuous_pi continuous_padicSmoothedNumerator_apply)

/-- **Continuity of the intrinsic numerator in the smoothing unit**: for every continuous test `g`
on `ℤ_pˣ`, the integral `λ_u(g)` is continuous in `u ∈ ℤ_pˣ`. -/
theorem continuous_padicIntrinsicNumerator_apply (g : C(ℤ_[p]ˣ, ℤ_[p])) :
    Continuous fun u : ℤ_[p]ˣ ↦ padicIntrinsicNumerator u g := by
  simpa only [padicIntrinsicNumerator_def, restrictUnits_apply] using
    continuous_padicSmoothedNumerator_apply _

/-- The intrinsic numerator `λ_u` is continuous in `u ∈ ℤ_pˣ` for the weak topology on measures on
`ℤ_pˣ`. -/
theorem continuous_padicIntrinsicNumerator_weak :
    @Continuous _ _ _ (WeakTopology (X := ℤ_[p]ˣ) (R := ℤ_[p]) (E := ℤ_[p]))
      (padicIntrinsicNumerator (p := p)) :=
  continuous_induced_rng.2 (continuous_pi continuous_padicIntrinsicNumerator_apply)

end Units
