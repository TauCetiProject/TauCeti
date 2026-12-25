/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.DirichletForm
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# Mean hitting times and the spectral gap

Let `κ` be a Markov kernel on a finite state space, reversible with respect to a finite measure
`π`, with Dirichlet form `E(f) = ½ Σ_{x,y} (f x - f y)² π {x} κ x {y}`. This file bounds
`L²(π)` norms and variances by the Dirichlet form, with the largest mean hitting time as the
constant.

If `E_x τ_B ≤ T` for every state `x ∉ B`, then `∫ f² dπ ≤ T · E(f)` for every `f` vanishing on `B`
(`ProbabilityTheory.Kernel.IsReversible.integral_sq_le_mul_dirichletForm`). The proof is the
discrete form of an argument of Barta: the function `u x = E_x τ_B` vanishes on `B` and satisfies
`u - P u = 1` off `B`, so Picone's inequality `E(f² / u, u) ≤ E(f)` reads
`Σ_x π {x} f x ² / u x ≤ E(f)`, and `u ≤ T`. Neither an eigenfunction nor irreducibility is used,
and the same argument applies to any function `u ≥ 0` with a known lower bound on `u - P u`, for
every `f` vanishing wherever `u` does
(`ProbabilityTheory.Kernel.IsReversible.sum_mul_sq_div_le_dirichletForm`). The bound is an equality
when there is a single state outside `B`.

For a single state `z` and a probability measure `π`, applying this to `f - f z` bounds the
variance: if `E_x τ_z ≤ T` for every `x ≠ z`, then `Var_π f ≤ T · E(f)`, so the spectral gap `γ`
is at least `1 / T` as soon as some function has nonzero variance.

## Main results

* `ProbabilityTheory.Kernel.IsReversible.sum_mul_sq_div_le_dirichletForm`: if `u ≥ 0`,
  `f` vanishes wherever `u` does, and `w + P u ≤ u` where `f ≠ 0`, then
  `Σ_x π {x} w x f x ² / u x ≤ E(f)`.
* `ProbabilityTheory.Kernel.IsReversible.integral_sq_le_mul_dirichletForm`: `∫ f² dπ ≤ T · E(f)`
  for `f` vanishing on `B`, when `E_x τ_B ≤ T` off `B`.
* `ProbabilityTheory.Kernel.IsReversible.variance_le_mul_dirichletForm`: the Poincaré inequality
  `Var_π f ≤ T · E(f)`, when `E_x τ_z ≤ T` for every `x ≠ z`.
* `ProbabilityTheory.Kernel.IsReversible.one_le_spectralGap_mul`: `1 ≤ γ T` for such a `T`.

## References

* J. Barta, *Sur la vibration fondamentale d'une membrane*, Comptes Rendus de l'Académie des
  Sciences 204 (1937), 472–473.
* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Communications in Mathematical Physics 228 (2002), 219–255,
  Lemma 4.2.
-/

public section

open MeasureTheory
open scoped ENNReal Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} {π : Measure S}

section IsReversible

variable [IsMarkovKernel κ]

/-- **A weighted `L²` bound from a supersolution.** Let `κ` be reversible with respect to `π`, let
`u ≥ 0`, and let `f` vanish wherever `u` does. If `w x + (P u) x ≤ u x` at every state `x` with
`f x ≠ 0`, then `Σ_x π {x} w x f x ² / u x ≤ E(f)`. -/
theorem IsReversible.sum_mul_sq_div_le_dirichletForm [IsFiniteMeasure π] (hrev : κ.IsReversible π)
    {f u w : S → ℝ} (hu : 0 ≤ u) (hfu : ∀ x, u x = 0 → f x = 0)
    (hw : ∀ x, f x ≠ 0 → w x + (κ.transitionMatrix *ᵥ u) x ≤ u x) :
    ∑ x, π.real {x} * (w x * f x ^ 2 / u x) ≤ κ.dirichletForm π f := by
  refine le_trans ?_ (dirichletBilinForm_sq_div_le_dirichletForm κ π hu hfu)
  rw [hrev.dirichletBilinForm_eq_sum_sub_sum_mulVec, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases eq_or_ne (f x) 0 with hx | hx
  · simp [hx]
  calc π.real {x} * (w x * f x ^ 2 / u x) = π.real {x} * (f x ^ 2 / u x) * w x := by ring
    _ ≤ π.real {x} * (f x ^ 2 / u x) * (u x - (κ.transitionMatrix *ᵥ u) x) := by
        have := hu x
        gcongr
        · exact mul_nonneg measureReal_nonneg (div_nonneg (sq_nonneg _) this)
        · linarith [hw x hx]
    _ = _ := by ring

/-- **An `L²` bound from mean hitting times.** Let `κ` be reversible with respect to `π`. If the
mean hitting time of `B` is at most `T` from every state outside `B`, then `∫ f² dπ ≤ T · E(f)` for
every function `f` vanishing on `B`. -/
theorem IsReversible.integral_sq_le_mul_dirichletForm [IsFiniteMeasure π]
    (hrev : κ.IsReversible π) {B : Set S} {T : ℝ}
    (hT : ∀ x ∉ B, κ.meanHittingTime (Measure.dirac x) B ≤ ENNReal.ofReal T)
    {f : S → ℝ} (hf : ∀ x ∈ B, f x = 0) :
    ∫ x, f x ^ 2 ∂π ≤ T * κ.dirichletForm π f := by
  have hnotMem (x : S) (hx : f x ≠ 0) : x ∉ B := fun h => hx (hf x h)
  by_cases hf0 : ∀ x, f x = 0
  · simp [funext hf0]
  push Not at hf0
  obtain ⟨x₀, hx₀⟩ := hf0
  have hone (x : S) (hx : x ∉ B) : 1 ≤ κ.meanHittingTime (Measure.dirac x) B :=
    one_le_meanHittingTime_dirac_of_notMem B.toFinite.measurableSet hx
  have hT0 : 0 ≤ T := (ENNReal.ofReal_pos.1 <| zero_lt_one.trans_le <|
    (hone x₀ (hnotMem x₀ hx₀)).trans (hT x₀ (hnotMem x₀ hx₀))).le
  have hfin (x : S) (hx : x ∉ B) : κ.meanHittingTime (Measure.dirac x) B ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hT x hx)
  set u : S → ℝ := fun x => (κ.meanHittingTime (Measure.dirac x) B).toReal
  have hu1 (x : S) (hx : x ∉ B) : 1 ≤ u x := by
    simpa using ENNReal.toReal_mono (hfin x hx) (hone x hx)
  have key : ∑ x, π.real {x} * (1 * f x ^ 2 / u x) ≤ κ.dirichletForm π f := by
    refine hrev.sum_mul_sq_div_le_dirichletForm (w := fun _ => 1)
      (fun x => ENNReal.toReal_nonneg) (fun x hx => ?_) (fun x hx => ?_)
    · by_contra h
      linarith [hu1 x (hnotMem x h)]
    · rw [transitionMatrix_mulVec_apply]
      exact (toReal_meanHittingTime_dirac_of_notMem (hnotMem x hx) (hfin x (hnotMem x hx))).ge
  calc ∫ x, f x ^ 2 ∂π = ∑ x, π.real {x} * f x ^ 2 := by
        simp [integral_fintype Integrable.of_finite]
    _ ≤ ∑ x, T * (π.real {x} * (1 * f x ^ 2 / u x)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rcases eq_or_ne (f x) 0 with hx | hx
        · simp [hx]
        have hux : 0 < u x := zero_lt_one.trans_le (hu1 x (hnotMem x hx))
        calc π.real {x} * f x ^ 2 = u x * (π.real {x} * (1 * f x ^ 2 / u x)) := by field_simp
          _ ≤ T * (π.real {x} * (1 * f x ^ 2 / u x)) := by
              gcongr
              exact ENNReal.toReal_le_of_le_ofReal hT0 (hT x (hnotMem x hx))
    _ = T * ∑ x, π.real {x} * (1 * f x ^ 2 / u x) := (Finset.mul_sum ..).symm
    _ ≤ T * κ.dirichletForm π f := by gcongr

variable [IsProbabilityMeasure π]

/-- **The Poincaré inequality from mean hitting times.** Let `κ` be reversible with respect to the
probability measure `π`. If the mean hitting time of the state `z` is at most `T` from every other
state, then `Var_π f ≤ T · E(f)` for every function `f`. -/
theorem IsReversible.variance_le_mul_dirichletForm (hrev : κ.IsReversible π) {z : S} {T : ℝ}
    (hT : ∀ x ≠ z, κ.meanHittingTime (Measure.dirac x) {z} ≤ ENNReal.ofReal T) (f : S → ℝ) :
    Var[f; π] ≤ T * κ.dirichletForm π f := by
  calc Var[f; π] = Var[fun x => f x - f z; π] :=
        (variance_sub_const Measurable.of_discrete.aestronglyMeasurable _).symm
    _ ≤ ∫ x, (f x - f z) ^ 2 ∂π :=
        variance_le_expectation_sq Measurable.of_discrete.aestronglyMeasurable
    _ ≤ T * κ.dirichletForm π (fun x => f x - f z) :=
        hrev.integral_sq_le_mul_dirichletForm (fun x hx => hT x hx) (by simp)
    _ = T * κ.dirichletForm π f := by rw [dirichletForm_sub_const]

/-- **The spectral gap from mean hitting times.** Let `κ` be reversible with respect to the
probability measure `π`, and suppose some function has nonzero variance. If the mean hitting time
of the state `z` is at most `T` from every other state, then `1 ≤ γ T`. -/
theorem IsReversible.one_le_spectralGap_mul (hrev : κ.IsReversible π)
    (hπ : ∃ f : S → ℝ, Var[f; π] ≠ 0) {z : S} {T : ℝ}
    (hT : ∀ x ≠ z, κ.meanHittingTime (Measure.dirac x) {z} ≤ ENNReal.ofReal T) :
    1 ≤ κ.spectralGap π * T := by
  have hvar := hrev.variance_le_mul_dirichletForm hT
  have hT0 : 0 < T := by
    obtain ⟨f, hf⟩ := hπ
    exact pos_of_mul_pos_left (((variance_nonneg f π).lt_of_ne' hf).trans_le (hvar f))
      (dirichletForm_nonneg κ π f)
  rw [← div_le_iff₀ hT0]
  refine le_spectralGap hπ fun f hf => ?_
  rw [div_le_div_iff₀ hT0 ((variance_nonneg f π).lt_of_ne' hf), one_mul, mul_comm]
  exact hvar f

end IsReversible

end ProbabilityTheory.Kernel
