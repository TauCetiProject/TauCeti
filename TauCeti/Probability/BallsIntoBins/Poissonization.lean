/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn
public import TauCeti.Combinatorics.Optimization.ListSchedule
public import TauCeti.Geometry.Convex.ConvexSpace.NNReal
public import TauCeti.Probability.Distributions.Multinomial.Basic
import TauCeti.Probability.Distributions.Categorical.Uniform
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.MeanMass

/-!
# Poissonization of the loads of balls in bins

Throw `m` balls independently and uniformly into `n` bins. An outcome is `ω : Fin m → Fin n`, the
bin of each ball, and `TauCeti.load 1 ω j` is the number of balls in bin `j`. This file compares
the law of the load vector with the law of `n` independent Poisson loads of mean `m / n`.

The load vector has the multinomial law of `m` trials with equal weights. The product of the
Poisson laws, restricted to the vectors of sum `m`, is that multinomial law times the Poisson mass
`Po(m){m} = e^(-m) m^m / m!`. The upper Stirling bound `m! ≤ e √m (m / e)^m` bounds the inverse
of this mass by `e √m`.

## Main statements

* `TauCeti.Probability.map_load_one_uniformOn`: under the uniform law, the load vector has the
  multinomial law with equal weights.
* `TauCeti.Probability.lintegral_load_le_poisson`: for `m ≥ 1` balls and every function
  `f ≥ 0` of the load vector, the mean of `f` is at most `e √m` times its mean under `n`
  independent Poisson loads of mean `m / n`.

## References

* M. Mitzenmacher, *The power of two choices in randomized load balancing*, PhD thesis,
  University of California, Berkeley, 1996, Theorem 2.11, p. 28. It proves the inequality with
  the factor `√(2 π e m)`.
-/

public section

noncomputable section

open Convexity Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

/-- Under the uniform law on the outcomes `J → I`, the load vector has the multinomial law of
`card J` trials with equal weights. -/
theorem map_load_one_uniformOn {J I : Type*} [Fintype J] [Fintype I] [Nonempty I] [DecidableEq I]
    [MeasurableSpace I] [MeasurableSingletonClass I] :
    (uniformOn (Set.univ : Set (J → I))).map (load 1) =
      multinomialMeasure (Fintype.card J) (StdSimplex.barycenter : StdSimplex ℝ I).toNNReal := by
  have hpi := uniformOn_pi (ι := J) (f := fun _ ↦ (Set.univ : Set I))
  rw [Set.pi_univ] at hpi
  have hload : (load 1 : (J → I) → I → ℕ) = fun ω j ↦ #{i | ω i = j} :=
    funext₂ fun ω j ↦ by rw [load_one_apply, Nat.cast_id]
  rw [hpi, ← categoricalMeasure_toNNReal_barycenter, hload, map_card_filter_pi_categoricalMeasure]

/-- **Poissonization.** For `m ≥ 1` balls in `n` bins and every function `f ≥ 0` of the load
vector, the mean of `f` under the uniform law is at most `e √m` times its mean under `n`
independent Poisson loads of mean `m / n`. -/
theorem lintegral_load_le_poisson {m n : ℕ} (hm : 1 ≤ m) (f : (Fin n → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, f (load 1 ω) ∂(uniformOn (Set.univ : Set (Fin m → Fin n))) ≤
      ENNReal.ofReal (exp 1 * √(m : ℝ)) *
        ∫⁻ x, f x ∂(Measure.pi fun _ : Fin n ↦ poissonMeasure ((m : ℝ≥0) / n)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [Measure.eq_zero_of_isEmpty (uniformOn _), lintegral_zero_measure]
    exact zero_le
  have : NeZero n := ⟨hn.ne'⟩
  have hinv := inv_poissonMeasure_natCast_singleton_le (n := m) (by omega)
  have hPo : poissonMeasure (m : ℝ≥0) {m} ≠ 0 :=
    (poissonMeasure_singleton_ne_zero_iff _ _).2 (.inl (Nat.cast_ne_zero.2 (by omega)))
  have hrate : (fun _ : Fin n ↦ poissonMeasure ((m : ℝ≥0) / n)) = fun i ↦ poissonMeasure
      ((m : ℝ≥0) * (StdSimplex.barycenter : StdSimplex ℝ (Fin n)).toNNReal.weights i) := by
    ext1 i
    rw [StdSimplex.weights_toNNReal_barycenter, Fintype.card_fin, div_eq_mul_inv]
  rw [← lintegral_map (f := f) .of_discrete .of_discrete, map_load_one_uniformOn,
    Fintype.card_fin, hrate]
  refine (lintegral_mono' (multinomialMeasure_le_smul_pi_poissonMeasure _ m hPo) le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]
  gcongr

end TauCeti.Probability
