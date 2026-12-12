/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Combinatorics.Optimization.ListSchedule
public import TauCeti.Geometry.Convex.ConvexSpace.NNReal
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.Distributions.Categorical.Uniform
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Poisson.MeanMass

/-!
# Poissonization of the loads of balls in bins

Throw `m` balls independently and uniformly into `n ≥ 1` bins. An outcome is `ω : Fin m → Fin n`,
the bin of each ball, and `TauCeti.load 1 ω j` is the number of balls in bin `j`. This file
compares the law of the load vector with the law of `n` independent Poisson loads of mean `m / n`.
It also defines `TauCeti.maxLoad L`, the largest entry of a load vector `L`, which is `0` when
there are no bins.

For `n ≥ 1`, the load vector has the multinomial law of `m` trials with equal weights. The product
of the Poisson laws, restricted to the vectors of sum `m`, is that multinomial law times the
Poisson mass `Po(m){m} = e^(-m) m^m / m!`. For `m ≥ 1`, the upper Stirling bound
`m! ≤ e √m (m / e)^m` holds, and it bounds the inverse of this mass by `e √m`. This comparison
holds for a multinomial law with any weights. For `n = 0` and `m ≥ 1` there is no outcome, the
uniform law is `0`, and the comparison is trivial.

## Main definitions

* `TauCeti.maxLoad`: the largest entry of a load vector, `Finset.univ.sup L`.

## Main statements

* `TauCeti.Probability.map_load_one_uniformOn`: under the uniform law, the load vector has the
  multinomial law with equal weights.
* `Convexity.StdSimplex.multinomialMeasure_le_exp_one_mul_sqrt_smul_pi_poissonMeasure`: for
  `m ≥ 1`, the multinomial law of `m` trials with weights `p` is at most `e √m` times the product
  of the Poisson laws of means `m * pᵢ`.
* `TauCeti.Probability.lintegral_load_le_poisson`: for `m ≥ 1` balls, `n` bins and every function
  `f ≥ 0` of the load vector, the lower integral of `f (load 1 ω)` under the uniform law is at
  most `e √m` times the lower integral of `f` under `n` independent Poisson laws of mean `m / n`.
  For `n ≥ 1` this compares two means; for `n = 0` the left side is `0`.

## References

* M. Mitzenmacher, *The power of two choices in randomized load balancing*, PhD thesis,
  University of California, Berkeley, 1996, Section 2.3, Theorem 2.11, p. 28. It proves the
  inequality with the factor `√(2 π e m)`, and it adapts an argument of Gonnet.
* G. Gonnet, *Expected length of the longest probe sequence in hash code searching*, J. ACM 28
  (1981), no. 2, 289-304.
-/

public section

noncomputable section

open Convexity Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The largest entry of a load vector `L`. It is `0` when there are no bins. -/
def maxLoad (L : ι → ℕ) : ℕ :=
  univ.sup L

-- The parentheses in `(rfl)` opt out of the exported-theorem exposure check.
/-- The defining formula of `maxLoad`. -/
theorem maxLoad_def (L : ι → ℕ) : maxLoad L = univ.sup L :=
  (rfl)

/-- With no bins, the largest load is `0`. -/
@[simp]
theorem maxLoad_of_isEmpty [IsEmpty ι] (L : ι → ℕ) : maxLoad L = 0 := by
  simp [maxLoad_def]

/-- The largest load is at most `k` if and only if every load is at most `k`. -/
theorem maxLoad_le_iff {L : ι → ℕ} {k : ℕ} : maxLoad L ≤ k ↔ ∀ j, L j ≤ k := by
  simp [maxLoad_def]

end TauCeti

namespace TauCeti.Probability

/-- Under the uniform law on the outcomes `J → I`, the load vector has the multinomial law of
`card J` trials with equal weights. -/
@[simp]
theorem map_load_one_uniformOn {J I : Type*} [Fintype J] [Fintype I] [Nonempty I] [DecidableEq I]
    [MeasurableSpace I] [MeasurableSingletonClass I] :
    (uniformOn (Set.univ : Set (J → I))).map (load 1) =
      multinomialMeasure (Fintype.card J) (StdSimplex.barycenter : StdSimplex ℝ I).toNNReal := by
  have hload : (load 1 : (J → I) → I → ℕ) = fun ω j ↦ #{i | ω i = j} :=
    funext₂ fun ω j ↦ by rw [load_one_apply, Nat.cast_id]
  rw [uniformOn_univ_pi (ι := J) (Ω := fun _ ↦ I), ← categoricalMeasure_toNNReal_barycenter,
    hload, map_card_filter_pi_categoricalMeasure]

/-- For `m ≥ 1`, the multinomial law of `m` trials with weights `p` is at most `e √m` times the
product of the Poisson laws of means `m * pᵢ`. -/
theorem _root_.Convexity.StdSimplex.multinomialMeasure_le_exp_one_mul_sqrt_smul_pi_poissonMeasure
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) {m : ℕ} (hm : 1 ≤ m) :
    multinomialMeasure m p ≤ ENNReal.ofReal (exp 1 * √(m : ℝ)) •
      Measure.pi (fun i ↦ poissonMeasure ((m : ℝ≥0) * p.weights i)) := by
  have hinv := inv_poissonMeasure_natCast_singleton_le (n := m) (by omega)
  have hPo : poissonMeasure (m : ℝ≥0) {m} ≠ 0 :=
    (poissonMeasure_singleton_ne_zero_iff _ _).2 (.inl (Nat.cast_ne_zero.2 (by omega)))
  refine (p.multinomialMeasure_le_smul_pi_poissonMeasure m hPo).trans
    (Measure.le_iff'.2 fun s ↦ ?_)
  simp only [smul_apply, smul_eq_mul]
  exact mul_le_mul_left hinv _

/-- **Poissonization.** For `m ≥ 1` balls, `n` bins and every function `f ≥ 0` of the load
vector, the lower integral of `f (load 1 ω)` under the uniform law is at most `e √m` times the
lower integral of `f` under `n` independent Poisson laws of mean `m / n`. For `n ≥ 1` the two
sides are means of `f`; for `n = 0` there is no outcome and the left side is `0`. -/
theorem lintegral_load_le_poisson {m n : ℕ} (hm : 1 ≤ m) (f : (Fin n → ℕ) → ℝ≥0∞) :
    ∫⁻ ω, f (load 1 ω) ∂(uniformOn (Set.univ : Set (Fin m → Fin n))) ≤
      ENNReal.ofReal (exp 1 * √(m : ℝ)) *
        ∫⁻ x, f x ∂(Measure.pi fun _ : Fin n ↦ poissonMeasure ((m : ℝ≥0) / n)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    rw [Measure.eq_zero_of_isEmpty (uniformOn _), lintegral_zero_measure]
    exact zero_le
  have : NeZero n := ⟨hn.ne'⟩
  have hrate : (fun _ : Fin n ↦ poissonMeasure ((m : ℝ≥0) / n)) = fun i ↦ poissonMeasure
      ((m : ℝ≥0) * (StdSimplex.barycenter : StdSimplex ℝ (Fin n)).toNNReal.weights i) := by
    ext1 i
    rw [weights_toNNReal_barycenter, Fintype.card_fin, div_eq_mul_inv]
  rw [← lintegral_map (f := f) .of_discrete .of_discrete, map_load_one_uniformOn,
    Fintype.card_fin, hrate]
  refine (lintegral_mono' ((StdSimplex.barycenter : StdSimplex ℝ (Fin n)).toNNReal
    |>.multinomialMeasure_le_exp_one_mul_sqrt_smul_pi_poissonMeasure hm) le_rfl).trans ?_
  rw [lintegral_smul_measure, smul_eq_mul]

end TauCeti.Probability
