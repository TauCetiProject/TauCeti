/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.LukasiewiczBridge
public import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree
import TauCeti.MeasureTheory.Constructions.Pi.Cond

/-!
# Examples: the Łukasiewicz bridge

The Łukasiewicz bridge is the path of `n` independent offspring numbers conditioned on having sum
`n - 1`.

* `ν = ½ δ₀ + ½ δ₂` has span `2`. For even `n` the conditioning is on a null event, and the
  conditioned law is the zero measure. With `a = 0` and `F = 1` the two means compared in
  `TauCeti.Probability.eventually_abs_integral_stopAt_lukasiewiczPath_sub_le` are then `0` and `1`,
  so its hypothesis of span `1` is needed.
* For geometric offspring of parameter `p ≠ 0`, any two words of length `n` and sum `n - 1` have the
  same mass under the conditioned law.
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval

namespace TauCeti.Examples.LukasiewiczBridge

/-- Letters `0` and `2` do not add up to `n - 1` for even `n`. -/
theorem cond_binary_eq_zero {n : ℕ} (hn : Even n) :
    (Measure.pi fun _ : Fin n ↦ GaltonWatsonConditionedTree.binary)[|{x | ∑ i, x i + 1 = n}] =
      0 := by
  have hbinary : ∀ᵐ k ∂GaltonWatsonConditionedTree.binary, Even k := by
    simp [GaltonWatsonConditionedTree.binary, ae_add_measure_iff]
  have hall : ∀ᵐ x ∂Measure.pi fun _ : Fin n ↦ GaltonWatsonConditionedTree.binary,
      ∀ i, Even (x i) :=
    ae_all_iff.2 fun i ↦ (measurePreserving_eval _ i).quasiMeasurePreserving.ae hbinary
  refine cond_eq_zero.2 (.inr (measure_eq_zero_iff_ae_notMem.2 ?_))
  filter_upwards [hall] with x hx hsum
  exact Nat.not_even_iff_odd.2 (hsum ▸ (Finset.even_sum _ fun i _ ↦ hx i).add_one) hn

/-- For `ν = ½ δ₀ + ½ δ₂` and even `n`, the two means compared in
`eventually_abs_integral_stopAt_lukasiewiczPath_sub_le` differ by `1` at `a = 0` and `F = 1`, for
every scale `c` of the path. -/
example {n : ℕ} (hn : Even n) (c : ℝ) :
    let P := Measure.pi fun _ : Fin n ↦ GaltonWatsonConditionedTree.binary
    let X : (Fin n → ℕ) → C(I, ℝ) := fun x ↦ interpolate n fun j ↦
      (List.ofFn x).lukasiewiczPath j / c
    |∫ _, (1 : ℝ) ∂P[|{x | ∑ i, x i + 1 = n}] -
        ∫ x, 1 * (gaussianPDFReal (X x 0) (1 - ((0 : I) : ℝ)).toNNReal 0 / gaussianPDFReal 0 1 0)
          ∂P| = 1 := by
  intro P X
  have hX (x : Fin n → ℕ) : X x 0 = 0 := by
    simpa [X] using interpolate_apply_of_mul_eq (n := n) (k := 0) (s := 0)
      (fun j ↦ ((List.ofFn x).lukasiewiczPath j : ℝ) / c) (by simp)
  simp [P, hX, cond_binary_eq_zero hn, (gaussianPDFReal_pos 0 1 0 one_ne_zero).ne']

/-- For geometric offspring of parameter `p ≠ 0`, two words of length `n` and sum `n - 1` have the
same probability under the conditioned law. For `p = 1` and `n ≥ 2` this probability is `0`. -/
example {p : unitInterval} (hp : p ≠ 0) {n : ℕ} {x y : Fin n → ℕ} (hx : ∑ i, x i + 1 = n)
    (hy : ∑ i, y i + 1 = n) :
    (Measure.pi fun _ : Fin n ↦ geometricMeasure p)[|{x | ∑ i, x i + 1 = n}].real {x} =
      (Measure.pi fun _ : Fin n ↦ geometricMeasure p)[|{x | ∑ i, x i + 1 = n}].real {y} := by
  classical
  simp only [cond_pi_real_singleton, Set.mem_ofPred_eq, hx, hy, ite_true,
    geometricMeasure_real_singleton hp, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Nat.succ_injective (hx.trans hy.symm)]

end TauCeti.Examples.LukasiewiczBridge
