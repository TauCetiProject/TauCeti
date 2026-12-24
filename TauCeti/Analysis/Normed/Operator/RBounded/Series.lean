/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.WeakLimit

/-!
# Weak sums of operator families

If `G i` is the weak operator sum of `F j i` over `j : J`, then the family bound of `G` is at
most the sum of the family bounds of the rows `F j`. The summation uses the same parameter `i`
in every row; no bound on the union of the rows is required.

`TauCeti.RBounded.familyBound_range_le_tsum_of_hasSum` allows two different moments, any
coefficient law and an output moment at least one. The weak sums are taken along any
nontrivial summation filter, so both unconditional sums and limits of the partial sums
over `Finset.range n` (the filter `SummationFilter.conditional ℕ`) are covered. Weak
convergence is tested separately at each input vector and continuous linear functional. The
sum operators are given in advance, so neither completeness nor convergence in operator norm
is assumed. The estimate is useful when the row bounds have finite sum; if their sum is
infinite, the inequality still holds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.1.b, Proposition 8.1.24, pp. 182–183.
-/

public noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal

namespace TauCeti.RBounded

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [OpensMeasurableSpace 𝕜]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {ν : Measure 𝕜} {p q : ℝ≥0∞}

/-- The bound of a family of weak operator sums is at most the sum of the row bounds.
The weak sums share a common parameter and are taken along any nontrivial summation filter `L`;
the input and output moments may differ. -/
theorem familyBound_range_le_tsum_of_hasSum {ι J : Type*} {L : SummationFilter J} [L.NeBot]
    (hp : 1 ≤ p) (F : J → ι → X →L[𝕜] Y) (G : ι → X →L[𝕜] Y)
    (hw : ∀ i x (y : StrongDual 𝕜 Y), HasSum (fun j ↦ y (F j i x)) (y (G i x)) L) :
    familyBound ν p q (range G) ≤ ∑' j, familyBound ν p q (range (F j)) := by
  classical
  refine familyBound_range_le_of_tendsto (l := L.filter) hp
    (F := fun s i ↦ ∑ j ∈ s, F j i) (Eventually.of_forall fun s ↦ ?_) ?_
  · rw [familyBound_def]
    refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
    choose a ha using hT
    obtain rfl : T = fun i ↦ ∑ j ∈ s, F j (a i) := (funext ha).symm
    calc
      lawNorm ν p (fun i ↦ (∑ j ∈ s, F j (a i)) (x i)) / lawNorm ν q x
          ≤ (∑ j ∈ s, lawNorm ν p (fun i ↦ F j (a i) (x i))) / lawNorm ν q x := by
            refine ENNReal.div_le_div_right ?_ _
            simpa only [sum_apply, ← Finset.sum_fn] using
              Finset.le_sum_of_subadditive (lawNorm ν p) (by simp)
                (lawNorm_add_le hp) s (fun j i ↦ F j (a i) (x i))
      _ = ∑ j ∈ s, lawNorm ν p (fun i ↦ F j (a i) (x i)) / lawNorm ν q x := by
        simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ ∑' j, familyBound ν p q (range (F j)) :=
        (Finset.sum_le_sum fun j _ ↦ div_le_familyBound (fun i ↦ mem_range_self (a i)) x).trans
          (sum_le_tsum s)
  · intro i x y
    simp only [sum_apply, _root_.map_sum]
    exact hw i x y

end TauCeti.RBounded
