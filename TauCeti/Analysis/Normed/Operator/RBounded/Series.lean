/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RBounded.WeakLimit

/-!
# Weak sums of operator families

If `G i` is the weak operator sum of `F j i` over `j : ℕ`, then the family bound of `G` is at
most the sum of the family bounds of the rows `F j`. The summation uses the same parameter `i`
in every row; no bound on the union of the rows is required.

`TauCeti.RBounded.familyBound_range_le_tsum_of_tendsto` allows two different moments, any
coefficient law and an output moment at least one. Weak convergence is tested separately at
each input vector and continuous linear functional. The sum operators are given in advance,
so neither completeness nor convergence in operator norm is assumed. The estimate is useful
when the row bounds have finite sum; if their sum is infinite, the inequality still holds.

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
The weak sums share a common parameter, and the input and output moments may differ. -/
theorem familyBound_range_le_tsum_of_tendsto {ι : Type*} (hp : 1 ≤ p)
    (F : ℕ → ι → X →L[𝕜] Y) (G : ι → X →L[𝕜] Y)
    (hw : ∀ i x (y : StrongDual 𝕜 Y),
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, y (F j i x)) atTop (𝓝 (y (G i x)))) :
    familyBound ν p q (range G) ≤ ∑' j, familyBound ν p q (range (F j)) := by
  classical
  rcases eq_or_ne (∑' j, familyBound ν p q (range (F j))) ∞ with hC | hC
  · rw [hC]
    exact le_top
  refine familyBound_range_le_of_tendsto (l := atTop) hp
    (F := fun n i ↦ ∑ j ∈ Finset.range n, F j i) (Eventually.of_forall fun n ↦ ?_) ?_
  · rw [familyBound_def]
    refine iSup_le fun k ↦ iSup_le fun T ↦ iSup_le fun hT ↦ iSup_le fun x ↦ ?_
    choose a ha using hT
    obtain rfl : T = fun i ↦ ∑ j ∈ Finset.range n, F j (a i) := (funext ha).symm
    rcases eq_or_ne (lawNorm ν q x) ∞ with hx | hx
    · simp [hx]
    rw [ENNReal.div_le_iff_le_mul (.inr hC) (.inl hx)]
    calc
      lawNorm ν p (fun i ↦ (∑ j ∈ Finset.range n, F j (a i)) (x i))
          ≤ ∑ j ∈ Finset.range n, lawNorm ν p (fun i ↦ F j (a i) (x i)) := by
            simpa only [sum_apply, ← Finset.sum_fn] using
              Finset.le_sum_of_subadditive (lawNorm ν p) (by simp)
                (lawNorm_add_le hp) (s := Finset.range n) (fun j i ↦ F j (a i) (x i))
      _ ≤ ∑ j ∈ Finset.range n, familyBound ν p q (range (F j)) * lawNorm ν q x := by
        refine Finset.sum_le_sum fun j _ ↦ lawNorm_le_familyBound_mul ?_
          (fun i ↦ mem_range_self (a i)) hx
        exact ne_top_of_le_ne_top hC (le_tsum (fun j ↦ familyBound ν p q (range (F j))) j)
      _ = (∑ j ∈ Finset.range n, familyBound ν p q (range (F j))) * lawNorm ν q x :=
        (Finset.sum_mul ..).symm
      _ ≤ (∑' j, familyBound ν p q (range (F j))) * lawNorm ν q x :=
        mul_le_mul_left (sum_le_tsum _) _
  · intro i x y
    simpa only [sum_apply, _root_.map_sum] using hw i x y

end TauCeti.RBounded
