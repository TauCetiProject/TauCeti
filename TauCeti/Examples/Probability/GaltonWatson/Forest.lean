/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.GaltonWatson.ConditionedTree
public import TauCeti.Probability.GaltonWatson.Forest
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.Probability.ProductMeasure
import TauCeti.Topology.UnitInterval.Half

/-!
# Examples: depth-first words of Bienaymé–Galton–Watson trees and forests

Worked values for the first-passage word `TauCeti.firstPassageWord` and for the laws of
`TauCeti.Probability.GaltonWatson.Forest`.

* A sequence that starts with `2, 0, 0` has the first-passage word `[2, 0, 0]` at `-1`. No sequence
  has `[0, 2, 0]`, since the walk already equals `-1` at time `1`. The constant sequence `1` has no
  first-passage word.
* For the offspring law `½ δ₀ + ½ δ₂`, the depth-first word of the tree is `[2, 0, 0]` with
  probability `⅛`, which is also the probability of this first-passage word, and it is never
  `[0, 2, 0]`.
* For the offspring law `δ₁`, the tree is almost surely infinite.
* Two trees have two vertices in total with probability `ν {0} ^ 2`.
* For `½ δ₀ + ½ δ₂`, the mean number of leaves on the event that the tree has three vertices is `¼`:
  this tree has two leaves and probability `⅛`.
* Kemperman's formula for functions of the word needs their invariance under rotations: it fails for
  the function that tests whether the first letter is `0`.
* Kemperman's formula with the truncated difference `n - r` needs `r ≤ n`: for `r = 1` and `n = 0`
  the difference `0 - 1 = 0` makes the right side `1`, while the left side is `0`. The form with the
  event `ξ_1 + ⋯ + ξ_n + r = n` holds for all `r` and `n`.
* The height process reaches `1` before the walk first equals `-1` with probability `1 - ν {0}`,
  the probability that the first tree has an edge.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.2.
* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  §6.2.
-/

public section

open MeasureTheory Measure TauCeti TauCeti.LocallyFiniteTree
open scoped ENNReal

namespace TauCeti.Examples.GaltonWatsonForest

/-! ### First-passage words -/

/-- The walk of `2, 0, 0, …` is `0, 1, 0, -1, …`: its first-passage word at `-1` is
`[2, 0, 0]`. -/
example (x : ℕ → ℕ) (h0 : x 0 = 2) (h1 : x 1 = 0) (h2 : x 2 = 0) :
    firstPassageWord 1 x = some [2, 0, 0] := by
  refine firstPassageWord_eq_some_iff.2 ⟨by simp, PiNat.mem_wordCylinder_iff.2 fun i hi ↦ ?_⟩
  have : i < 3 := by simpa using hi
  interval_cases i <;> simpa

/-- The word `[0, 2, 0]` is no first-passage word at `-1`: the walk stops at time `1`. -/
example (x : ℕ → ℕ) : firstPassageWord 1 x ≠ some [0, 2, 0] := fun h ↦
  absurd (firstPassageWord_eq_some_iff.1 h).1 (by simp)

/-- The walk of the constant sequence `1` stays at `0`: it has no first-passage word at `-1`. -/
theorem firstPassageWord_one_const_one : firstPassageWord 1 (fun _ ↦ 1) = none := by
  simp [forestWalk_eq_sum]

/-! ### Binary offspring -/

open GaltonWatsonConditionedTree (binary)

/-- For `½ δ₀ + ½ δ₂`, the walk with steps `x i - 1` starts with the steps `+1, -1, -1`, and so
first equals `-1` at time `3`, with probability `⅛`. -/
theorem infinitePi_binary_firstPassageWord :
    infinitePi (fun _ : ℕ ↦ binary) {x | firstPassageWord 1 x = some [2, 0, 0]} =
      2⁻¹ * 2⁻¹ * 2⁻¹ := by
  rw [setOf_firstPassageWord_eq_some (by simp), infinitePi_wordCylinder]
  simp [mul_assoc]

/-- For `½ δ₀ + ½ δ₂`, the tree with the depth-first word `[2, 0, 0]`, a root with two leaves, has
the same probability `⅛`. -/
example : bgwLaw binary {T | T.toPlaneTree?.map PlaneTree.degrees = some [2, 0, 0]} =
    2⁻¹ * 2⁻¹ * 2⁻¹ := by
  rw [bgwLaw_degrees_eq, infinitePi_binary_firstPassageWord]

/-- For every offspring law, the word `[0, 2, 0]` has probability `0` as a depth-first word: it
codes no tree. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    bgwLaw ν {T | T.toPlaneTree?.map PlaneTree.degrees = some [0, 2, 0]} = 0 := by
  rw [bgwLaw_degrees_eq]
  simp

/-- For `½ δ₀ + ½ δ₂`, the mean number of leaves on the event that the tree has three vertices is
`¼`: such a tree is a root with two leaves, and it has probability `⅛`. -/
example : ∫⁻ T in {T | T.vertexCount = (3 : ℕ)},
    T.toPlaneTree?.elim 0 (fun t ↦ (t.degrees.count 0 : ℝ≥0∞)) ∂bgwLaw binary = 4⁻¹ := by
  have h2 : (binary ∗ binary) {2} = 2⁻¹ := by
    rw [conv_apply_singleton_nat]
    simp [Finset.sum_range_succ, ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel]
  rw [setLIntegral_bgwLaw_count_degrees _ (by simp)]
  simp [h2, ← ENNReal.mul_inv]
  norm_num

/-! ### Invariance under rotations -/

/-- Kemperman's formula fails for a function that is not invariant under rotations. The function
that tests whether the first letter is `0` vanishes at the word `[1, 0]` of the only tree with two
vertices, but not at the word `[0, 1]`, which also adds up to `1`. So the two sides differ as
soon as `ν {0}` and `ν {1}` are positive. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((2 : ℕ) : ℝ≥0∞) * ∫⁻ T in {T | T.vertexCount = (2 : ℕ)},
        T.toPlaneTree?.elim 0 (fun t ↦ if t.degrees.head? = some 0 then 1 else 0) ∂bgwLaw ν = 0 ∧
      ∫⁻ x in {x : Fin 2 → ℕ | ∑ i, x i + 1 = 2},
        (if (List.ofFn x).head? = some 0 then 1 else 0) ∂Measure.pi (fun _ ↦ ν) =
          ν {0} * ν {1} := by
  constructor
  · rw [setLIntegral_eq_zero (measurableSet_eq_fun (by fun_prop) measurable_const) fun T hT ↦ ?_,
      mul_zero]
    rcases h : T.toPlaneTree? with _ | t
    · simp
    · have hsize : t.size = 2 := by
        rw [← toPlaneTree?_eq_some_iff.1 h, Set.mem_ofPred_eq,
          PlaneTree.vertexCount_toLocallyFinite] at hT
        exact_mod_cast hT
      obtain ⟨_, _ | ⟨s, ts⟩⟩ := t <;> simp_all
  · have h (x : Fin 2 → ℕ) : {x : Fin 2 → ℕ | ∑ i, x i + 1 = 2}.indicator
        (fun x ↦ if (List.ofFn x).head? = some 0 then (1 : ℝ≥0∞) else 0) x =
          ({![0, 1]} : Set (Fin 2 → ℕ)).indicator 1 x := by
      have hx : x = ![0, 1] ↔ x 0 = 0 ∧ x 1 = 1 := by simp [funext_iff, Fin.forall_fin_two]
      simp [Set.indicator_apply, hx]
      grind
    rw [← lintegral_indicator .of_discrete, lintegral_congr h, lintegral_indicator_one .of_discrete,
      pi_singleton]
    simp

/-! ### An infinite tree -/

/-- With one child per individual, the tree is almost surely infinite: the walk stays at `0`. -/
example : bgwLaw (dirac 1) {T | ¬T.IsFinite} = 1 := by
  rw [bgwLaw_not_isFinite, infinitePi_dirac fun _ : ℕ ↦ 1]
  exact dirac_apply_of_mem fun n ↦ by simp [forestWalk_eq_sum]

/-! ### The height of the first tree -/

/-- The height process reaches `1` before the walk first equals `-1` exactly when the first tree has
an edge, with probability `1 - ν {0}`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∃ k : ℕ,
      k < Function.hittingAfter (forestWalk x) {-1} 0 ∧ 1 ≤ forestHeight x k} = 1 - ν {0} := by
  have h : {T : LocallyFiniteTree | T.generationSize 1 ≠ 0} = rootDegree ⁻¹' {0}ᶜ := by
    ext T
    simp
  rw [← bgwLaw_generationSize_ne_zero_eq_hittingAfter_forestHeight, h,
    ← map_apply measurable_rootDegree (measurableSet_singleton 0).compl, map_rootDegree_bgwLaw,
    prob_compl_eq_one_sub (measurableSet_singleton 0)]

/-! ### Forests of two trees -/

/-- Kemperman's formula for `r = n = 2`: two trees have two vertices in total, that is, both are
single vertices, with probability `ν {0} ^ 2`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    bgwForestLaw ν 2 {F | ∑ i, (F i).vertexCount = (2 : ℕ)} = ν {0} ^ 2 := by
  have h := natCast_mul_bgwForestLaw_sum_vertexCount ν (le_refl 2)
  have h2 : ν.convolutionPower 2 {0} = ν {0} ^ 2 := by
    rw [convolutionPower_succ, convolutionPower_one, conv_apply_singleton_nat]
    simp [sq]
  rw [Nat.sub_self, h2] at h
  exact (ENNReal.mul_right_inj (by simp) (by simp)).1 h

/-- The form of Kemperman's formula with the truncated difference `n - r` fails for `r = 1` and
`n = 0`, where `n - r = 0`: the left side is `0` and the right side is `1`. The form
`natCast_mul_bgwForestLaw_sum_vertexCount_eq_pi`, with the event that the sum plus `r` is `n`, holds
there: both sides are `0`. -/
example (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    ((0 : ℕ) : ℝ≥0∞) * bgwForestLaw ν 1 {F | ∑ i, (F i).vertexCount = (0 : ℕ)} = 0 ∧
      ((1 : ℕ) : ℝ≥0∞) * ν.convolutionPower 0 {0 - 1} = 1 := by
  simp

end TauCeti.Examples.GaltonWatsonForest
