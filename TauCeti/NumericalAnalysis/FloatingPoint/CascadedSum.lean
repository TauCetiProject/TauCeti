/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.Error
public import TauCeti.NumericalAnalysis.FloatingPoint.TwoSum
import Mathlib.Algebra.Order.BigOperators.Group.List
import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.StandardModel

/-!
# Cascaded summation

Cascaded summation adds the numbers `x₀, x₁, …, x_m` of a floating-point format recursively, and
corrects the result by the rounding errors of the additions. Knuth's 2Sum (`TauCeti.twoSum`)
returns the rounding error `eᵢ` of the `i`-th addition exactly; the errors are added in a second
accumulator `e` in ordinary rounded arithmetic, and the result is the rounded sum of the two
accumulators. Pichat and Neumaier independently introduced this two-accumulator scheme.
Ogita, Rump and Oishi use 2Sum in place of a magnitude test and Fast2Sum.

With rounding to nearest, any tie rule, and `m u < 1` for the unit roundoff `u`, the result `σ`
satisfies, with `S = ∑ xᵢ` and `γ_m = m u / (1 - m u)`,

  `|σ - S| ≤ u |S| + γ_m² ∑ |xᵢ|`,

where for fixed `m` the coefficient `γ_m²` is quadratic in `u` as `u` tends to zero.
Underflow is allowed.
The sums `s + xᵢ` of the first accumulator and the last sum `s + e` must not exceed the largest
finite number in magnitude. Nothing is assumed about the other operations: 2Sum is exact for every
round-to-nearest function in the sense of `TauCeti.FloatingPointFormat.IsRoundToNearest`, which
saturates outside the finite range, and the second accumulator cannot overflow, because the errors
`eᵢ` are at most the spacing of the numbers in the top binade and there are few of them.

## Main definitions

* `TauCeti.cascadedStep`: one step `(s, e) ↦ (∘(s + x), ∘(e + eᵢ))`.
* `TauCeti.cascadedStepArgs`: the seven exact results that a step rounds.
* `TauCeti.cascadedSum rnd x₀ xs`: the cascaded sum of `x₀ :: xs`.

## Main results

* `TauCeti.FloatingPointFormat.IsRoundToNearest.cascadedStepArgs_bounded_iff`: for nearest rounding
  with representable first accumulator and incoming term, three range checks suffice for all
  seven operations.
* `TauCeti.FloatingPointFormat.abs_cascadedSum_sub_sum_le`: the error bound.

## References

* T. Ogita, S. M. Rump and S. Oishi, *Accurate sum and dot product*, SIAM Journal on Scientific
  Computing 26 (2005), 1955–1988.
* J.-M. Muller et al., *Handbook of Floating-Point Arithmetic*, 2nd ed., Birkhäuser, 2018,
  Algorithm 5.11 and Theorem 5.7, p. 182.
-/

public section

noncomputable section

namespace TauCeti

/-! ### The algorithm -/

/-- One step of cascaded summation on the state `p = (s, e)`: `(s, eᵢ) = 2Sum(s, x)` and
`e = ∘(e + eᵢ)`. -/
def cascadedStep (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) : ℝ × ℝ :=
  ((twoSum rnd p.1 x).1, rnd (p.2 + (twoSum rnd p.1 x).2))

/-- The state after adding `x` and accumulating its 2Sum correction. -/
theorem cascadedStep_def (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    cascadedStep rnd p x = ((twoSum rnd p.1 x).1, rnd (p.2 + (twoSum rnd p.1 x).2)) :=
  (rfl)

/-- The first accumulator after a step is the rounded sum. -/
@[simp, grind =]
theorem cascadedStep_fst (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    (cascadedStep rnd p x).1 = rnd (p.1 + x) :=
  twoSum_fst rnd p.1 x

/-- The second accumulator after a step adds the correction of 2Sum. -/
@[simp, grind =]
theorem cascadedStep_snd (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    (cascadedStep rnd p x).2 = rnd (p.2 + (twoSum rnd p.1 x).2) :=
  (rfl)

/-- The seven exact results that a step of cascaded summation rounds: the six of 2Sum and the sum
of the second accumulator and the correction. -/
def cascadedStepArgs (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) : List ℝ :=
  twoSumArgs rnd p.1 x ++ [p.2 + (twoSum rnd p.1 x).2]

/-- The defining formula of `cascadedStepArgs`. -/
theorem cascadedStepArgs_def (rnd : ℝ → ℝ) (p : ℝ × ℝ) (x : ℝ) :
    cascadedStepArgs rnd p x = twoSumArgs rnd p.1 x ++ [p.2 + (twoSum rnd p.1 x).2] :=
  (rfl)

/-- A step rounds the 2Sum arguments and the sum that updates the second accumulator. -/
@[simp]
theorem mem_cascadedStepArgs_iff {rnd : ℝ → ℝ} {p : ℝ × ℝ} {x z : ℝ} :
    z ∈ cascadedStepArgs rnd p x ↔ z ∈ twoSumArgs rnd p.1 x ∨
      z = p.2 + (twoSum rnd p.1 x).2 := by
  rw [cascadedStepArgs_def, List.mem_append, List.mem_singleton]

/-- Cascaded summation of `x₀ :: xs`: the steps start from the state `(x₀, 0)`, and the result is
the rounded sum `∘(s + e)` of the final state. -/
def cascadedSum (rnd : ℝ → ℝ) (x₀ : ℝ) (xs : List ℝ) : ℝ :=
  let p := xs.foldl (cascadedStep rnd) (x₀, 0)
  rnd (p.1 + p.2)

/-- The defining formula of `cascadedSum`. -/
theorem cascadedSum_def (rnd : ℝ → ℝ) (x₀ : ℝ) (xs : List ℝ) :
    cascadedSum rnd x₀ xs = rnd ((xs.foldl (cascadedStep rnd) (x₀, 0)).1 +
      (xs.foldl (cascadedStep rnd) (x₀, 0)).2) :=
  (rfl)

/-- The cascaded sum of one term is its rounding. -/
@[simp, grind =]
theorem cascadedSum_nil (rnd : ℝ → ℝ) (x₀ : ℝ) : cascadedSum rnd x₀ [] = rnd x₀ := by
  rw [cascadedSum_def, List.foldl_nil, add_zero]

/-- For a nonempty tail the remaining fold starts at the state after adding `x`. -/
theorem cascadedSum_cons (rnd : ℝ → ℝ) (x₀ x : ℝ) (xs : List ℝ) :
    cascadedSum rnd x₀ (x :: xs) =
      let p := xs.foldl (cascadedStep rnd) (cascadedStep rnd (x₀, 0) x)
      rnd (p.1 + p.2) :=
  (rfl)

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {rnd : ℝ → ℝ}

/-- For nearest rounding with representable first accumulator and incoming term,
the seven operations of a step of cascaded summation stay in range
exactly when the two sums `s + x` and `e + eᵢ` and the first subtraction of 2Sum do. -/
theorem IsRoundToNearest.cascadedStepArgs_bounded_iff (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ}
    {x : ℝ} (hp : p.1 ∈ F.numbers) (hx : x ∈ F.numbers) :
    (∀ z ∈ cascadedStepArgs rnd p x, |z| ≤ F.maxFinite) ↔
      (|p.1 + x| ≤ F.maxFinite ∧ |rnd (p.1 + x) - x| ≤ F.maxFinite) ∧
        |p.2 + (twoSum rnd p.1 x).2| ≤ F.maxFinite := by
  rw [cascadedStepArgs_def, List.forall_mem_append, h.twoSumArgs_bounded_iff hp hx,
    List.forall_mem_singleton]

/-! ### The second accumulator does not overflow -/

/-- A bound of `k` top-binade spacings on the magnitude of the second accumulator becomes
a bound of `k + 1` spacings when the correction is at most one spacing in magnitude and
the new bound is representable. -/
private theorem abs_rnd_add_le (h : F.IsRoundToNearest rnd) {k : ℕ} {e d : ℝ}
    (hk : (k + 1 : ℤ) < (F.radix : ℤ) ^ F.precision) (he : |e| ≤ F.value k F.emax)
    (hd : |d| ≤ F.value 1 F.emax) :
    |e + d| ≤ F.maxFinite ∧ |rnd (e + d)| ≤ F.value (k + 1) F.emax := by
  have hbound : |(k + 1 : ℤ)| < (F.radix : ℤ) ^ F.precision := by
    rwa [abs_of_nonneg (by positivity)]
  have hmem : F.value (k + 1) F.emax ∈ F.numbers :=
    F.value_mem_numbers (F.valid_iff.2 ⟨hbound, F.emin_lt_emax.le, le_rfl⟩)
  have hed : |e + d| ≤ F.value (k + 1) F.emax := by
    refine (abs_add_le e d).trans ((add_le_add he hd).trans_eq ?_)
    simp only [value_def]
    push_cast
    ring
  refine ⟨hed.trans ((le_abs_self _).trans (F.abs_le_maxFinite hmem)), ?_⟩
  rw [abs_le] at hed ⊢
  have h₁ := h.monotone hed.1
  have h₂ := h.monotone hed.2
  rw [h.eq_of_mem (F.neg_mem_numbers_iff.2 hmem)] at h₁
  rw [h.eq_of_mem hmem] at h₂
  exact ⟨h₁, h₂⟩

/-! ### The error bound -/

/-- What the analysis maintains for the state `p = (s, e)` after `k` steps: both accumulators are
numbers, and there are the exact sum `E` of the corrections and the sum `A` of their magnitudes
with `s + E = S`. Here `S` is the sum of the terms so far and `T` that of their magnitudes. -/
private structure StateBounds (F : FloatingPointFormat) (p : ℝ × ℝ) (k : ℕ) (S T E A : ℝ) :
    Prop where
  fst_mem : p.1 ∈ F.numbers
  snd_mem : p.2 ∈ F.numbers
  fst_add : p.1 + E = S
  abs_fst_le : |p.1| ≤ (1 + F.unitRoundoff .nearest) ^ k * T
  abs_le : |E| ≤ A
  le_mul : A ≤ ((1 + F.unitRoundoff .nearest) ^ k - 1) * T
  abs_snd_sub_le : |p.2 - E| ≤ ((1 + F.unitRoundoff .nearest) ^ (k - 1) - 1) * A
  abs_snd_le : |p.2| ≤ F.value k F.emax

/-- One step of cascaded summation maintains `StateBounds`. -/
private theorem StateBounds.step (h : F.IsRoundToNearest rnd) {p : ℝ × ℝ} {k : ℕ}
    {S T E A x : ℝ} (hp : StateBounds F p k S T E A) (hx : x ∈ F.numbers)
    (hk : ((k + 1 : ℕ) : ℝ) * F.unitRoundoff .nearest < 1) (hΩ : |p.1 + x| ≤ F.maxFinite) :
    StateBounds F (cascadedStep rnd p x) (k + 1) (S + x) (T + |x|) (E + (twoSum rnd p.1 x).2)
      (A + |(twoSum rnd p.1 x).2|) := by
  set u := F.unitRoundoff .nearest
  have hu : 0 ≤ u := (F.unitRoundoff_pos _).le
  have htwo := twoSum_add h hp.fst_mem hx
  rw [twoSum_fst] at htwo
  set d := (twoSum rnd p.1 x).2
  have hdeq : d = p.1 + x - rnd (p.1 + x) := by linarith
  have hdmem : d ∈ F.numbers := hdeq ▸ h.add_sub_mem_numbers hp.fst_mem hx
  have herr := (h.hasRelativeError_add hp.fst_mem hx hΩ).1.abs_sub_le
  have hd : |d| ≤ u * |p.1 + x| := by rwa [hdeq, abs_sub_comm]
  have hs : |rnd (p.1 + x)| ≤ (1 + u) * |p.1 + x| := by
    linarith [abs_sub_abs_le_abs_sub (rnd (p.1 + x)) (p.1 + x)]
  have hgrow := abs_le_mul_one_add_and_add_abs_le hu (one_le_pow₀ (le_add_of_nonneg_right hu))
    hp.abs_fst_le hp.le_mul hs hd
  have hrange := abs_rnd_add_le h
    (by exact_mod_cast natCast_lt_radix_pow_of_mul_unitRoundoff_lt_one hk) hp.abs_snd_le
    (d := d) (by rw [hdeq, abs_sub_comm]; exact h.abs_sub_le_value_one_emax hΩ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cascadedStep_fst]
    exact h.mem_numbers _
  · rw [cascadedStep_snd]
    exact h.mem_numbers _
  · rw [cascadedStep_fst]
    linarith [hp.fst_add]
  · rw [cascadedStep_fst, pow_succ]
    exact hgrow.1
  · exact (abs_add_le _ _).trans (add_le_add hp.abs_le le_rfl)
  · rw [pow_succ]
    exact hgrow.2
  · rw [cascadedStep_snd, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · -- the first correction is added to `0`, which is exact
      have hA : A = 0 := le_antisymm (by simpa using hp.le_mul) ((abs_nonneg _).trans hp.abs_le)
      have hE : E = 0 := abs_nonpos_iff.1 (hA ▸ hp.abs_le)
      have he : p.2 = 0 := abs_nonpos_iff.1 (by simpa [hE] using hp.abs_snd_sub_le)
      rw [he, zero_add, h.eq_of_mem hdmem, hE]
      simp
    · have hb := (h.hasRelativeError_add hp.snd_mem hdmem hrange.1).1.abs_sub_add_le
        (one_le_pow₀ (le_add_of_nonneg_right hu)) hp.abs_le hp.abs_snd_sub_le
      rwa [← pow_succ, Nat.sub_add_cancel hk0] at hb
  · rw [cascadedStep_snd]
    exact_mod_cast hrange.2

/-- The bounds for the state of cascaded summation after all terms of `xs`. -/
private theorem exists_stateBounds (h : F.IsRoundToNearest rnd) {x₀ : ℝ} (hx₀ : x₀ ∈ F.numbers)
    (xs : List ℝ) (hxs : ∀ x ∈ xs, x ∈ F.numbers)
    (hn : (xs.length : ℝ) * F.unitRoundoff .nearest < 1)
    (hΩ : ∀ (i : ℕ) (hi : i < xs.length),
      |((xs.take i).foldl (cascadedStep rnd) (x₀, 0)).1 + xs[i]| ≤ F.maxFinite) :
    ∃ E A, StateBounds F (xs.foldl (cascadedStep rnd) (x₀, 0)) xs.length (x₀ + xs.sum)
      (|x₀| + (xs.map abs).sum) E A := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨0, 0, by constructor <;> simp [hx₀]⟩
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton] at hn
    obtain ⟨E, A, hp⟩ := ih (fun y hy ↦ hxs y (List.mem_append_left _ hy))
      (natCast_mul_lt_one_of_le (Nat.le_succ _) hn) fun i hi ↦ by
        have := hΩ i (by rw [List.length_append]; omega)
        rwa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at this
    have hlast := hΩ xs.length (by simp)
    rw [List.take_left, List.getElem_concat_length rfl] at hlast
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
      List.length_singleton, List.sum_append, List.sum_singleton, List.map_append, List.map_cons,
      List.map_nil, ← add_assoc]
    exact ⟨_, _, hp.step h (hxs x (by simp)) hn hlast⟩

/-- **The error of cascaded summation** (Ogita, Rump and Oishi). Let `rnd` round to nearest, with
any tie rule, let `x₀` and the `m` terms of `xs` be numbers of the format, and let `m u < 1`. If
no sum of the first accumulator and the next term, and not the final sum of the two accumulators,
exceeds the largest finite number in magnitude, then the cascaded sum `σ` of `x₀ :: xs` satisfies
`|σ - S| ≤ u |S| + γ_m² (|x₀| + ∑ |xᵢ|)`, where `S = x₀ + ∑ xᵢ`. Underflow is allowed. -/
theorem abs_cascadedSum_sub_sum_le (F : FloatingPointFormat) {rnd : ℝ → ℝ}
    (h : F.IsRoundToNearest rnd) {x₀ : ℝ} {xs : List ℝ} (hx₀ : x₀ ∈ F.numbers)
    (hxs : ∀ x ∈ xs, x ∈ F.numbers) (hn : (xs.length : ℝ) * F.unitRoundoff .nearest < 1)
    (hΩ : ∀ (i : ℕ) (hi : i < xs.length),
      |((xs.take i).foldl (cascadedStep rnd) (x₀, 0)).1 + xs[i]| ≤ F.maxFinite)
    (hΩ' : |(xs.foldl (cascadedStep rnd) (x₀, 0)).1 + (xs.foldl (cascadedStep rnd) (x₀, 0)).2| ≤
      F.maxFinite) :
    |cascadedSum rnd x₀ xs - (x₀ + xs.sum)| ≤
      F.unitRoundoff .nearest * |x₀ + xs.sum| +
        roundingGamma (F.unitRoundoff .nearest) xs.length ^ 2 * (|x₀| + (xs.map abs).sum) := by
  obtain ⟨E, A, hp⟩ := exists_stateBounds h hx₀ xs hxs hn hΩ
  have herr := (h.hasRelativeError_add hp.fst_mem hp.snd_mem hΩ').1.abs_sub_le
  rw [← cascadedSum_def rnd x₀ xs] at herr
  set p := xs.foldl (cascadedStep rnd) (x₀, 0)
  set u := F.unitRoundoff .nearest
  set S := x₀ + xs.sum
  set T := |x₀| + (xs.map abs).sum
  set m := xs.length
  have hu : 0 ≤ u := (F.unitRoundoff_pos _).le
  have hT : 0 ≤ T := add_nonneg (abs_nonneg _) (List.sum_nonneg (by simp))
  have hpS : p.1 + p.2 = S + (p.2 - E) := by linarith [hp.fst_add]
  -- the error is `u |S|` and `1 + u` times the error of the second accumulator
  have hmain : |cascadedSum rnd x₀ xs - S| ≤ u * |S| + (1 + u) * |p.2 - E| := by
    rw [hpS] at herr
    have h₁ := abs_add_le (cascadedSum rnd x₀ xs - (S + (p.2 - E))) (p.2 - E)
    conv_lhs at h₁ => rw [← sub_sub, sub_add_cancel]
    nlinarith [mul_le_mul_of_nonneg_left (abs_add_le S (p.2 - E)) hu]
  have hγ : (1 + u) ^ m - 1 ≤ roundingGamma u m := one_add_pow_sub_one_le_roundingGamma hu hn
  have hg : 0 ≤ (1 + u) ^ m - 1 := sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right hu))
  have hA : 0 ≤ A := (abs_nonneg _).trans hp.abs_le
  -- one more factor `1 + u` turns the coefficient `(1 + u) ^ (m - 1) - 1` into at most
  -- `(1 + u) ^ m - 1`
  have hpow : (1 + u) * ((1 + u) ^ (m - 1) - 1) ≤ (1 + u) ^ m - 1 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · simp [hm]
    · rw [mul_sub, ← pow_succ', Nat.sub_add_cancel hm]
      linarith
  refine hmain.trans (add_le_add le_rfl ?_)
  calc (1 + u) * |p.2 - E| ≤ (1 + u) * (((1 + u) ^ (m - 1) - 1) * A) :=
        mul_le_mul_of_nonneg_left hp.abs_snd_sub_le (by linarith)
    _ = (1 + u) * ((1 + u) ^ (m - 1) - 1) * A := (mul_assoc _ _ _).symm
    _ ≤ ((1 + u) ^ m - 1) * A := mul_le_mul_of_nonneg_right hpow hA
    _ ≤ ((1 + u) ^ m - 1) * (((1 + u) ^ m - 1) * T) := mul_le_mul_of_nonneg_left hp.le_mul hg
    _ = ((1 + u) ^ m - 1) ^ 2 * T := by rw [← mul_assoc, ← sq]
    _ ≤ roundingGamma u m ^ 2 * T := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg hγ 2) hT

end FloatingPointFormat

end TauCeti
