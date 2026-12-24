/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.Combinatorics.Optimization.Hopfield.Energy
import TauCeti.InformationTheory.Hamming

/-!
# Single-unit retrieval of a pattern in a Hamming ball

A binary Hopfield network retrieves a pattern `ξ` from a configuration `x` near it when the
updates move the units of `x` to the values of `ξ`. This file proves the single-unit step of
that argument for arbitrary weights `W` and thresholds `θ`, in terms of the aligned field
`spin ξ i * localField W θ y i` of the configurations `y` in the Hamming ball of radius `d`
about `ξ`.

When the self-coupling `W i i` is nonpositive, setting unit `i` to the bit of `ξ` can only
lower the aligned field at `i` (`Matrix.localField_update`). So if the aligned field at `i` is
positive once unit `i` holds the bit of `ξ`, then the update of unit `i` gives it that bit
(`Matrix.asyncUpdate_apply_self_eq_of_mul_localField_update_pos`).

Suppose that at unit `i` the aligned field is nonnegative at every configuration of the ball
that agrees with `ξ` at `i`, positive at every such configuration strictly inside the ball, and
that `W i i ≤ 0`. Then the update of unit `i` gives it the value of `ξ` at every configuration
of the ball (`Matrix.asyncUpdate_apply_self_eq_of_hammingDist_le`). At a configuration that
agrees with `ξ` at `i` the field vanishes or has the sign of `ξ`, so the unit keeps its value. At
one that disagrees, correcting unit `i` gives a configuration strictly inside the ball, and the
previous step applies. An update that gives its unit the value of `ξ` does not increase the
Hamming distance to `ξ` (`Matrix.hammingDist_asyncUpdate_le_of_apply_self_eq`), so the ball is
invariant.

For zero thresholds and the unnormalised Hebbian weights, with zero diagonal, of `p` pairwise
orthogonal patterns on `n` units, the self-coupling vanishes, and the aligned field at a
configuration at distance `k` from a stored pattern is at least `n - p (2k + 1)`. This supplies
both hypotheses when `p (2d + 1) ≤ n`.

## References

* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
  University Press (2003), Chapter 42, for Hebbian storage and retrieval in Hopfield networks.
-/

public section

open TauCeti

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ} {θ : ι → ℝ}

/-- An update that gives unit `i` the bit of `y` at `i` does not increase the Hamming distance to
`y`. -/
theorem hammingDist_asyncUpdate_le_of_apply_self_eq {i : ι} {x y : ι → Bool}
    (h : W.asyncUpdate θ i x i = y i) :
    hammingDist (W.asyncUpdate θ i x) y ≤ hammingDist x y := by
  rw [asyncUpdate_eq_update, h]
  simpa using hammingDist_update_update_le x y i (y i) (y i)

/-- If the self-coupling at `i` is nonpositive and the local field at `i` of the configuration
obtained by giving unit `i` the bit `b` is nonzero with the sign of `b`, then updating unit `i`
gives it the bit `b`. -/
theorem asyncUpdate_apply_self_eq_of_mul_localField_update_pos {i : ι} (hW : W i i ≤ 0)
    {x : ι → Bool} {b : Bool}
    (h : 0 < boolSign b * W.localField θ (Function.update x i b) i) :
    W.asyncUpdate θ i x i = b := by
  rw [asyncUpdate_apply_self_eq_iff]
  refine .inl ?_
  -- Restoring the bit of `x` at `i` changes the aligned field by
  -- `-W i i * (1 - boolSign b * spin x i)`, which is nonnegative.
  rw [localField_update] at h
  have hs : boolSign b * spin x i ≤ 1 :=
    (abs_le.1 (by rw [abs_mul, abs_boolSign, abs_spin, one_mul])).2
  nlinarith [boolSign_mul_self b, mul_nonpos_of_nonpos_of_nonneg hW (sub_nonneg.2 hs)]

/-- **Single-unit retrieval in a Hamming ball.** Let the self-coupling at `i` be nonpositive,
and let the aligned field `spin ξ i * localField W θ y i` at `i` be nonnegative at every
configuration `y` within Hamming distance `d` of `ξ` with `y i = ξ i`, and positive at every
such `y` within distance less than `d`. Then updating unit `i` gives it the value of `ξ` at every
configuration within distance `d` of `ξ`. -/
theorem asyncUpdate_apply_self_eq_of_hammingDist_le {i : ι} (hW : W i i ≤ 0) {ξ x : ι → Bool}
    {d : ℕ} (hnonneg : ∀ y, hammingDist y ξ ≤ d → y i = ξ i → 0 ≤ spin ξ i * W.localField θ y i)
    (hpos : ∀ y, hammingDist y ξ < d → y i = ξ i → 0 < spin ξ i * W.localField θ y i)
    (hx : hammingDist x ξ ≤ d) : W.asyncUpdate θ i x i = ξ i := by
  by_cases hxi : x i = ξ i
  · rw [asyncUpdate_apply_self_eq_iff, ← spin_eq_boolSign]
    rcases (hnonneg x hx hxi).lt_or_eq with h | h
    · exact .inl h
    · refine .inr ⟨(mul_eq_zero.1 h.symm).resolve_left fun h0 ↦ ?_, hxi⟩
      simpa [h0] using spin_mul_spin ξ i
  · -- Correcting unit `i` moves `x` strictly inside the ball.
    have hd := hammingDist_update_add_one hxi
    refine asyncUpdate_apply_self_eq_of_mul_localField_update_pos hW ?_
    rw [← spin_eq_boolSign]
    exact hpos _ (by omega) (Function.update_self i (ξ i) x)

/-- Under the hypotheses of `Matrix.asyncUpdate_apply_self_eq_of_hammingDist_le`, updating unit
`i` does not increase the Hamming distance to `ξ`, so the ball of radius `d` about `ξ` is invariant
under the update. -/
theorem hammingDist_asyncUpdate_le_of_hammingDist_le {i : ι} (hW : W i i ≤ 0) {ξ x : ι → Bool}
    {d : ℕ} (hnonneg : ∀ y, hammingDist y ξ ≤ d → y i = ξ i → 0 ≤ spin ξ i * W.localField θ y i)
    (hpos : ∀ y, hammingDist y ξ < d → y i = ξ i → 0 < spin ξ i * W.localField θ y i)
    (hx : hammingDist x ξ ≤ d) : hammingDist (W.asyncUpdate θ i x) ξ ≤ hammingDist x ξ :=
  hammingDist_asyncUpdate_le_of_apply_self_eq
    (asyncUpdate_apply_self_eq_of_hammingDist_le hW hnonneg hpos hx)

end Matrix
