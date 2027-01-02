/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.Combinatorics.Optimization.Hopfield.Asynchronous
public import TauCeti.Combinatorics.Optimization.Hopfield.Hebb
public import TauCeti.Combinatorics.Optimization.Hopfield.Synchronous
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
both hypotheses when `p (2d + 1) ≤ n`. Thus a synchronous update retrieves the pattern
(`TauCeti.syncUpdate_hebb`), and every unit visited by an asynchronous schedule already holds
its target bit (`TauCeti.asyncTraj_hebb_apply`).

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

namespace TauCeti

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {ξ : κ → ι → Bool} {ν : κ} {x : ι → Bool}

/-- A synchronous Hebbian update retrieves the stored pattern `ξ ν` if it is orthogonal to
the other patterns and the initial distance `d` satisfies `p (2d + 1) ≤ n`. The weak inequality
allows a zero field at a unit that already agrees with the pattern. -/
theorem syncUpdate_hebb (hξ : ∀ ⦃μ⦄, μ ≠ ν → spin (ξ μ) ⬝ᵥ spin (ξ ν) = 0)
    (hx : Fintype.card κ * (2 * hammingDist x (ξ ν) + 1) ≤ Fintype.card ι) :
    (hebb ξ).syncUpdate 0 x = ξ ν := by
  funext i
  rw [← asyncUpdate_apply_self_eq_syncUpdate]
  refine asyncUpdate_apply_self_eq_of_hammingDist_le (hebb_apply_self ξ i).le ?_ ?_ le_rfl
  · intro y hy _
    apply le_trans _ (le_spin_mul_localField_hebb ξ ν hξ y i)
    apply sub_nonneg.mpr
    exact_mod_cast (Nat.mul_le_mul_left (Fintype.card κ)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hy) 1)).trans hx
  · intro y hy _
    apply lt_of_lt_of_le _ (le_spin_mul_localField_hebb ξ ν hξ y i)
    apply sub_pos.mpr
    have hp : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨ν⟩
    exact_mod_cast (Nat.mul_lt_mul_of_pos_left
      (show 2 * hammingDist y (ξ ν) + 1 < 2 * hammingDist x (ξ ν) + 1 by omega) hp).trans_le hx

/-- For an arbitrary asynchronous schedule, each visited unit holds the bit of the stored
pattern after its first update and at every later time, under the same distance condition
as for synchronous retrieval. -/
theorem asyncTraj_hebb_apply (hξ : ∀ ⦃μ⦄, μ ≠ ν → spin (ξ μ) ⬝ᵥ spin (ξ ν) = 0)
    (hx : Fintype.card κ * (2 * hammingDist x (ξ ν) + 1) ≤ Fintype.card ι)
    (u : ℕ → ι) {t : ℕ} {i : ι} (hi : ∃ s < t, u s = i) :
    (hebb ξ).asyncTraj 0 u x t i = ξ ν i := by
  have inv (k : ℕ) :
      hammingDist ((hebb ξ).asyncTraj 0 u x k) (ξ ν) ≤ hammingDist x (ξ ν) ∧
      ∀ j, (∃ s < k, u s = j) → (hebb ξ).asyncTraj 0 u x k j = ξ ν j := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep : (hebb ξ).asyncUpdate 0 (u k) ((hebb ξ).asyncTraj 0 u x k) (u k) =
          ξ ν (u k) := by
        rw [asyncUpdate_apply_self_eq_syncUpdate, syncUpdate_hebb hξ]
        exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ ih.1) _)).trans hx
      rw [asyncTraj_succ]
      refine ⟨(hammingDist_asyncUpdate_le_of_apply_self_eq hstep).trans ih.1, ?_⟩
      rintro j ⟨s, hs, rfl⟩
      by_cases h : u s = u k
      · rw [h]
        exact hstep
      rw [asyncUpdate_apply_of_ne _ _ h]
      exact ih.2 _ ⟨s, lt_of_le_of_ne (Nat.le_of_lt_succ hs) (mt (congrArg u) h), rfl⟩
  exact (inv t).2 i hi

end TauCeti
