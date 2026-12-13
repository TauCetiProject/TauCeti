/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Channel.Basic
import Mathlib.Data.Finset.Max

/-!
# Codes for one use of a channel

A code with `M` messages for a channel from `X` to `Y` is an encoder `Fin M → X` and a decoder
`Y → Fin M`, both deterministic. The decoder always returns a message. A code is judged by the
probability that a message is decoded wrongly, for the worst message or on average over equally
likely messages.

## Main definitions

* `TauCeti.ChannelCode M X Y`: a code with `M` messages.
* `TauCeti.ChannelCode.errorProb V c m = ∑ y with c.dec y ≠ m, V (c.enc m) y`: the probability
  that the message `m` is decoded wrongly.
* `TauCeti.ChannelCode.avgErrorProb V c = M⁻¹ * ∑ m, errorProb V c m`: the average error
  probability. For `M = 0` it is the junk value `0`.

## Main statements

* `TauCeti.ChannelCode.errorProb_nonneg`, `TauCeti.ChannelCode.errorProb_le_one`: each error
  probability lies in `[0, 1]`; the same for the average
  (`TauCeti.ChannelCode.avgErrorProb_nonneg`, `TauCeti.ChannelCode.avgErrorProb_le_one`).
* `TauCeti.ChannelCode.avgErrorProb_le_of_forall_errorProb_le`: the average error probability is
  at most every bound on the error probabilities, and
  `TauCeti.ChannelCode.exists_avgErrorProb_le_errorProb`: it is at most the largest error
  probability.
* `TauCeti.ChannelCode.errorProb_eq_zero`: a code with one message has error probability `0`.

## References

* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, prepublication
  version of 16 August 2024, Definitions 17.1 and 17.2.
-/

public section

open Finset

namespace TauCeti

/-- A code with `M` messages for a channel from `X` to `Y`: an encoder sending each message
to a codeword and a decoder sending each output to a message. -/
@[ext]
structure ChannelCode (M : ℕ) (X Y : Type*) where
  /-- The codeword of each message. -/
  enc : Fin M → X
  /-- The message decoded from each output. -/
  dec : Y → Fin M

namespace ChannelCode

variable {M : ℕ} {X Y : Type*} [Fintype Y]

/-- The probability that the message `m` is decoded wrongly: the probability under the row
`V (c.enc m)` of the outputs that `c.dec` does not send to `m`. -/
noncomputable def errorProb (V : X → Y → ℝ) (c : ChannelCode M X Y) (m : Fin M) : ℝ :=
  ∑ y with c.dec y ≠ m, V (c.enc m) y

/-- The error probability, written out. -/
theorem errorProb_def (V : X → Y → ℝ) (c : ChannelCode M X Y) (m : Fin M) :
    errorProb V c m = ∑ y with c.dec y ≠ m, V (c.enc m) y :=
  (rfl)

/-- Error probabilities of a matrix with nonnegative entries are nonnegative. -/
theorem errorProb_nonneg {V : X → Y → ℝ} (hV : ∀ x y, 0 ≤ V x y) (c : ChannelCode M X Y)
    (m : Fin M) : 0 ≤ errorProb V c m :=
  sum_nonneg fun y _ => hV _ y

/-- Error probabilities of a channel are at most `1`. -/
theorem errorProb_le_one {V : X → Y → ℝ} (hV : IsChannel V) (c : ChannelCode M X Y)
    (m : Fin M) : errorProb V c m ≤ 1 := by
  rw [errorProb_def, ← hV.sum_eq_one (c.enc m)]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y _ _ => hV.nonneg _ y

/-- A code with one message makes no error. -/
@[simp]
theorem errorProb_eq_zero (V : X → Y → ℝ) (c : ChannelCode 1 X Y) (m : Fin 1) :
    errorProb V c m = 0 := by
  rw [errorProb_def]
  exact sum_eq_zero fun y hy => absurd (Subsingleton.elim _ _) (mem_filter.1 hy).2

/-- The average error probability `M⁻¹ * ∑ m, errorProb V c m` over equally likely messages. -/
noncomputable def avgErrorProb (V : X → Y → ℝ) (c : ChannelCode M X Y) : ℝ :=
  (M : ℝ)⁻¹ * ∑ m, errorProb V c m

/-- The average error probability, written out. -/
theorem avgErrorProb_def (V : X → Y → ℝ) (c : ChannelCode M X Y) :
    avgErrorProb V c = (M : ℝ)⁻¹ * ∑ m, errorProb V c m :=
  (rfl)

/-- The average error probability for a matrix with nonnegative entries is nonnegative. -/
theorem avgErrorProb_nonneg {V : X → Y → ℝ} (hV : ∀ x y, 0 ≤ V x y) (c : ChannelCode M X Y) :
    0 ≤ avgErrorProb V c :=
  mul_nonneg (inv_nonneg.2 M.cast_nonneg) (sum_nonneg fun m _ => errorProb_nonneg hV c m)

/-- The average error probability is at most every bound on all the error probabilities. -/
theorem avgErrorProb_le_of_forall_errorProb_le {V : X → Y → ℝ} {c : ChannelCode M X Y}
    (hM : M ≠ 0) {e : ℝ} (h : ∀ m, errorProb V c m ≤ e) : avgErrorProb V c ≤ e := by
  rw [avgErrorProb_def, inv_mul_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero hM))]
  calc ∑ m, errorProb V c m ≤ ∑ _m : Fin M, e := sum_le_sum fun m _ => h m
    _ = M * e := by simp

/-- The average error probability of a code for a channel is at most `1`. -/
theorem avgErrorProb_le_one {V : X → Y → ℝ} (hV : IsChannel V) (c : ChannelCode M X Y) :
    avgErrorProb V c ≤ 1 := by
  rcases eq_or_ne M 0 with rfl | hM
  · simp [avgErrorProb_def]
  · exact avgErrorProb_le_of_forall_errorProb_le hM fun m => errorProb_le_one hV c m

/-- For at least one message, the average error probability is at most the largest error
probability. -/
theorem exists_avgErrorProb_le_errorProb (V : X → Y → ℝ) (c : ChannelCode M X Y) (hM : M ≠ 0) :
    ∃ m, avgErrorProb V c ≤ errorProb V c m := by
  obtain ⟨m, -, hm⟩ := exists_max_image univ (errorProb V c)
    (univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hM⟩⟩)
  exact ⟨m, avgErrorProb_le_of_forall_errorProb_le hM fun m' => hm m' (mem_univ _)⟩

end ChannelCode

end TauCeti
