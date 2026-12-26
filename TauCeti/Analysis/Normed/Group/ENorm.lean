/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Extended norms: limits and suprema over tails

In a seminormed additive commutative group the extended norm satisfies `‖u‖ₑ ≤ ‖v‖ₑ + ‖u - v‖ₑ`
(`TauCeti.eNorm_le_eNorm_add_eNorm_sub'`), the extended-norm form of Mathlib's
`norm_le_norm_add_norm_sub'`. For families `u v : ι → E` the suprema of the extended norms satisfy
the same triangle inequalities (`TauCeti.iSup_eNorm_sub_le`,
`TauCeti.iSup_eNorm_le_iSup_eNorm_add_iSup_eNorm_sub` and its primed form). Hence the suprema of the
extended norms of `u i` tend to that of `v` when the suprema of the extended norms of `u i - v` tend
to zero (`TauCeti.tendsto_iSup_eNorm_of_tendsto_iSup_eNorm_sub`). The extended norm of a limit is at
most the supremum of the extended norms of the terms (`TauCeti.eNorm_le_iSup_eNorm_of_tendsto`).
For a sequence, the increase of the running maximum of the extended norms after a time `j` is at
most the running maximum of the sequence restarted at `j` from any value of no larger norm
(`TauCeti.biSup_eNorm_tsub_biSup_eNorm_le`).

For a family `g` indexed by an order, the suprema of extended norms over tails control
convergence at the two ends. If `g j → y` as `j → -∞`, then `⨆ j ≤ a, ‖g j - y‖ₑ → 0` as
`a → -∞` (`TauCeti.tendsto_iSup_eNorm_sub_const_atBot`). If `g` converges as `j → ∞`, its
oscillation `⨆ j ≥ b, ‖g j - g b‖ₑ` after time `b` tends to zero as `b → ∞`
(`TauCeti.tendsto_iSup_eNorm_sub_atTop`).
-/

public section

open Filter Topology
open scoped ENNReal

namespace TauCeti

variable {E ι : Type*} [SeminormedAddCommGroup E]

/-- The extended norm of `u` is at most that of `v` plus that of `u - v`. -/
theorem eNorm_le_eNorm_add_eNorm_sub' (u v : E) : ‖u‖ₑ ≤ ‖v‖ₑ + ‖u - v‖ₑ := by
  simpa using eNorm_add_le v (u - v)

/-- The increase of the running maximum of `‖u‖ₑ` from the indices below `j` to those below
`n + 1` is at most the running maximum of the sequence restarted at time `j` from a value `c`
whose extended norm does not exceed the earlier maximum. -/
theorem biSup_eNorm_tsub_biSup_eNorm_le (u : ℕ → E) {j n : ℕ} {c : E}
    (hc : ‖c‖ₑ ≤ ⨆ i < j, ‖u i‖ₑ) :
    (⨆ i < n + 1, ‖u i‖ₑ) - ⨆ i < j, ‖u i‖ₑ ≤ ⨆ t ≤ n - j, ‖u (j + t) - c‖ₑ := by
  rw [tsub_le_iff_right]
  refine iSup₂_le fun i hi ↦ ?_
  rcases lt_or_ge i j with hij | hji
  · exact le_add_left (le_iSup₂_of_le i hij le_rfl)
  · calc ‖u i‖ₑ ≤ ‖c‖ₑ + ‖u i - c‖ₑ := eNorm_le_eNorm_add_eNorm_sub' (u i) c
      _ ≤ _ := by
          rw [add_comm]
          gcongr
          exact le_iSup₂_of_le (i - j) (by omega) (by rw [Nat.add_sub_cancel' hji])

/-- The supremum of the extended norms of `u - v` is at most the sum of the suprema of the extended
norms of `u` and of `v`. -/
theorem iSup_eNorm_sub_le (u v : ι → E) :
    ⨆ n, ‖u n - v n‖ₑ ≤ (⨆ n, ‖u n‖ₑ) + ⨆ n, ‖v n‖ₑ :=
  iSup_le fun n ↦ eNorm_sub_le.trans (add_le_add (le_iSup (fun k ↦ ‖u k‖ₑ) n)
    (le_iSup (fun k ↦ ‖v k‖ₑ) n))

/-- The supremum of the extended norms of `u` is at most that of `v` plus the supremum of the
extended norms of `u - v`. -/
theorem iSup_eNorm_le_iSup_eNorm_add_iSup_eNorm_sub' (u v : ι → E) :
    ⨆ n, ‖u n‖ₑ ≤ (⨆ n, ‖v n‖ₑ) + ⨆ n, ‖u n - v n‖ₑ :=
  iSup_le fun n ↦ (eNorm_le_eNorm_add_eNorm_sub' (u n) (v n)).trans
    (add_le_add (le_iSup (fun k ↦ ‖v k‖ₑ) n) (le_iSup (fun k ↦ ‖u k - v k‖ₑ) n))

/-- The supremum of the extended norms of `v` is at most that of `u` plus the supremum of the
extended norms of `u - v`. -/
theorem iSup_eNorm_le_iSup_eNorm_add_iSup_eNorm_sub (u v : ι → E) :
    ⨆ n, ‖v n‖ₑ ≤ (⨆ n, ‖u n‖ₑ) + ⨆ n, ‖u n - v n‖ₑ := by
  simpa only [← eNorm_neg (u _ - v _), neg_sub] using
    iSup_eNorm_le_iSup_eNorm_add_iSup_eNorm_sub' v u

/-- If the supremum of the extended norms of `u i - v` tends to zero, then the supremum of the
extended norms of `u i` tends to that of `v`. -/
theorem tendsto_iSup_eNorm_of_tendsto_iSup_eNorm_sub {κ : Type*} {l : Filter κ} {u : κ → ι → E}
    {v : ι → E} (h : Tendsto (fun i ↦ ⨆ n, ‖u i n - v n‖ₑ) l (𝓝 0)) :
    Tendsto (fun i ↦ ⨆ n, ‖u i n‖ₑ) l (𝓝 (⨆ n, ‖v n‖ₑ)) :=
  -- The two suprema differ by at most the supremum of the extended norms of the difference.
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using ENNReal.Tendsto.sub tendsto_const_nhds h (.inr ENNReal.zero_ne_top))
    (by simpa using tendsto_const_nhds.add h)
    (fun i ↦ tsub_le_iff_right.2 (iSup_eNorm_le_iSup_eNorm_add_iSup_eNorm_sub (u i) v))
    fun i ↦ iSup_eNorm_le_iSup_eNorm_add_iSup_eNorm_sub' (u i) v

/-- The extended norm of a limit is at most the supremum of the extended norms of the terms. -/
theorem eNorm_le_iSup_eNorm_of_tendsto {l : Filter ι} [l.NeBot] {g : ι → E} {y : E}
    (hg : Tendsto g l (𝓝 y)) : ‖y‖ₑ ≤ ⨆ n, ‖g n‖ₑ :=
  le_of_tendsto' hg.eNorm fun n ↦ le_iSup (fun k ↦ ‖g k‖ₑ) n

/-- If `g j → y` as `j → -∞`, the distance of `g` from `y` up to time `a` tends to zero as
`a → -∞`. -/
theorem tendsto_iSup_eNorm_sub_const_atBot [Preorder ι] {g : ι → E} {y : E}
    (hg : Tendsto g atBot (𝓝 y)) :
    Tendsto (fun a ↦ ⨆ (j) (_ : j ≤ a), ‖g j - y‖ₑ) atBot (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have h0 : Tendsto (fun j ↦ ‖g j - y‖ₑ) atBot (𝓝 0) := by
    simpa using (hg.sub_const y).eNorm
  exact (eventually_forall_le_atBot.2 (ENNReal.tendsto_nhds_zero.1 h0 ε hε)).mono
    fun _ ha ↦ iSup₂_le ha

/-- If `g` converges as `j → ∞`, its oscillation `⨆ j ≥ b, ‖g j - g b‖ₑ` after time `b` tends to
zero as `b → ∞`. -/
theorem tendsto_iSup_eNorm_sub_atTop [Preorder ι] {g : ι → E} {y : E}
    (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun b ↦ ⨆ (j) (_ : b ≤ j), ‖g j - g b‖ₑ) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have h0 : Tendsto (fun j ↦ ‖g j - y‖ₑ) atTop (𝓝 0) := by
    simpa using (hg.sub_const y).eNorm
  refine (eventually_forall_ge_atTop.2 (ENNReal.tendsto_nhds_zero.1 h0 (ε / 2)
    (ENNReal.half_pos hε.ne'))).mono fun b hN ↦ iSup₂_le fun j hj ↦ ?_
  calc ‖g j - g b‖ₑ = ‖(g j - y) - (g b - y)‖ₑ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖g j - y‖ₑ + ‖g b - y‖ₑ := eNorm_sub_le
    _ ≤ ε / 2 + ε / 2 := add_le_add (hN j hj) (hN b le_rfl)
    _ = ε := ENNReal.add_halves ε

end TauCeti
