/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Basic.ENNReal.Real

/-!
# Extended norms: comparison with the norm, limits and suprema over tails

An extended distance equals an extended norm exactly when the distance equals the norm
(`TauCeti.edist_eq_eNorm_iff_dist_eq_norm`). An estimate of an `L²` norm by integration gives an
inequality `‖x‖ₑ ^ 2 ≤ C * ‖y‖ₑ ^ 2` in `ℝ≥0∞`, which implies the inequality `‖x‖ ≤ √C * ‖y‖`
between real norms (`TauCeti.norm_le_sqrt_mul_of_eNorm_sq_le`). The real supremum of a bounded
family of norms has as its extended norm the supremum of the extended norms
(`TauCeti.eNorm_iSup_norm`), and the extended norm of the truncated norm `min (‖x‖, 1)` is
`min (‖x‖ₑ, 1)` (`TauCeti.eNorm_min_norm_one`).

For `0 ≤ c` and `a ≠ ⊤`, the bound `‖x‖ₑ / ENNReal.ofReal c ≤ a` is equivalent to
`‖x‖ ≤ a.toReal * c` (`TauCeti.enorm_div_ofReal_le_iff`). Dividing all three extended norms
by a common denominator preserves the triangle inequality (`TauCeti.enorm_sub_div_triangle`).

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
open scoped ENNReal NNReal

namespace TauCeti

/-- A bound of a term of a Hölder-type supremum in `ℝ≥0∞`, in terms of real numbers. -/
theorem enorm_div_ofReal_le_iff {E : Type*} [SeminormedAddGroup E] {x : E} {c : ℝ}
    {a : ℝ≥0∞} (hc : 0 ≤ c) (ha : a ≠ ⊤) :
    ‖x‖ₑ / ENNReal.ofReal c ≤ a ↔ ‖x‖ ≤ a.toReal * c := by
  rw [ENNReal.div_le_iff_le_mul (.inr ha) (.inl ENNReal.ofReal_ne_top), ← ofReal_norm,
    ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ha ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

/-- Dividing the extended norms in the triangle inequality by a common denominator. -/
theorem enorm_sub_div_triangle {E : Type*} [SeminormedAddGroup E] (a b c : E) (r : ℝ≥0∞) :
    ‖a - c‖ₑ / r ≤ ‖a - b‖ₑ / r + ‖b - c‖ₑ / r := by
  rw [ENNReal.div_add_div_same]
  exact ENNReal.div_le_div_right (eNorm_sub_le_eNorm_sub_add_eNorm_sub a b c) r

/-- The extended distance between two points is the extended norm of `z` exactly when their distance
is the norm of `z`. -/
theorem edist_eq_eNorm_iff_dist_eq_norm {X G : Type*} [PseudoMetricSpace X] [SeminormedAddGroup G]
    {x y : X} {z : G} : edist x y = ‖z‖ₑ ↔ dist x y = ‖z‖ := by
  rw [edist_dist, ← ofReal_norm, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (norm_nonneg z)]

/-- An inequality between squared extended norms, with a finite constant `C`, gives the inequality
between the norms with the constant `√C`. -/
theorem norm_le_sqrt_mul_of_eNorm_sq_le {E F : Type*} [SeminormedAddGroup E] [SeminormedAddGroup F]
    {x : E} {y : F} {C : ℝ≥0} (h : ‖x‖ₑ ^ 2 ≤ C * ‖y‖ₑ ^ 2) : ‖x‖ ≤ √C * ‖y‖ := by
  have hreal : ‖x‖ ^ 2 ≤ C * ‖y‖ ^ 2 := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (by finiteness) h
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rwa [mul_pow, Real.sq_sqrt C.coe_nonneg]

/-- The extended norm of the real supremum of a bounded family of norms is the supremum of the
extended norms. The index type may be empty, both sides then being `0`. -/
theorem eNorm_iSup_norm {E : Type*} [SeminormedAddGroup E] {κ : Sort*} {u : κ → E}
    (h : BddAbove (Set.range fun k ↦ ‖u k‖)) : ‖⨆ k, ‖u k‖‖ₑ = ⨆ k, ‖u k‖ₑ := by
  rw [Real.eNorm_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _), ENNReal.ofReal_iSup h]
  simp only [ofReal_norm]

/-- The extended norm of the truncated norm `min (‖x‖, 1)` is the truncated extended norm. -/
@[simp]
theorem eNorm_min_norm_one {E : Type*} [SeminormedAddGroup E] (x : E) :
    ‖min ‖x‖ 1‖ₑ = min ‖x‖ₑ 1 := by
  rw [Real.eNorm_of_nonneg (le_min (norm_nonneg _) zero_le_one), ENNReal.ofReal_min,
    ofReal_norm, ENNReal.ofReal_one]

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
