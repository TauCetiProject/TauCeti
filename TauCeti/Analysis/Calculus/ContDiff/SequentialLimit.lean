/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smooth limits of sequences of functions of growing regularity

Let `f n` be a sequence of functions, the `n`-th of class `C^n`, such that the derivatives of order
less than `n` of `f (n + 1) - f n` are bounded by the `n`-th term of a summable sequence. Then `f n`
converges pointwise to a smooth function. No `f n` needs to be smooth.

## Main results

* `TauCeti.exists_contDiff_tendsto_of_norm_iteratedFDeriv_sub_le`: the statement for functions
  between normed spaces.
* `TauCeti.exists_contDiff_tendsto_of_norm_iteratedDeriv_sub_le`: the statement for functions of one
  variable.
-/

public section

open Filter Topology
open scoped ContDiff

namespace TauCeti

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [CompleteSpace F] {u : ℕ → ℝ}

/-- If `f n` is `C^n` and the derivatives of `f (n + 1) - f n` of order less than `n` are bounded by
`u n` for a summable sequence `u`, then `f` converges pointwise to a smooth function. -/
theorem exists_contDiff_tendsto_of_norm_iteratedFDeriv_sub_le (hu : Summable u) {f : ℕ → E → F}
    (hf : ∀ n : ℕ, ContDiff 𝕜 n (f n))
    (hd : ∀ n, ∀ m < n, ∀ x, ‖iteratedFDeriv 𝕜 m (fun y ↦ f (n + 1) y - f n y) x‖ ≤ u n) :
    ∃ g : E → F, ContDiff 𝕜 ∞ g ∧ ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  let S (N : ℕ) (x : E) : F := ∑' i, (f (N + i + 1) x - f (N + i) x)
  have hu' (N : ℕ) : Summable fun n ↦ u (N + n) := hu.comp_injective (add_right_injective N)
  have hlim (N : ℕ) (x : E) : Tendsto (fun n ↦ f n x) atTop (𝓝 (f (N + 1) x + S (N + 1) x)) := by
    have hs : Summable fun i ↦ f (N + 1 + i + 1) x - f (N + 1 + i) x :=
      (hu' (N + 1)).of_norm_bounded fun i ↦ by
        simpa only [norm_iteratedFDeriv_zero] using hd (N + 1 + i) 0 (by omega) x
    refine (tendsto_add_atTop_iff_nat (N + 1)).1
      ((hs.hasSum.tendsto_sum_nat.const_add (f (N + 1) x)).congr fun n ↦ ?_)
    have h := Finset.sum_range_sub (fun i ↦ f (N + 1 + i) x) n
    simp only [← add_assoc] at h
    rw [h, add_zero, add_sub_cancel, add_comm (N + 1) n]
  refine ⟨fun x ↦ f 1 x + S 1 x, contDiff_infty.2 fun M ↦ ?_, hlim 0⟩
  -- The limit is also the sum of the tail from `M + 1` on, all of whose terms are `C^M`.
  rw [show (fun x ↦ f 1 x + S 1 x) = fun x ↦ f (M + 1) x + S (M + 1) x from
    funext fun x ↦ tendsto_nhds_unique (hlim 0 x) (hlim M x)]
  have hle {i : ℕ} (h : M ≤ i) : ContDiff 𝕜 M (f i) := (hf i).of_le (by exact_mod_cast h)
  refine (hle (Nat.le_succ M)).add ?_
  exact contDiff_tsum (N := (M : ℕ∞)) (v := fun _ i ↦ u (M + 1 + i))
    (fun i ↦ (hle (by omega)).sub (hle (by omega))) (fun _ _ ↦ hu' (M + 1)) fun k i x hk ↦
      hd (M + 1 + i) k (by have : k ≤ M := by exact_mod_cast hk
                           omega) x

/-- If `f n` is a `C^n` function of one variable and the derivatives of order less than `n` of
`f (n + 1)` and `f n` differ by at most `u n` for a summable sequence `u`, then `f` converges
pointwise to a smooth function. -/
theorem exists_contDiff_tendsto_of_norm_iteratedDeriv_sub_le (hu : Summable u) {f : ℕ → 𝕜 → F}
    (hf : ∀ n : ℕ, ContDiff 𝕜 n (f n))
    (hd : ∀ n, ∀ m < n, ∀ x, ‖iteratedDeriv m (f (n + 1)) x - iteratedDeriv m (f n) x‖ ≤ u n) :
    ∃ g : 𝕜 → F, ContDiff 𝕜 ∞ g ∧ ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  refine exists_contDiff_tendsto_of_norm_iteratedFDeriv_sub_le hu hf fun n m hm x ↦ ?_
  have h {i : ℕ} (hi : m ≤ i) : ContDiffAt 𝕜 m (f i) x :=
    ((hf i).of_le (by exact_mod_cast hi)).contDiffAt
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (congrArg norm (iteratedDeriv_sub (h (by omega)) (h hm.le))).trans_le (hd n m hm x)

end TauCeti
