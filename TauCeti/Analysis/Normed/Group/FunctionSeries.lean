/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Uniform convergence of sequences of functions with summable increments

Mathlib's `tendstoUniformlyOn_tsum_nat_eventually` is the Weierstrass M-test for the partial sums
of a series of functions. `TauCeti.tendstoUniformlyOn_limUnder_of_summable` is its form for a
sequence of functions whose increments are bounded by a summable sequence: the sequence converges
uniformly to its pointwise limit.
-/

public section

open Filter
open scoped Topology Uniformity

namespace TauCeti

/-- A sequence of functions with values in a complete normed group, whose increments are eventually
bounded on a set `s` by a summable sequence, converges uniformly on `s` to its pointwise limit. -/
theorem tendstoUniformlyOn_limUnder_of_summable {α E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : ℕ → α → E} {u : ℕ → ℝ} {s : Set α} (hu : Summable u)
    (hf : ∀ᶠ n in atTop, ∀ x ∈ s, ‖f (n + 1) x - f n x‖ ≤ u n) :
    TendstoUniformlyOn f (fun x ↦ limUnder atTop fun n ↦ f n x) atTop s := by
  have hconst : TendstoUniformlyOn (fun (_ : ℕ) x ↦ f 0 x) (f 0) atTop s :=
    fun V hV ↦ Eventually.of_forall fun _ _ _ ↦ refl_mem_uniformity hV
  have h : TendstoUniformlyOn f (fun x ↦ (∑' n, (f (n + 1) x - f n x)) + f 0 x) atTop s := by
    have htel (n : ℕ) (x : α) :
        ∑ i ∈ Finset.range n, (f (i + 1) x - f i x) = f n x - f 0 x :=
      Finset.sum_range_sub (fun i ↦ f i x) n
    simpa only [Pi.add_def, htel, sub_add_cancel] using
      (tendstoUniformlyOn_tsum_nat_eventually hu hf).add hconst
  exact h.congr_right fun x hx ↦ (h.tendsto_at hx).limUnder_eq.symm

end TauCeti
