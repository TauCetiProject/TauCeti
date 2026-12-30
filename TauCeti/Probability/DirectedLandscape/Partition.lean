/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.DirectedLandscape.Basic
import TauCeti.Algebra.Order.BigOperators.Fin

/-!
# Finite partitions of the directed landscape

The metric composition law of Dauvergne, Ortmann and Virág, *The directed landscape*,
Definition 10.1, maximizes over a single intermediate position. On the same event of
probability one, every finite time partition admits positions attaining the endpoint
value. The positions may depend on the partition. This does not assert existence of
a continuous geodesic simultaneously realizing all partition sums.
-/

public section

open MeasureTheory

namespace TauCeti

namespace IsDirectedLandscape

/-- Almost surely, simultaneously for all strictly increasing time partitions and endpoint
positions, the landscape value is the maximum partition sum over the intermediate positions. -/
theorem ae_isGreatest_partitionSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : Ω → C(ForwardPair ℝ, ℝ)} (hL : IsDirectedLandscape P L) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (τ : Fin (n + 2) → ℝ), StrictMono τ → ∀ x y : ℝ,
      IsGreatest {a | ∃ p : Fin (n + 2) → ℝ, p 0 = x ∧ p (Fin.last (n + 1)) = y ∧
        ∑ i : Fin (n + 1), forwardExtension (L ω)
          (p i.castSucc, τ i.castSucc) (p i.succ, τ i.succ) = a}
        (forwardExtension (L ω) (x, τ 0) (y, τ (Fin.last (n + 1)))) := by
  filter_upwards [hL.ae_isGreatest, hL.ae_isNegativeDirectedMetric] with ω h hm n τ hτ x y
  constructor
  · refine Fin.exists_sum_eq_of_exists_add_eq ?_ hτ x y
    intro r s t hrs hst a b
    obtain ⟨z, hz⟩ := (h r s t hrs hst a b).1
    refine ⟨z, ?_⟩
    rw [forwardExtension_of_lt _ (show (a, r).2 < (z, s).2 from hrs),
      forwardExtension_of_lt _ (show (z, s).2 < (b, t).2 from hst),
      forwardExtension_of_lt _ (show (a, r).2 < (b, t).2 from hrs.trans hst),
      ← EReal.coe_add]
    simpa only [costSlice_apply] using congrArg (fun v : ℝ ↦ (v : EReal)) hz
  · rintro _ ⟨p, rfl, rfl, rfl⟩
    exact Fin.sum_le_of_reverse_triangle hm.triangle (fun i ↦ (p i, τ i))

end IsDirectedLandscape

end TauCeti
