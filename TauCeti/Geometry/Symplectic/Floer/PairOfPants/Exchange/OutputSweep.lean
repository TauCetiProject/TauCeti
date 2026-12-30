/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Recentring
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.OutputSweep
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Exchange
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# The input exchange along the output sweep of the pair of pants

The exchange `w ↦ 1 - w` of the pair of pants `S = ℂ ∖ {0, 1}` swaps the input ends `0` and `1` and
turns the output end by half a period. The output sweep `TauCeti.Floer.pairOfPantsOutputSweep` is
the cylinder which runs from the two input circles side by side through the core of `S` and along
the output end. This file compares it with its image under the exchange.

The output end is centred at `0`, and its image under the exchange at `1`. For `0 ≤ c ≤ 1` recentre
the output ends by the diffeomorphisms `Φ_c` of `TauCeti.Floer.exchangeMap`, which are the identity
on the core and the translation by `c` far along the output end. Then the cylinders
`(s, t) ↦ 1 - Φ_(1 - c)(w(s, t))` and `(s, t) ↦ Φ_c(w(s, t + 1/2))`, for the output sweep `w`, are
equal at the two ends, for `s ≤ 0` and for `s ≥ 3`, and in between they are joined in `S` by the
straight-line homotopy. So, up to a deformation fixed at the ends, the exchange carries the output
sweep to itself, turned by half a period.

## Main results

* `TauCeti.Floer.pairOfPantsCoreChart_add_half_of_nonpos`: the exchange carries the two input
  circles side by side to themselves, turned by half a period.
* `TauCeti.Floer.const_sub_exchangeMap_pairOfPantsOutputSweep_of_nonpos`,
  `TauCeti.Floer.const_sub_exchangeMap_pairOfPantsOutputSweep_of_three_le`: the two cylinders agree
  at the ends.
* `TauCeti.Floer.segment_const_sub_exchangeMap_pairOfPantsOutputSweep_subset`: the straight-line
  homotopy between them stays in the pair of pants.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the graded commutativity of the pair-of-pants product.
-/

public section

open Set Real TauCeti.ThricePuncturedSphere TauCeti.ThricePuncturedSphere.Puncture

namespace TauCeti.Floer

variable {c s : ℝ}

/-- At `s ≤ 0`, where the core chart runs through the two input circles side by side, the exchange
`w ↦ 1 - w` carries it to itself, turned by half a period. -/
theorem pairOfPantsCoreChart_add_half_of_nonpos (hs : s ≤ 0) (t : ℝ) :
    pairOfPantsCoreChart (s, t + 1 / 2) = (1, 0) - pairOfPantsCoreChart (s, t) := by
  rw [pairOfPantsCoreChart_mk_of_nonpos hs, pairOfPantsCoreChart_mk_of_nonpos hs]
  have h (s : ℝ) {p q : Puncture} (hp : p ≠ inf) (hq : q ≠ inf) :
      endChart p (0, (s, 1).2) = endChart q (0, (s, 0).2) := by
    rw [endChart_mk_zero_zero hq, ← endChart_mk_zero_zero hp, ← endChart_add_one p 0 0, zero_add]
  rw [pairOfPantsCoreChart_mk_zero, pairOfPantsCoreChart_mk_zero,
    loopwiseTrans_apply_add_half (fun s ↦ h s (by decide) (by decide))
      (fun s ↦ h s (by decide) (by decide)), apply_loopwiseTrans (fun w ↦ (1, 0) - w)]
  simp only [Function.comp_def, const_sub_endChart_zero, const_sub_endChart_one]

/-- For `s ≤ 0` the exchange carries the output sweep, read through `Φ_(1 - c)`, to the output
sweep turned by half a period, read through `Φ_c`. -/
theorem const_sub_exchangeMap_pairOfPantsOutputSweep_of_nonpos (hs : s ≤ 0) (t : ℝ) :
    (1, 0) - exchangeMap (1 - c) (pairOfPantsOutputSweep (s, t)) =
      exchangeMap c (pairOfPantsOutputSweep (s, t + 1 / 2)) := by
  have h (t : ℝ) := norm_symm_pairOfPantsOutputSweep_le (by linarith : s ≤ 2) t
  rw [exchangeMap_of_norm_le (by linarith [h t]),
    exchangeMap_of_norm_le (by linarith [h (t + 1 / 2)]),
    pairOfPantsOutputSweep_mk_of_le_one (by linarith),
    pairOfPantsOutputSweep_mk_of_le_one (by linarith), pairOfPantsCoreChart_add_half_of_nonpos hs]

/-- For `s ≥ 3`, far along the output end, the exchange carries the output sweep, read through
`Φ_(1 - c)`, to the output sweep turned by half a period, read through `Φ_c`. -/
theorem const_sub_exchangeMap_pairOfPantsOutputSweep_of_three_le (hs : 3 ≤ s) (t : ℝ) :
    (1, 0) - exchangeMap (1 - c) (pairOfPantsOutputSweep (s, t)) =
      exchangeMap c (pairOfPantsOutputSweep (s, t + 1 / 2)) := by
  rw [pairOfPantsOutputSweep_mk_of_two_lt (by linarith),
    pairOfPantsOutputSweep_mk_of_two_lt (by linarith), exchangeMap_endChart_inf _ (by linarith),
    exchangeMap_endChart_inf _ (by linarith), endChart_inf_add_half]
  ext
  · simp
    ring
  · simp

/-- **The exchange carries the output sweep to itself, turned by half a period, up to a
deformation.** For `0 ≤ c ≤ 1`, the segment from the image under `w ↦ 1 - w` of the point of the
output sweep at `(s, t)`, read through `Φ_(1 - c)`, to the point at `(s, t + 1/2)`, read through
`Φ_c`, lies in the pair of pants. -/
theorem segment_const_sub_exchangeMap_pairOfPantsOutputSweep_subset (hc : c ∈ Icc 0 1) (s t : ℝ) :
    segment ℝ ((1, 0) - exchangeMap (1 - c) (pairOfPantsOutputSweep (s, t)))
        (exchangeMap c (pairOfPantsOutputSweep (s, t + 1 / 2))) ⊆ thricePuncturedSphereReal := by
  rcases le_or_gt s 2 with hs | hs
  · -- On the core and the output cylinder the maps `Φ_c` are the identity.
    have h (t : ℝ) := norm_symm_pairOfPantsOutputSweep_le hs t
    rw [exchangeMap_of_norm_le (by linarith [h t]),
      exchangeMap_of_norm_le (by linarith [h (t + 1 / 2)])]
    rcases le_or_gt s 1 with hs₁ | hs₁
    · rw [pairOfPantsOutputSweep_mk_of_le_one hs₁, pairOfPantsOutputSweep_mk_of_le_one hs₁]
      exact segment_const_sub_pairOfPantsCoreChart_subset s t
    · rw [pairOfPantsOutputSweep_mk_of_mem_Ioc ⟨hs₁, hs⟩,
        pairOfPantsOutputSweep_mk_of_mem_Ioc ⟨hs₁, hs⟩]
      exact segment_const_sub_pairOfPantsOutputCylinder_subset
        ⟨by linarith, by linarith⟩ t
  · rw [pairOfPantsOutputSweep_mk_of_two_lt hs, pairOfPantsOutputSweep_mk_of_two_lt hs,
      endChart_inf_add_half]
    refine segment_const_sub_exchangeMap_subset hc ?_
    have h := two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf (ζ := (s - 2, -t))
      (by simp only; linarith)
    rwa [positiveEndChart_inf, neg_neg, neg_sub] at h

end TauCeti.Floer
