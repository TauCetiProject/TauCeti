/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Cutoff
public import TauCeti.NumberTheory.ModularForms.ThetaLift.Target.Weight
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylDimension.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Filling.Degree
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Row.Budget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Weight.Bounds

/-!
# Weyl degree bound at the admissible cutoffs

The product of the Weyl degrees of the target rows enters the comparison of the two
Poincaré second moments. The separated cutoffs ensure that even the smaller weight absorbs
the logarithmic error from the shifts; this allows the degree bound with correction `1/x`
to be applied uniformly over all cyclotomic place labels.

The estimate follows `New.Data.log_filling_besselDegree_mem_Icc` in
`New/Spanning/Unfolding/FillingAdmissible.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open Finset Real Set

namespace TauCeti.OneSidedBound.AdmissibleData

/-- The sum of the logarithmic target Weyl degrees, corrected by the factorials of the tail
positions, is bounded in terms of the two base weights of the admissible data. Here `m` is the
chain length, `r` the target rank, and `r - m` the stem length. -/
theorem log_prod_weylDimension_targetWeight_mem_Icc {P : Parameters} {vacuumBound : NNReal} {x : ℕ}
    (D : AdmissibleData P vacuumBound x) :
    let m : ℕ := 2 ^ D.e
    let r : ℕ := 3 ^ D.e'
    let κ := D.cutoffWeight
    log (∏ v, (weylDimension (targetWeight (r - m) m (κ v)) : ℝ)) +
        Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ *
          (∑ j : Fin m, log ((r - m + j.val).factorial : ℝ)) ∈
      Icc (∑ v, (m : ℝ) * ((r - m : ℕ) * log (κ v)))
        (∑ v, (m : ℝ) * (r * (log (κ v) + 1 / x))) := by
  intro m r κ
  have hmr : m ≤ r := D.chainLength_le_rank
  have hx₄₄ := D.pow_x_le_x₁_of_le (by decide : 44 ≤ 10 ^ 6)
  have h₁₄₄ := D.pow_x₁_le_b_of_le (by decide : 44 ≤ 10 ^ 6)
  have hsmall := (OneSidedBound.cutoffWeight_mem_Icc (k := 43) D.x_pos hx₄₄ h₁₄₄).1
  have hdegree := log_prod_weylDimension_targetParameter_mem_Icc univ κ
    (fun v ↦ targetWeight (r - m) m (κ v))
    (fun v _ i ↦ congrFun (rhoShift_targetWeight (r - m) m (κ v)) i)
    D.three_pow_eight_le_cutoff D.chainLength_sq_mem.2
    ((Nat.sub_add_cancel hmr).trans_le D.rank_mem.2)
    (fun v _ ↦ hsmall.trans (D.cutoffWeight_mem_Icc v).1)
  simpa only [card_univ, Nat.sub_add_cancel hmr] using hdegree

end TauCeti.OneSidedBound.AdmissibleData
