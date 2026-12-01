/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MixingOfOrder
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli

/-!
# Worked examples: mixing of higher order

* **The identity on two equiprobable points** is not mixing of order `1`: the correlation of
  `A = {false}` with itself is `1/2` at every time, not `μ A * μ A = 1/4`. Since order `k`
  implies order `1` for `k ≥ 1` (`TauCeti.IsMixingOfOrder.mono`), it is mixing of no positive
  order.
* **The one-sided fair shift.** For `A_i = {x | x 0 = false}` and gaps that are all positive, the
  correlation `μ.real (⋂ i, shift^[n_i] ⁻¹' A_i)` is exactly `2^(-(k+1))`: the times `n_i` are
  distinct, and the coordinates of a fair Bernoulli path at distinct times are independent fair
  bits.

These are Checks of ClassicalErgodicTheory §1.2.
-/

public section

open MeasureTheory Filter Topology TauCeti TauCeti.Probability
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-- The identity on two equiprobable points is not mixing of order `1`. -/
theorem not_isMixingOfOrder_one_id_fairBit : ¬ IsMixingOfOrder (id : Bool → Bool) fairBit 1 := by
  intro h
  have hA := (isMixingOfOrder_one_iff.1 h).2 (measurableSet_singleton false)
    (measurableSet_singleton false)
  simp only [Function.iterate_id, Set.preimage_id, Set.inter_self, fairBit_real_singleton] at hA
  have := tendsto_nhds_unique tendsto_const_nhds hA
  norm_num at this

/-- The identity on two equiprobable points is mixing of no positive order. -/
theorem not_isMixingOfOrder_id_fairBit {k : ℕ} (hk : 1 ≤ k) :
    ¬ IsMixingOfOrder (id : Bool → Bool) fairBit k :=
  fun h ↦ not_isMixingOfOrder_one_id_fairBit (h.mono hk)

/-- With positive gaps the times `Fin.partialSum g i` are strictly increasing. -/
theorem strictMono_partialSum {k : ℕ} {g : Fin k → ℕ} (hg : ∀ i, 0 < g i) :
    StrictMono (Fin.partialSum g) :=
  Fin.strictMono_iff_lt_succ.2 fun i ↦ by
    rw [Fin.partialSum_succ]
    exact Nat.lt_add_of_pos_right (hg i)

/-- For the one-sided fair shift and `A_i = {x | x 0 = false}`, the correlation at times with
positive gaps is `2^(-(k+1))`. -/
theorem measureReal_iInter_shift_fairBernoulli {k : ℕ} {g : Fin k → ℕ} (hg : ∀ i, 0 < g i) :
    fairBernoulli.real (⋂ i, (shift Bool)^[Fin.partialSum g i] ⁻¹' {x | x 0 = false}) =
      (1 / 2) ^ (k + 1) := by
  classical
  have hset : ⋂ i, (shift Bool)^[Fin.partialSum g i] ⁻¹' {x | x 0 = false} =
      Set.pi (Finset.univ.image (Fin.partialSum g) : Finset ℕ) fun _ ↦ {false} := by
    ext x
    simp
  have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ ↦ fairBit)
    (s := Finset.univ.image (Fin.partialSum g)) (t := fun _ ↦ {false})
    (fun _ _ ↦ measurableSet_singleton false)
  rw [hset, measureReal_def]
  rw [hpi]
  rw [Finset.prod_const, Finset.card_image_of_injective _ (strictMono_partialSum hg).injective,
    Finset.card_univ, Fintype.card_fin, fairBit_singleton]
  simp [ENNReal.toReal_pow, ENNReal.toReal_inv]

end TauCeti.MeasureEntropyExamples
