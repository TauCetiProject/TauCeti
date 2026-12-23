/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Approximation.GelfandWidth.Operator
public import TauCeti.Analysis.Normed.Lp.PiLp.L1.Ball

/-!
# Widths of the ℓ¹ ball in ℓᵖ

The Gelfand width of the ℓ¹ unit ball in ℓᵖ equals the Gelfand number of the coordinate
identity from ℓ¹ to ℓᵖ. In particular the width in ℓ¹ stays at one until the number of
measurements reaches the dimension. The compressive width in any ℓᵖ lies between the
Gelfand width and twice that width.

See Foucart and Rauhut, *A Mathematical Introduction to Compressive Sensing*, Chapter 10,
especially Theorem 10.4 and Corollary 10.6.
-/

public section

open scoped ENNReal Pointwise
open Metric TauCeti

namespace PiLp

variable (p : ℝ≥0∞) (ι : Type*) [Fintype ι] [Fact (1 ≤ p)]

/-- The Gelfand width of the ℓ¹ ball in ℓᵖ is the Gelfand number of the inclusion. -/
theorem gelfandWidth_l1Ball_eq_gelfandNumber (m : ℕ) :
    gelfandWidth (l1Ball p ι) m =
      ((continuousLinearEquiv 1 ℝ (fun _ : ι ↦ ℝ)).trans
        (continuousLinearEquiv p ℝ (fun _ : ι ↦ ℝ)).symm).toContinuousLinearMap.gelfandNumber
          m := by
  let e := (continuousLinearEquiv 1 ℝ (fun _ : ι ↦ ℝ)).trans
    (continuousLinearEquiv p ℝ (fun _ : ι ↦ ℝ)).symm
  rw [← ContinuousLinearMap.gelfandWidth_image_closedBall e.toContinuousLinearMap e.injective]
  congr 1
  ext x
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.image_eq_preimage_symm,
    ← l1Ball_one ι]
  simp [e]

/-- Every Gelfand width is at most one, even for an empty coordinate type. -/
theorem gelfandWidth_l1Ball_le_one (m : ℕ) : gelfandWidth (l1Ball p ι) m ≤ 1 := by
  refine (gelfandWidth_anti _ (Nat.zero_le m)).trans ?_
  rw [gelfandWidth_zero]
  exact iSup₂_le fun x hx ↦ by
    simpa using ENNReal.ofReal_le_ofReal (norm_le_one_of_mem_l1Ball hx)

/-- In positive dimension the zeroth Gelfand width of the ℓ¹ ball is one. -/
@[simp↓]
theorem gelfandWidth_l1Ball_zero [Nonempty ι] : gelfandWidth (l1Ball p ι) 0 = 1 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine (gelfandWidth_l1Ball_le_one p ι 0).antisymm ?_
  rw [gelfandWidth_zero]
  refine le_iSup₂_of_le (single p i (1 : ℝ)) (by simp [single_apply, apply_ite abs]) ?_
  simp [eNorm_eq_nnNorm]

/-- In the ℓ¹ norm every width below the dimension is one. -/
theorem gelfandWidth_l1Ball_one_eq_one_of_lt_card {m : ℕ} (hm : m < Fintype.card ι) :
    gelfandWidth (l1Ball 1 ι) m = 1 := by
  rw [gelfandWidth_l1Ball_eq_gelfandNumber]
  have hr : (m : Cardinal) < Module.rank ℝ (PiLp 1 fun _ : ι ↦ ℝ) := by
    rw [(WithLp.linearEquiv 1 ℝ (ι → ℝ)).rank_eq, rank_fun']
    exact_mod_cast hm
  simpa using congrArg (fun r : NNReal ↦ (r : ℝ≥0∞)) (ContinuousLinearMap.gelfandNumber_id hr)

/-- Once all coordinates can be measured, the Gelfand width vanishes. -/
theorem gelfandWidth_l1Ball_eq_zero {m : ℕ} (hm : Fintype.card ι ≤ m) :
    gelfandWidth (l1Ball p ι) m = 0 := by
  apply gelfandWidth_eq_zero_of_rank_le
  rw [(WithLp.linearEquiv p ℝ (ι → ℝ)).rank_eq, rank_fun']
  exact_mod_cast hm

/-- The compressive width of the ℓ¹ ball is at least its Gelfand width. -/
theorem gelfandWidth_l1Ball_le_compressiveWidth (m : ℕ) :
    gelfandWidth (l1Ball p ι) m ≤ compressiveWidth (l1Ball p ι) m :=
  gelfandWidth_le_compressiveWidth (fun x ↦ (neg_mem_l1Ball x).mpr) m

/-- Recovery on the ℓ¹ ball costs at most twice its Gelfand width. -/
theorem compressiveWidth_l1Ball_le_two_mul_gelfandWidth (m : ℕ) :
    compressiveWidth (l1Ball p ι) m ≤ 2 * gelfandWidth (l1Ball p ι) m := by
  have hadd (x) (hx : x ∈ l1Ball p ι) (y) (hy : y ∈ l1Ball p ι) :
      x + y ∈ (2 : ℝ) • l1Ball p ι := by
    rw [← l1Ball_add_self]
    exact Set.add_mem_add hx hy
  simpa using compressiveWidth_le_mul_gelfandWidth (K := l1Ball p ι)
    (fun x ↦ (neg_mem_l1Ball x).mpr) 2 (by simpa using hadd) m

end PiLp
