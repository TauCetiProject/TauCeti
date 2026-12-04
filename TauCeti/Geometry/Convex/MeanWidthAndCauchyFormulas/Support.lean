/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Convex.SupportFunction
import Mathlib.Algebra.Order.Group.Pointwise.CompleteLattice

/-!
# Real support functions

We specialize `TauCeti.supportFunction` to the real inner product pairing.
`Set.realSupportFunction_spec` identifies the attained maximum on a nonempty compact set.
We give pointwise set operation formulas and the Lipschitz bound
`Set.abs_realSupportFunction_sub_le_of_subset_closedBall`.

See R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, §1.7.
-/

public section

open scoped Pointwise RealInnerProductSpace

namespace Set

open TauCeti (supportFunction supportFunction_empty supportFunction_le_iff supportFunction_ne_bot)

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- The real support function is the `EReal.toReal` of the extended-real support function for
the inner product pairing. It is zero where the extended-real value is infinite. -/
noncomputable def realSupportFunction (K : Set E) (u : E) : ℝ :=
  (supportFunction (innerₗ E) K u).toReal

/-- Evaluate `realSupportFunction` by taking the real value of the inner-product support
function. -/
@[simp] theorem realSupportFunction_apply (K : Set E) (u : E) :
    realSupportFunction K u = (supportFunction (innerₗ E) K u).toReal := by
  rw [realSupportFunction]

/-- The real support function is the real supremum of the inner product values in direction
`u`. Both sides are zero for an empty or unbounded-above image. -/
theorem realSupportFunction_eq_sSup (K : Set E) (u : E) :
    realSupportFunction K u = sSup ((fun x ↦ ⟪x, u⟫) '' K) := by
  obtain rfl | hK := K.eq_empty_or_nonempty
  · simp only [realSupportFunction_apply, supportFunction_empty, EReal.toReal_bot, image_empty,
      Real.sSup_empty]
  have hle (a : ℝ) : supportFunction (innerₗ E) K u ≤ (a : EReal) ↔
      a ∈ upperBounds ((fun x ↦ ⟪x, u⟫) '' K) := by
    simp only [supportFunction_le_iff, innerₗ_apply_apply, EReal.coe_le_coe_iff,
      mem_upperBounds, forall_mem_image]
  by_cases hb : BddAbove ((fun x ↦ ⟪x, u⟫) '' K)
  · have hlub : IsLUB ((fun x ↦ ⟪x, u⟫) '' K) (sSup ((fun x ↦ ⟪x, u⟫) '' K)) :=
      isLUB_csSup (hK.image _) hb
    have hσ : supportFunction (innerₗ E) K u ≤ (sSup ((fun x ↦ ⟪x, u⟫) '' K) : ℝ) :=
      (hle _).2 hlub.1
    have hcoe : (realSupportFunction K u : EReal) = supportFunction (innerₗ E) K u :=
      EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hσ)
        (supportFunction_ne_bot _ hK _)
    apply le_antisymm
    · exact EReal.coe_le_coe_iff.mp (hcoe ▸ hσ)
    · exact hlub.2 ((hle _).1 hcoe.ge)
  · have htop : supportFunction (innerₗ E) K u = ⊤ := by
      by_contra hne
      obtain ⟨a, ha, _⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne)
      exact hb ⟨a, (hle a).1 ha.le⟩
    simp only [realSupportFunction_apply, htop, EReal.toReal_top, Real.sSup_of_not_bddAbove hb]

/-- The real support function of a nonempty compact set attains the greatest inner product
value in each direction. -/
theorem realSupportFunction_spec (hK : IsCompact K) (hne : K.Nonempty) (u : E) :
    IsGreatest ((fun x ↦ ⟪x, u⟫) '' K) (realSupportFunction K u) := by
  rw [realSupportFunction_eq_sSup]
  have hcont : Continuous (fun x : E ↦ ⟪x, u⟫) := by fun_prop
  exact (hK.image hcont).isGreatest_sSup (hne.image _)

/-- The real support function is additive under Minkowski addition of nonempty sets whose
inner product values in the given direction are bounded above, in particular for nonempty
compact sets. -/
theorem realSupportFunction_add_of_bddAbove {L : Set E} (hK : K.Nonempty) (hL : L.Nonempty)
    (u : E)
    (hKu : BddAbove ((fun x ↦ ⟪x, u⟫) '' K))
    (hLu : BddAbove ((fun x ↦ ⟪x, u⟫) '' L)) :
    realSupportFunction (K + L) u = realSupportFunction K u + realSupportFunction L u := by
  have himage : (fun x ↦ ⟪x, u⟫) '' (K + L) =
      (fun x ↦ ⟪x, u⟫) '' K + (fun x ↦ ⟪x, u⟫) '' L := by
    have hmap : (⇑((innerₗ E).flip u) : E → ℝ) = fun x ↦ ⟪x, u⟫ := by
      funext x
      rw [LinearMap.flip_apply, innerₗ_apply_apply]
    rw [← hmap]
    exact Set.image_add ((innerₗ E).flip u)
  simp only [realSupportFunction_eq_sSup, himage,
    csSup_add (hK.image _) hKu (hL.image _) hLu]

/-- Scaling a set by a nonnegative real scales its real support function by the same factor. -/
theorem realSupportFunction_smul (K : Set E) (u : E) {c : ℝ} (hc : 0 ≤ c) :
    realSupportFunction (c • K) u = c * realSupportFunction K u := by
  simp only [realSupportFunction_eq_sSup,
    Set.image_smul_comm (fun x : E ↦ ⟪x, u⟫) c K
      (fun x ↦ real_inner_smul_left x u c),
    Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- Negating the set reverses the direction in its real support function. -/
theorem realSupportFunction_neg (K : Set E) (u : E) :
    realSupportFunction (-K) u = realSupportFunction K (-u) := by
  simp only [realSupportFunction_eq_sSup, ← Set.image_neg_eq_neg (s := K), image_image,
    inner_neg_left, inner_neg_right]

/-- A set contained in the closed ball of nonnegative radius `R` about zero has a real
support function with Lipschitz bound `R`. This includes the empty set, whose support
function is zero. -/
theorem abs_realSupportFunction_sub_le_of_subset_closedBall {R : ℝ}
    (hK : K ⊆ Metric.closedBall (0 : E) R) (hR : 0 ≤ R) (u v : E) :
    |realSupportFunction K u - realSupportFunction K v| ≤ R * ‖u - v‖ := by
  obtain rfl | hne := K.eq_empty_or_nonempty
  · simpa only [realSupportFunction_eq_sSup, image_empty, Real.sSup_empty, sub_self, abs_zero]
      using mul_nonneg hR (norm_nonneg (u - v))
  have hnorm {x : E} (hx : x ∈ K) : ‖x‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hK hx)
  have hinner {x : E} (hx : x ∈ K) (w : E) : ⟪x, w⟫ ≤ R * ‖w‖ :=
    (real_inner_le_norm x w).trans (mul_le_mul_of_nonneg_right (hnorm hx) (norm_nonneg w))
  have hb (w : E) : BddAbove ((fun x ↦ ⟪x, w⟫) '' K) :=
    ⟨R * ‖w‖, forall_mem_image.mpr fun _ hx ↦ hinner hx w⟩
  have hsub (a b : E) : realSupportFunction K a - realSupportFunction K b ≤ R * ‖a - b‖ := by
    simp only [realSupportFunction_eq_sSup]
    apply sub_le_iff_le_add.mpr
    apply csSup_le (hne.image _)
    rintro _ ⟨x, hx, rfl⟩
    have hle : ⟪x, b⟫ ≤ sSup ((fun y ↦ ⟪y, b⟫) '' K) :=
      le_csSup (hb b) (mem_image_of_mem _ hx)
    have hdiff : ⟪x, a⟫ - ⟪x, b⟫ ≤ R * ‖a - b‖ := by
      rw [← inner_sub_right]
      exact hinner hx (a - b)
    linarith
  exact abs_sub_le_iff.mpr ⟨hsub u v, norm_sub_rev v u ▸ hsub v u⟩

end Set
