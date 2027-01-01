/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Propagation of operators on `lp` sums

The propagation of an operator is the supremum of the distances across which it has a
nonzero matrix block. The support criterion below passes from one-coordinate inputs to
arbitrary vectors at finite exponent by summing their coordinate expansions. It gives
subadditivity under composition without any local finiteness hypothesis on the index space.

For scalar operators, it suffices to test the unit coordinate vectors at any exponent.

## References

* J. Špakula and R. Willett, *On rigidity of Roe algebras*, Definitions 1.3 and 2.1.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

variable {X 𝕜 : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]

variable [NormedField 𝕜] [∀ x, NormedSpace 𝕜 (E x)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Distance

variable [EDist X] {r : ℝ≥0∞}

open Classical in
/-- The supremum of distances from input to output over nonzero matrix blocks. -/
noncomputable def propagation (T : lp E p →L[𝕜] lp E p) : ℝ≥0∞ :=
  ⨆ x : X, ⨆ y : X, ⨆ _ : ∃ v : E x, T (lp.single p x v) y ≠ 0, edist x y

variable {T : lp E p →L[𝕜] lp E p}

open Classical in
/-- A propagation bound amounts to vanishing of the blocks beyond the bound. -/
theorem propagation_le_iff : T.propagation ≤ r ↔
    ∀ (x y : X) (v : E x), r < edist x y → T (lp.single p x v) y = 0 := by
  simp only [propagation, iSup_le_iff]
  constructor
  · intro h x y v hxy
    by_contra hv
    exact hxy.not_ge (h x y ⟨v, hv⟩)
  · rintro h x y ⟨v, hv⟩
    exact le_of_not_gt fun hxy => hv (h x y v hxy)

open Classical in
/-- On scalar sums, testing unit coordinate vectors detects propagation even at exponent
infinity, where their span need not be dense. -/
theorem propagation_le_iff_single_one_eq_zero
    {T : lp (fun _ : X => 𝕜) p →L[𝕜] lp (fun _ : X => 𝕜) p} :
    T.propagation ≤ r ↔ ∀ x y : X, r < edist x y → T (lp.single p x 1) y = 0 := by
  rw [propagation_le_iff]
  constructor
  · exact fun h x y => h x y 1
  · intro h x y v hxy
    rw [T.apply_lp_single, FunLike.coe_smul, Pi.smul_apply, h x y hxy, smul_zero]

open Classical in
/-- Each nonzero block witnesses a lower bound on propagation. -/
theorem edist_le_propagation {x y : X} {v : E x} (hv : T (lp.single p x v) y ≠ 0) :
    edist x y ≤ T.propagation :=
  le_of_not_gt fun h => hv (propagation_le_iff.mp le_rfl x y v h)

/-- The extended diameter bounds the propagation of every operator on the sum. -/
theorem propagation_le_ediam (T : lp E p →L[𝕜] lp E p) :
    T.propagation ≤ Metric.ediam (Set.univ : Set X) := by
  simp only [propagation, Metric.ediam, Set.mem_univ, iSup_true, iSup_le_iff]
  exact fun x y _ => le_iSup_of_le x (le_iSup_of_le y le_rfl)

/-- For a constant nontrivial fibre the diameter bound is sharp. Copying one coordinate
to another realizes a nonzero block for each ordered pair of indices. -/
theorem iSup_propagation_eq_ediam (𝕜 X H : Type*) [NormedField 𝕜] [EDist X]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H] [Nontrivial H]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (⨆ T : lp (fun _ : X => H) p →L[𝕜] lp (fun _ : X => H) p, T.propagation) =
      Metric.ediam (Set.univ : Set X) := by
  classical
  refine le_antisymm (iSup_le propagation_le_ediam) ?_
  simp only [Metric.ediam, iSup_le_iff]
  intro x _ y _
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let T := (lp.singleContinuousLinearMap 𝕜 (fun _ : X => H) p y).comp
    (lp.evalCLM 𝕜 (fun _ : X => H) p x)
  refine le_iSup_of_le T (edist_le_propagation (v := v) ?_)
  simpa [T] using hv

open Classical in
/-- Blocks at distances strictly greater than the propagation vanish. -/
theorem apply_lp_single_eq_zero_of_propagation_lt {x y : X} (v : E x)
    (h : T.propagation < edist x y) : T (lp.single p x v) y = 0 :=
  propagation_le_iff.mp le_rfl x y v h

/-- At finite exponent a propagation bound is equivalent to the support condition that
the output vanishes at each point where the input vanishes on the corresponding closed ball. -/
theorem propagation_le_iff_forall_eq_zero (hp : p ≠ ⊤) : T.propagation ≤ r ↔
    ∀ (f : lp E p) (y : X), (∀ x, edist x y ≤ r → f x = 0) → T f y = 0 := by
  classical
  constructor
  · intro h f y hf
    have hs := (lp.hasSum_single hp f).mapL ((lp.evalCLM 𝕜 E p y).comp T)
    simp only [comp_apply, lp.evalCLM_apply] at hs
    refine hs.unique ?_
    convert! (hasSum_zero : HasSum (fun _ : X => (0 : E y)) 0) using 1
    funext x
    rcases le_or_gt (edist x y) r with hx | hx
    · simp [hf x hx]
    · exact propagation_le_iff.mp h x y _ hx
  · intro h
    refine propagation_le_iff.mpr fun x y v hxy => h _ _ ?_
    intro z hz
    exact lp.single_apply_ne _ _ _ fun he => hxy.not_ge (he ▸ hz)

/-- The propagation of a sum is bounded by the larger of the two propagations. -/
theorem propagation_add_le (T S : lp E p →L[𝕜] lp E p) :
    (T + S).propagation ≤ max T.propagation S.propagation := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  obtain ⟨ht, hs⟩ := max_lt_iff.mp h
  simp [T.apply_lp_single_eq_zero_of_propagation_lt v ht,
    S.apply_lp_single_eq_zero_of_propagation_lt v hs]

/-- Scalar multiplication does not enlarge propagation. -/
theorem propagation_smul_le (c : 𝕜) (T : lp E p →L[𝕜] lp E p) :
    (c • T).propagation ≤ T.propagation := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  simp [T.apply_lp_single_eq_zero_of_propagation_lt v h]

/-- Nonzero scalar multiplication preserves propagation. -/
theorem propagation_smul {c : 𝕜} (hc : c ≠ 0) (T : lp E p →L[𝕜] lp E p) :
    (c • T).propagation = T.propagation := by
  refine le_antisymm (propagation_smul_le c T) ?_
  simpa only [inv_smul_smul₀ hc] using propagation_smul_le c⁻¹ (c • T)

/-- Negating an operator preserves propagation. -/
@[simp]
theorem propagation_neg (T : lp E p →L[𝕜] lp E p) : (-T).propagation = T.propagation := by
  simpa using propagation_smul (neg_ne_zero.mpr (one_ne_zero : (1 : 𝕜) ≠ 0)) T

/-- A difference has propagation at most the larger propagation of its terms. -/
theorem propagation_sub_le (T S : lp E p →L[𝕜] lp E p) :
    (T - S).propagation ≤ max T.propagation S.propagation := by
  simpa only [sub_eq_add_neg, propagation_neg] using propagation_add_le T (-S)

@[simp]
theorem propagation_zero : propagation (0 : lp E p →L[𝕜] lp E p) = 0 :=
  le_bot_iff.mp (propagation_le_iff.mpr fun _ _ _ _ => by simp)

end Distance

variable [PseudoEMetricSpace X]

/-- The propagation of a product at finite exponent is at most the sum of the propagations. -/
theorem propagation_mul_le (hp : p ≠ ⊤) (T S : lp E p →L[𝕜] lp E p) :
    (T * S).propagation ≤ T.propagation + S.propagation := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  rw [mul_apply_eq_comp]
  refine (propagation_le_iff_forall_eq_zero hp).mp (le_refl T.propagation) _ y fun z hz => ?_
  apply S.apply_lp_single_eq_zero_of_propagation_lt
  exact lt_of_not_ge fun hx => h.not_ge ((edist_triangle x z y).trans
    ((add_le_add hx hz).trans_eq (add_comm _ _)))

@[simp]
theorem propagation_one : propagation (1 : lp E p →L[𝕜] lp E p) = 0 := by
  classical
  refine le_bot_iff.mp (propagation_le_iff.mpr fun x y v h => ?_)
  rw [one_apply_eq_self]
  exact lp.single_apply_ne _ _ _ fun he => by simp [he] at h

end ContinuousLinearMap
