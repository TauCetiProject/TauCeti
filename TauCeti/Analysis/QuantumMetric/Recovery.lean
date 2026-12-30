/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import TauCeti.Analysis.Normed.Order.StateSpace.Basic
public import TauCeti.Analysis.QuantumMetric.StateEDist
import TauCeti.Analysis.LocallyConvex.Bipolar
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic
import TauCeti.Analysis.Normed.Order.ScalarQuotient

/-!
# Recovering a Lipschitz seminorm from the state distance

Let `L` be an extended Lipschitz seminorm for the order unit `e` of an order-unit space, and let
`ρ = L.stateEDist` be its state distance. The Lipschitz constant of the evaluation of `a` on the
state space is

`⨆ (φ) (ψ), |φ a - ψ a| / ρ φ ψ`,

with the conventions `0 / 0 = 0` (which is the value at `φ = ψ`) and `x / ∞ = 0` for finite `x`.
It is at most `L a`, and equality holds for every `a` exactly when `L` is lower semicontinuous. So
a lower semicontinuous Lipschitz seminorm, in particular a closed Lip-norm, is determined by the
distances between states. For general `L`, the Lipschitz constant is at most `t ≠ 0` exactly when
`a` lies in the closure of the sublevel set `{b | L b ≤ t}`. No total boundedness of the unit ball
is used.

The states must range over the whole state space: the distances between the extreme states do not
determine `L`, already in finite dimensions.

## Main statements

* `mem_closure_setOf_le_iff`: on a locally convex space, the closure of a sublevel set of `L`
  consists of the `a` satisfying the evaluation estimate `|φ a - ψ a| ≤ t * ρ φ ψ` for all
  continuous functionals `φ` and `ψ` agreeing at `e`.
* `mem_closure_setOf_le_iff_forall_mem_stateSpace`: on an order-unit space it suffices to test
  states.
* `iSup_edist_div_stateEDist_le_iff`: the same statement for the Lipschitz constant of the
  evaluation on states.
* `iSup_edist_div_stateEDist_eq`: **full-state recovery**, Rieffel's formula for a lower
  semicontinuous `L`; `lowerSemicontinuous_iff_iSup_edist_div_stateEDist_eq` shows that lower
  semicontinuity is also necessary.
* `le_iff_forall_stateEDist_le` and `eq_iff_forall_stateEDist_eq`: comparison and equality of lower
  semicontinuous Lipschitz seminorms can be read off from their state distances.

## References

* M. A. Rieffel, *Metrics on state spaces*, Doc. Math. 4 (1999), 559–600, Theorems 4.1 and 4.2.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.ExtendedLipschitzSeminorm

section Topological

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {e : E}
  (L : ExtendedLipschitzSeminorm e) {a : E}

/-- An element of the closure of a sublevel set satisfies the evaluation estimate with the bound
defining that sublevel set. -/
theorem edist_apply_le_mul_stateEDist_of_mem_closure {t : ℝ≥0∞} (ha : a ∈ closure {b | L b ≤ t})
    {φ ψ : WeakDual ℝ E} (h : φ e = ψ e) :
    edist (φ a) (ψ a) ≤ t * L.stateEDist φ ψ := by
  refine closure_minimal (t := {b | edist (φ b) (ψ b) ≤ t * L.stateEDist φ ψ}) (fun b hb => ?_)
    (isClosed_le ((map_continuous φ).edist (map_continuous ψ)) continuous_const) ha
  exact (L.edist_apply_le_mul_stateEDist h b).trans (by gcongr; exact hb)

/-- **The closure of a sublevel set.** On a locally convex space, `a` lies in the closure of
`{b | L b ≤ t}` exactly when `|φ a - ψ a| ≤ t * L.stateEDist φ ψ` for all continuous functionals
`φ` and `ψ` agreeing at `e`. -/
theorem mem_closure_setOf_le_iff [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {t : ℝ≥0∞} :
    a ∈ closure {b | L b ≤ t} ↔
      ∀ φ ψ : WeakDual ℝ E, φ e = ψ e → edist (φ a) (ψ a) ≤ t * L.stateEDist φ ψ := by
  refine ⟨fun ha φ ψ h => L.edist_apply_le_mul_stateEDist_of_mem_closure ha h, fun h => ?_⟩
  induction t with
  | top => simp
  | coe t =>
    have h0 : (0 : E) ∈ {b | L b ≤ t} := by simp
    have habs : AbsConvex ℝ {b | L b ≤ t} := ⟨L.balanced_setOf_le t, L.convex_setOf_le t⟩
    rw [← habs.absConvexHull_eq, ← closedAbsConvexHull_eq_closure_absConvexHull,
      ← Set.insert_eq_of_mem h0, StrongDual.mem_closedAbsConvexHull_insert_zero_iff]
    intro f
    by_cases hfe : f e = 0
    · -- Compare `f` with the zero functional, and rescale the unit ball of `L` by `t`.
      have hedist (b : E) : edist (StrongDual.toWeakDual f b)
          (StrongDual.toWeakDual (0 : StrongDual ℝ E) b) = ‖f b‖ₑ := by
        rw [StrongDual.toWeakDual_apply, StrongDual.toWeakDual_apply, zero_apply, edist_zero_right]
      have hf := h (StrongDual.toWeakDual f) (StrongDual.toWeakDual 0) (by simpa using hfe)
      simp only [stateEDist_def, ENNReal.mul_iSup, hedist] at hf
      refine hf.trans (iSup₂_le fun b hb => ?_)
      have htb : (t : ℝ) • b ∈ {b | L b ≤ t} := by
        simpa [L.map_smul_eq_mul, NNReal.eNorm_eq] using mul_le_of_le_one_right' hb
      calc (t : ℝ≥0∞) * ‖f b‖ₑ = ‖f ((t : ℝ) • b)‖ₑ := by
            rw [map_smul, smul_eq_mul, eNorm_mul, NNReal.eNorm_eq]
        _ ≤ _ := le_iSup₂ (f := fun y (_ : y ∈ {b | L b ≤ t}) => ‖f y‖ₑ) _ htb
    · -- Otherwise `f` takes the value `f a` on the line `ℝ ∙ e`, on which `L` vanishes.
      have hmem : (f a / f e) • e ∈ {b | L b ≤ t} := by simp
      calc ‖f a‖ₑ = ‖f ((f a / f e) • e)‖ₑ := by
            rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfe]
        _ ≤ _ := le_iSup₂ (f := fun y (_ : y ∈ {b | L b ≤ t}) => ‖f y‖ₑ) _ hmem

/-- The Lipschitz constant for the state distance of the evaluation of `a` on states is at most
`L a`. -/
theorem iSup_edist_div_stateEDist_le [Preorder E] (a : E) :
    ⨆ (φ : OrderUnit.stateSpace e) (ψ : OrderUnit.stateSpace e),
        edist (φ.val a) (ψ.val a) / L.stateEDist φ ψ ≤ L a :=
  iSup₂_le fun φ ψ => ENNReal.div_le_of_le_mul <| L.edist_apply_le_mul_stateEDist
    ((OrderUnit.apply_eq_one_of_mem_stateSpace φ.property).trans
      (OrderUnit.apply_eq_one_of_mem_stateSpace ψ.property).symm) a

end Topological

section OrderUnit

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [IsOrderedAddMonoid E] {e : E} (L : ExtendedLipschitzSeminorm e) {a : E}

/-- On an order-unit space, the closure of a sublevel set of `L` is determined by states: `a` lies
in the closure of `{b | L b ≤ t}` exactly when `|φ a - ψ a| ≤ t * L.stateEDist φ ψ` for all states
`φ` and `ψ`. -/
theorem mem_closure_setOf_le_iff_forall_mem_stateSpace (he : IsOrderUnitNorm e) {t : ℝ≥0∞} :
    a ∈ closure {b | L b ≤ t} ↔
      ∀ φ ∈ OrderUnit.stateSpace e, ∀ ψ ∈ OrderUnit.stateSpace e,
        edist (φ a) (ψ a) ≤ t * L.stateEDist φ ψ := by
  refine ⟨fun ha φ hφ ψ hψ => L.edist_apply_le_mul_stateEDist_of_mem_closure ha ?_,
    fun h => L.mem_closure_setOf_le_iff.2 fun φ ψ hφψ => ?_⟩
  · rw [OrderUnit.apply_eq_one_of_mem_stateSpace hφ, OrderUnit.apply_eq_one_of_mem_stateSpace hψ]
  -- A functional annihilating `e` is a multiple of a difference of states.
  · obtain ⟨c, -, φ', hφ', ψ', hψ', hsub⟩ := he.exists_sub_eq_smul_sub_of_apply_eq hφψ
    rw [WeakDual.edist_apply_of_sub_eq_smul_sub hsub, L.stateEDist_of_sub_eq_smul_sub hsub,
      mul_left_comm]
    gcongr
    exact h φ' hφ' ψ' hψ'

/-- The Lipschitz constant for the state distance of the evaluation of `a` on states is at most
`t ≠ 0` exactly when `a` lies in the closure of `{b | L b ≤ t}`. For `t = 0` this fails: the
Lipschitz constant can vanish at some `a ∉ closure (ℝ ∙ e)` when the state space has infinite
diameter, because `x / ∞ = 0`. -/
theorem iSup_edist_div_stateEDist_le_iff (he : IsOrderUnitNorm e) {t : ℝ≥0∞} (ht : t ≠ 0) :
    ⨆ (φ : OrderUnit.stateSpace e) (ψ : OrderUnit.stateSpace e),
        edist (φ.val a) (ψ.val a) / L.stateEDist φ ψ ≤ t ↔ a ∈ closure {b | L b ≤ t} := by
  simp only [iSup_le_iff, L.mem_closure_setOf_le_iff_forall_mem_stateSpace he, Subtype.forall]
  refine forall₄_congr fun φ _ ψ _ => ?_
  rcases eq_or_ne φ ψ with rfl | hne
  · simp
  · exact ENNReal.div_le_iff_le_mul (.inl (by simpa using hne)) (.inr ht)

variable {L}

/-- **Full-state recovery.** A lower semicontinuous extended Lipschitz seminorm is recovered from
its state distance: `L a` is the Lipschitz constant of the evaluation of `a` on the state space,
with the conventions `0 / 0 = 0` for equal states and `x / ∞ = 0`. In particular the supremum is
`∞` for `a` outside the finite domain of `L`. -/
theorem iSup_edist_div_stateEDist_eq (he : IsOrderUnitNorm e) (hL : LowerSemicontinuous ⇑L)
    (a : E) :
    ⨆ (φ : OrderUnit.stateSpace e) (ψ : OrderUnit.stateSpace e),
        edist (φ.val a) (ψ.val a) / L.stateEDist φ ψ = L a := by
  refine (L.iSup_edist_div_stateEDist_le a).antisymm
    (le_of_forall_gt_imp_ge_of_dense fun t ht => ?_)
  exact (hL.isClosed_preimage t).closure_subset
    ((L.iSup_edist_div_stateEDist_le_iff he ht.ne_bot).1 ht.le)

/-- An extended Lipschitz seminorm is lower semicontinuous exactly when it is recovered from its
state distance. -/
theorem lowerSemicontinuous_iff_iSup_edist_div_stateEDist_eq (he : IsOrderUnitNorm e) :
    LowerSemicontinuous ⇑L ↔
      ∀ a, ⨆ (φ : OrderUnit.stateSpace e) (ψ : OrderUnit.stateSpace e),
        edist (φ.val a) (ψ.val a) / L.stateEDist φ ψ = L a := by
  refine ⟨iSup_edist_div_stateEDist_eq he, fun h => ?_⟩
  rw [show ⇑L = _ from (funext h).symm]
  refine lowerSemicontinuous_iSup fun φ => lowerSemicontinuous_iSup fun ψ => ?_
  rcases eq_or_ne φ ψ with rfl | hne
  · simpa using lowerSemicontinuous_const
  · exact ((ENNReal.continuous_div_const _ (by simpa [Subtype.ext_iff] using hne)).comp
      ((map_continuous φ.val).edist (map_continuous ψ.val))).lowerSemicontinuous

variable {M : ExtendedLipschitzSeminorm e}

/-- A lower semicontinuous extended Lipschitz seminorm `L` is at most `M` exactly when its state
distance is at least that of `M`. -/
theorem le_iff_forall_stateEDist_le (he : IsOrderUnitNorm e) (hL : LowerSemicontinuous ⇑L) :
    L ≤ M ↔ ∀ φ ∈ OrderUnit.stateSpace e, ∀ ψ ∈ OrderUnit.stateSpace e,
      M.stateEDist φ ψ ≤ L.stateEDist φ ψ := by
  refine ⟨fun h φ _ ψ _ => stateEDist_antitone φ ψ h, fun h a => ?_⟩
  rw [← iSup_edist_div_stateEDist_eq he hL a]
  refine le_trans ?_ (M.iSup_edist_div_stateEDist_le a)
  gcongr with φ ψ
  exact h φ φ.property ψ ψ.property

/-- Two lower semicontinuous extended Lipschitz seminorms are equal exactly when their state
distances agree on states. -/
theorem eq_iff_forall_stateEDist_eq (he : IsOrderUnitNorm e) (hL : LowerSemicontinuous ⇑L)
    (hM : LowerSemicontinuous ⇑M) :
    L = M ↔ ∀ φ ∈ OrderUnit.stateSpace e, ∀ ψ ∈ OrderUnit.stateSpace e,
      L.stateEDist φ ψ = M.stateEDist φ ψ := by
  rw [le_antisymm_iff, le_iff_forall_stateEDist_le he hL, le_iff_forall_stateEDist_le he hM]
  grind

end OrderUnit

end TauCeti.ExtendedLipschitzSeminorm
