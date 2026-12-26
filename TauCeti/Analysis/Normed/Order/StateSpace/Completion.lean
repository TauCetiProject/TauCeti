/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Order.StateSpace.Basic
public import TauCeti.Analysis.Normed.Operator.Completion
import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# Completion of an order-unit space

The norm completion of a real order-unit space inherits its order unit. Its positive cone
is the closure of the image of the original cone. Restriction and unique extension identify
the two state spaces homeomorphically for their weak-star topologies. Thus one can pass to a
Banach space without changing the states used to test vectors.

We use the states of the original space to order the completion: their continuous extensions
still detect the norm, hence separate points. For `h : IsOrderUnitNorm e`, install the order
locally with `let := h.completionPartialOrder` and `have := h.isOrderedAddMonoid_completion`.
Then `h.completion` supplies the order-unit norm, in particular the closed order and
compatibility with nonnegative scalars.

## References

* M. A. Rieffel, *Metrics on state spaces*, Doc. Math. 4 (1999), §§1, 4.
-/

public section

noncomputable section

open Set UniformSpace WeakDual

namespace TauCeti.IsOrderUnitNorm

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [IsOrderedAddMonoid E] {e : E} (h : IsOrderUnitNorm e)

include h in
/-- The extensions of the original states detect the norm on the completion. -/
theorem norm_completion_le_iff_forall_mem_stateSpace {x : Completion E} {r : ℝ} :
    ‖x‖ ≤ r ↔ ∀ φ ∈ OrderUnit.stateSpace e, |(toStrongDual φ).fromCompletion x| ≤ r := by
  have bound (φ : WeakDual ℝ E) (hφ : φ ∈ OrderUnit.stateSpace e) (y : Completion E) :
      ‖(toStrongDual φ).fromCompletion y‖ ≤ ‖y‖ := by
    simpa only [ContinuousLinearMap.norm_fromCompletion, h.norm_toStrongDual_of_mem_stateSpace hφ,
      one_mul] using (toStrongDual φ).fromCompletion.le_opNorm y
  simp only [← Real.norm_eq_abs]
  refine ⟨fun hx φ hφ => (bound φ hφ x).trans hx, fun hx => ?_⟩
  obtain ⟨ψ, hψ⟩ := h.stateSpace_nonempty
  have hr := (norm_nonneg _).trans (hx ψ hψ)
  -- Extend an estimate for approximants to the point being approximated.
  have estimate (y : Completion E) : ‖y‖ ≤ r + ‖y - x‖ := by
    induction y using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a =>
      rw [Completion.norm_coe]
      refine (h.norm_le_iff_forall_mem_stateSpace (by positivity)).2 fun φ hφ => ?_
      have hb := bound φ hφ (a - x)
      rw [map_sub] at hb
      simpa only [ContinuousLinearMap.fromCompletion_apply_coe, toStrongDual_apply,
        Real.norm_eq_abs] using (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hx φ hφ) hb)
  simpa using estimate x

/-- The order on the completion determined by all continuous extensions of states. This is
not a global instance: the order on a normed space is extra structure. -/
@[instance_reducible]
def completionPartialOrder : PartialOrder (Completion E) :=
  PartialOrder.lift (fun x : Completion E => fun φ : OrderUnit.stateSpace e =>
    (toStrongDual φ.val).fromCompletion x) <| by
      intro x y hxy
      refine sub_eq_zero.mp (norm_le_zero_iff.mp
        (h.norm_completion_le_iff_forall_mem_stateSpace.2 fun φ hφ => ?_))
      rw [map_sub, sub_eq_zero.mpr (congrFun hxy ⟨φ, hφ⟩), abs_zero]

/-- Comparison in the completion can be tested on the states of the original space. -/
theorem completion_le_iff_forall_mem_stateSpace {x y : Completion E} :
    letI := h.completionPartialOrder
    x ≤ y ↔ ∀ φ ∈ OrderUnit.stateSpace e,
      (toStrongDual φ).fromCompletion x ≤ (toStrongDual φ).fromCompletion y :=
  ⟨fun hxy φ hφ => hxy ⟨φ, hφ⟩, fun hxy φ => hxy φ.val φ.property⟩

/-- The induced order on the completion is translation invariant. -/
theorem isOrderedAddMonoid_completion :
    letI := h.completionPartialOrder
    IsOrderedAddMonoid (Completion E) := by
  let := h.completionPartialOrder
  exact Function.Injective.isOrderedAddMonoid
    (fun (x : Completion E) (φ : OrderUnit.stateSpace e) => (toStrongDual φ.val).fromCompletion x)
    (fun x y => funext fun φ => map_add (toStrongDual φ.val).fromCompletion x y) Iff.rfl

/-- The canonical inclusion of an order-unit space into its completion preserves and reflects
order. -/
@[simp]
theorem coe_completion_le_coe_iff {a b : E} :
    letI := h.completionPartialOrder
    (a : Completion E) ≤ b ↔ a ≤ b := by
  simp only [h.completion_le_iff_forall_mem_stateSpace,
    ContinuousLinearMap.fromCompletion_apply_coe, toStrongDual_apply,
    ← h.le_iff_forall_mem_stateSpace]

/-- The inclusion into the completion preserves and reflects nonnegativity. -/
@[simp]
theorem coe_completion_nonneg_iff {a : E} :
    letI := h.completionPartialOrder
    0 ≤ (a : Completion E) ↔ 0 ≤ a := by
  simpa only [Completion.coe_zero] using h.coe_completion_le_coe_iff (a := 0) (b := a)

/-- The inclusion into the completion preserves and reflects nonpositivity. -/
@[simp]
theorem coe_completion_nonpos_iff {a : E} :
    letI := h.completionPartialOrder
    (a : Completion E) ≤ 0 ↔ a ≤ 0 := by
  simpa only [Completion.coe_zero] using h.coe_completion_le_coe_iff (a := a) (b := 0)

/-- The completion norm is the order-unit norm for the image of the original unit. -/
theorem completion :
    letI := h.completionPartialOrder
    IsOrderUnitNorm (e : Completion E) := by
  let := h.completionPartialOrder
  refine ⟨(Completion.norm_coe e).trans h.norm_eq_one, fun {x r} _ => ?_⟩
  rw [h.norm_completion_le_iff_forall_mem_stateSpace, h.completion_le_iff_forall_mem_stateSpace,
    h.completion_le_iff_forall_mem_stateSpace, ← forall_and]
  refine forall_congr' fun φ => ?_
  rw [← forall_and]
  refine forall_congr' fun hφ => ?_
  simp [abs_le, OrderUnit.apply_eq_one_of_mem_stateSpace hφ]

/-- The positive cone of the completion is exactly the closure of the original positive cone. -/
theorem closure_image_coe_Ici_zero :
    letI := h.completionPartialOrder
    closure (((↑) : E → Completion E) '' Ici 0) = Ici 0 := by
  let := h.completionPartialOrder
  have := h.isOrderedAddMonoid_completion
  have hc := h.completion
  refine Subset.antisymm (closure_minimal (image_subset_iff.mpr fun a ha => ?_)
    hc.isClosed_nonneg) fun x hx => ?_
  · exact h.coe_completion_nonneg_iff.2 ha
  -- A small upward translation of each approximant makes it positive.
  have approx (y : Completion E) :
      y + ‖x - y‖ • (e : Completion E) ∈ closure (((↑) : E → Completion E) '' Ici 0) := by
    induction y using Completion.induction_on with
    | hp => exact isClosed_closure.preimage (by fun_prop)
    | ih a =>
      have ha := (mem_Ici.mp hx).trans (sub_le_iff_le_add'.mp (hc.le_norm_smul (x - a)))
      rw [← Completion.coe_smul, ← Completion.coe_add]
      refine subset_closure (mem_image_of_mem _ (mem_Ici.mpr (h.coe_completion_nonneg_iff.1 ?_)))
      simpa only [Completion.coe_add, Completion.coe_smul] using ha
  simpa using approx x

/-- Restriction to the dense subspace is a weak-star homeomorphism of state spaces. Its
inverse sends a state to its unique continuous linear extension. -/
def completionStateSpaceHomeomorph :
    letI := h.completionPartialOrder
    OrderUnit.stateSpace (e : Completion E) ≃ₜ OrderUnit.stateSpace e := by
  letI := h.completionPartialOrder
  let i : E →L[ℝ] Completion E := Completion.toComplL
  have hi : Monotone i := fun _ _ hab => h.coe_completion_le_coe_iff.2 hab
  have := isCompact_iff_compactSpace.mp h.completion.isCompact_stateSpace
  let restrict : OrderUnit.stateSpace (e : Completion E) ≃ OrderUnit.stateSpace e :=
    { toFun := fun ψ => ⟨_, OrderUnit.toWeakDual_comp_mem_stateSpace hi rfl ψ.property⟩
      invFun := fun φ => ⟨StrongDual.toWeakDual (toStrongDual φ.val).fromCompletion,
        OrderUnit.mem_stateSpace_iff.2
          ⟨fun _ _ hxy => h.completion_le_iff_forall_mem_stateSpace.1 hxy _ φ.property,
          by simp [OrderUnit.apply_eq_one_of_mem_stateSpace φ.property]⟩⟩
      left_inv := fun ψ => by
        apply Subtype.ext
        simp only [StrongDual.toStrongDual_toWeakDual]
        rw [← toStrongDual_inj, StrongDual.toStrongDual_toWeakDual, eq_comm,
          ← ContinuousLinearMap.comp_toComplL_eq_iff]
      right_inv := fun φ => by
        apply Subtype.ext
        simp only [StrongDual.toStrongDual_toWeakDual, i]
        rw [(ContinuousLinearMap.comp_toComplL_eq_iff _ _).2 rfl, toWeakDual_toStrongDual] }
  exact Continuous.homeoOfEquivCompactToT2 (f := restrict)
    (((WeakDual.continuous_precomp i).comp continuous_subtypeVal).subtype_mk _)

/-- The forward map is precomposition with the inclusion into the completion. -/
@[simp]
theorem coe_completionStateSpaceHomeomorph_apply :
    letI := h.completionPartialOrder
    ∀ ψ : OrderUnit.stateSpace (e : Completion E),
      (h.completionStateSpaceHomeomorph ψ).val =
        StrongDual.toWeakDual ((toStrongDual ψ.val).comp Completion.toComplL) :=
  fun _ => (rfl)

/-- The inverse map is continuous linear extension. -/
@[simp]
theorem coe_completionStateSpaceHomeomorph_symm_apply (φ : OrderUnit.stateSpace e) :
    (h.completionStateSpaceHomeomorph.symm φ).val =
      StrongDual.toWeakDual (toStrongDual φ.val).fromCompletion :=
  (rfl)

end TauCeti.IsOrderUnitNorm
