/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Variational.DirectMethod

/-!
# Linear-quadratic optimal control: existence and uniqueness of optimal pairs

Let `A : Y ≃L[ℝ] Z` be a continuous linear equivalence (the state operator), `B : U →L[ℝ] Z` the
control operator, `Q : Y →L[ℝ] H` the observation operator, `q_d ∈ H` the desired observation,
`g ∈ Z` the data and `α` the control cost weight. The linear-quadratic optimal control problem
minimizes the cost

`J(y, u) = ½ ‖Q y - q_d‖² + (α / 2) ‖u‖²`  (`TauCeti.lqCost`)

over the feasible pairs `(y, u)` with `y ∈ Y_ad`, `u ∈ U_ad` and state equation `A y + B u = g`
(`TauCeti.lqFeasible`). The state equation has, for each control `u`, the unique solution
`S u = A⁻¹ (g - B u)` (`TauCeti.lqState`, an affine map), so a feasible pair is optimal exactly when
its control minimizes the reduced cost `u ↦ J(S u, u)` over the controls `u ∈ U_ad` with
`S u ∈ Y_ad` (`TauCeti.isMinOn_lqCost_iff`).

## Main results

* `TauCeti.exists_isMinOn_lqCost`: if `U` is a reflexive real normed space (for instance a Hilbert
  space), `α ≥ 0`, `U_ad` and `Y_ad` are convex and closed, `U_ad` is bounded when `α = 0`, and
  some pair is feasible, then an optimal pair exists.
* `TauCeti.eq_of_isMinOn_lqCost`: if `α > 0`, `U` is strictly convex (for instance a Hilbert space)
  and `U_ad` and `Y_ad` are convex, there is at most one optimal pair.

Existence is the direct method in the weak topology of the reflexive space `U`
(`QuasiconvexOn.exists_isMinOn_of_isClosed`): the reduced cost is convex and continuous, and its
sublevels are bounded either through the term `(α / 2) ‖u‖²` or through the boundedness of `U_ad`.
Uniqueness comes from the strict convexity of the reduced cost when `α > 0`. Neither `H`, `Y` nor
`Z` needs to be complete.

## References

* M. Hinze, R. Pinnau, M. Ulbrich and S. Ulbrich, *Optimization with PDE Constraints*,
  Mathematical Modelling: Theory and Applications 23, Springer, 2009: the problem (1.77), p. 52,
  and Assumption 1.42 and Theorem 1.43, p. 53.
-/

public section

noncomputable section

open Set Bornology

namespace TauCeti

section Defs

variable {H U Y Z : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Q : Y →L[ℝ] H} {qd : H} {α : ℝ}

/-- The linear-quadratic cost `J(y, u) = ½ ‖Q y - q_d‖² + (α / 2) ‖u‖²` of a state `y` and a
control `u`, for the observation operator `Q`, the desired observation `q_d` and the control cost
weight `α`. -/
def lqCost (Q : Y →L[ℝ] H) (qd : H) (α : ℝ) (x : Y × U) : ℝ :=
  ‖Q x.1 - qd‖ ^ 2 / 2 + α / 2 * ‖x.2‖ ^ 2

variable (Q qd α) in
/-- The defining formula of the linear-quadratic cost. -/
theorem lqCost_def (x : Y × U) : lqCost Q qd α x = ‖Q x.1 - qd‖ ^ 2 / 2 + α / 2 * ‖x.2‖ ^ 2 :=
  (rfl)

variable (Q qd α) in
/-- The linear-quadratic cost is continuous. -/
theorem continuous_lqCost : Continuous (lqCost (U := U) Q qd α) :=
  (by fun_prop : Continuous fun x : Y × U ↦ ‖Q x.1 - qd‖ ^ 2 / 2 + α / 2 * ‖x.2‖ ^ 2).congr
    fun x ↦ (lqCost_def Q qd α x).symm

variable [NormedSpace ℝ U] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : Y ≃L[ℝ] Z} {B : U →L[ℝ] Z} {g : Z} {Yad : Set Y} {Uad : Set U}

/-- The feasible set `{(y, u) | y ∈ Y_ad, u ∈ U_ad, A y + B u = g}` of the linear-quadratic
control problem with state operator `A`, control operator `B` and data `g`. -/
def lqFeasible (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) (g : Z) (Yad : Set Y) (Uad : Set U) :
    Set (Y × U) :=
  {x | x.1 ∈ Yad ∧ x.2 ∈ Uad ∧ A x.1 + B x.2 = g}

/-- Membership in the feasible set. -/
@[simp]
theorem mem_lqFeasible_iff {x : Y × U} :
    x ∈ lqFeasible A B g Yad Uad ↔ x.1 ∈ Yad ∧ x.2 ∈ Uad ∧ A x.1 + B x.2 = g :=
  Iff.rfl

/-- The control-to-state map `u ↦ A⁻¹ (g - B u)` of the linear-quadratic control problem, a
continuous affine map: `TauCeti.lqState_eq_iff` characterizes its value at `u` as the unique state
`y` with `A y + B u = g`. -/
def lqState (A : Y ≃L[ℝ] Z) (B : U →L[ℝ] Z) (g : Z) : U →ᴬ[ℝ] Y :=
  ContinuousAffineMap.const ℝ U (A.symm g) -
    (A.symm.toContinuousLinearMap.comp B).toContinuousAffineMap

/-- The value of the control-to-state map. -/
@[simp]
theorem lqState_apply (u : U) : lqState A B g u = A.symm (g - B u) := by
  simp [lqState, ContinuousAffineMap.sub_apply, ContinuousAffineMap.coe_const,
    ContinuousLinearMap.coe_toContinuousAffineMap]

/-- The state `lqState A B g u` is the unique solution `y` of the state equation `A y + B u = g`. -/
theorem lqState_eq_iff {u : U} {y : Y} : lqState A B g u = y ↔ A y + B u = g := by
  rw [lqState_apply, ContinuousLinearEquiv.symm_apply_eq, sub_eq_iff_eq_add]
  exact eq_comm

/-- A pair is feasible iff its control `u` is admissible, its state is `lqState A B g u`, and this
state is admissible. -/
theorem mem_lqFeasible_iff_lqState {x : Y × U} :
    x ∈ lqFeasible A B g Yad Uad ↔
      x.2 ∈ Uad ∧ lqState A B g x.2 ∈ Yad ∧ lqState A B g x.2 = x.1 := by
  rw [mem_lqFeasible_iff, lqState_eq_iff]
  constructor
  · rintro ⟨hy, hu, hA⟩
    exact ⟨hu, (lqState_eq_iff.2 hA).symm ▸ hy, hA⟩
  · rintro ⟨hu, hy, hA⟩
    exact ⟨(lqState_eq_iff.2 hA) ▸ hy, hu, hA⟩

/-- **Reduction to the control.** A feasible pair `x` is optimal iff its control minimizes the
reduced cost `u ↦ J(lqState A B g u, u)` over the admissible controls with admissible state. -/
theorem isMinOn_lqCost_iff {x : Y × U} (hx : x ∈ lqFeasible A B g Yad Uad) :
    IsMinOn (lqCost Q qd α) (lqFeasible A B g Yad Uad) x ↔
      IsMinOn (fun u ↦ lqCost Q qd α (lqState A B g u, u)) (Uad ∩ lqState A B g ⁻¹' Yad) x.2 := by
  obtain ⟨y, u⟩ := x
  obtain ⟨-, -, rfl⟩ : u ∈ Uad ∧ lqState A B g u ∈ Yad ∧ lqState A B g u = y :=
    mem_lqFeasible_iff_lqState.1 hx
  simp only [isMinOn_iff, Prod.forall, mem_lqFeasible_iff_lqState, mem_inter_iff, mem_preimage,
    and_imp]
  exact ⟨fun h v hv hyv ↦ h _ v hv hyv rfl, fun h y' v hv hyv hy' ↦ hy' ▸ h v hv hyv⟩

variable (Q qd A B g) in
/-- The tracking term `u ↦ ½ ‖Q (A⁻¹ (g - B u)) - q_d‖²` of the reduced cost is convex. -/
private theorem convexOn_trackingTerm :
    ConvexOn ℝ univ fun u ↦ ‖Q (lqState A B g u) - qd‖ ^ 2 / 2 := by
  have h := (convexOn_mul_norm_sq_add (E := H) convex_univ zero_le_one 0).comp_affineMap
    ((Q.toContinuousAffineMap.comp (lqState A B g) - ContinuousAffineMap.const ℝ U qd :
      U →ᴬ[ℝ] H) : U →ᵃ[ℝ] H)
  refine (h.congr fun u _ ↦ ?_).subset (subset_univ _) convex_univ
  simp only [Function.comp_apply, ContinuousAffineMap.coe_toAffineMap,
    ContinuousAffineMap.sub_apply, ContinuousAffineMap.comp_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousAffineMap.coe_const,
    Function.const_apply]
  ring

variable (Q qd A B g) in
/-- For `α ≥ 0`, the reduced cost `u ↦ J(lqState A B g u, u)` is convex. -/
theorem convexOn_lqCost_lqState (hα : 0 ≤ α) :
    ConvexOn ℝ univ fun u ↦ lqCost Q qd α (lqState A B g u, u) :=
  ((convexOn_trackingTerm Q qd A B g).add (convexOn_mul_norm_sq_add convex_univ hα 0)).congr
    fun u _ ↦ by simp only [Pi.add_apply, add_zero, lqCost_def]

/-- For convex `Y_ad` and `U_ad`, the admissible controls with admissible state form a convex
set. -/
theorem convex_inter_preimage_lqState (hYc : Convex ℝ Yad) (hUc : Convex ℝ Uad) :
    Convex ℝ (Uad ∩ lqState A B g ⁻¹' Yad) :=
  hUc.inter (hYc.affine_preimage (lqState A B g : U →ᵃ[ℝ] Y))

/-- For closed `Y_ad` and `U_ad`, the admissible controls with admissible state form a closed
set. -/
theorem isClosed_inter_preimage_lqState (hYcl : IsClosed Yad) (hUcl : IsClosed Uad) :
    IsClosed (Uad ∩ lqState A B g ⁻¹' Yad) :=
  hUcl.inter (hYcl.preimage (lqState A B g).cont)

end Defs

section StrictConvex

variable {H U Y Z : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [StrictConvexSpace ℝ U]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Q : Y →L[ℝ] H} {qd : H} {α : ℝ} {A : Y ≃L[ℝ] Z} {B : U →L[ℝ] Z} {g : Z}
  {Yad : Set Y} {Uad : Set U}

variable (Q qd A B g) in
/-- For `α > 0` and a strictly convex control space `U`, the reduced cost
`u ↦ J(lqState A B g u, u)` is strictly convex. -/
theorem strictConvexOn_lqCost_lqState (hα : 0 < α) :
    StrictConvexOn ℝ univ fun u ↦ lqCost Q qd α (lqState A B g u, u) :=
  ((convexOn_trackingTerm Q qd A B g).add_strictConvexOn
    (strictConvexOn_mul_norm_sq_add convex_univ hα 0)).congr fun u _ ↦ by
      simp only [Pi.add_apply, add_zero, lqCost_def]

/-- **Uniqueness of the optimal pair.** For `α > 0`, a strictly convex control space `U` and
convex admissible sets `Y_ad` and `U_ad`, two optimal pairs of the linear-quadratic control problem
coincide. -/
theorem eq_of_isMinOn_lqCost (hα : 0 < α) (hYc : Convex ℝ Yad) (hUc : Convex ℝ Uad)
    {x x' : Y × U} (hx : x ∈ lqFeasible A B g Yad Uad) (hx' : x' ∈ lqFeasible A B g Yad Uad)
    (hmin : IsMinOn (lqCost Q qd α) (lqFeasible A B g Yad Uad) x)
    (hmin' : IsMinOn (lqCost Q qd α) (lqFeasible A B g Yad Uad) x') : x = x' := by
  have hK : Convex ℝ (Uad ∩ lqState A B g ⁻¹' Yad) := convex_inter_preimage_lqState hYc hUc
  obtain ⟨hu, hy, hxe⟩ := mem_lqFeasible_iff_lqState.1 hx
  obtain ⟨hu', hy', hxe'⟩ := mem_lqFeasible_iff_lqState.1 hx'
  have h2 : x.2 = x'.2 :=
    ((strictConvexOn_lqCost_lqState Q qd A B g hα).subset (subset_univ _) hK).eq_of_isMinOn
      ((isMinOn_lqCost_iff hx).1 hmin) ((isMinOn_lqCost_iff hx').1 hmin') ⟨hu, hy⟩ ⟨hu', hy'⟩
  exact Prod.ext (by rw [← hxe, ← hxe', h2]) h2

end StrictConvex

section Reflexive

variable {H U Y Z : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
  {Q : Y →L[ℝ] H} {qd : H} {α : ℝ} {A : Y ≃L[ℝ] Z} {B : U →L[ℝ] Z} {g : Z}
  {Yad : Set Y} {Uad : Set U}

/-- **Existence of an optimal pair.** For a reflexive real normed space `U` of controls (for
instance a real Hilbert space, by `TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace`),
`α ≥ 0`, convex closed admissible sets `Y_ad` and `U_ad` with `U_ad` bounded when `α = 0`, and a
nonempty feasible set, the linear-quadratic control problem has an optimal pair. -/
theorem exists_isMinOn_lqCost (hU : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ U))
    (hα : 0 ≤ α) (hYc : Convex ℝ Yad) (hYcl : IsClosed Yad)
    (hUc : Convex ℝ Uad) (hUcl : IsClosed Uad) (hUb : α = 0 → IsBounded Uad)
    (hne : (lqFeasible A B g Yad Uad).Nonempty) :
    ∃ x ∈ lqFeasible A B g Yad Uad, IsMinOn (lqCost Q qd α) (lqFeasible A B g Yad Uad) x := by
  set K := Uad ∩ lqState A B g ⁻¹' Yad
  have hKc : Convex ℝ K := convex_inter_preimage_lqState hYc hUc
  have hKcl : IsClosed K := isClosed_inter_preimage_lqState hYcl hUcl
  have hKne : K.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨hu, hy, -⟩ := mem_lqFeasible_iff_lqState.1 hx
    exact ⟨x.2, hu, hy⟩
  have hcont : Continuous fun u ↦ lqCost Q qd α (lqState A B g u, u) :=
    (continuous_lqCost Q qd α).comp ((lqState A B g).cont.prodMk continuous_id)
  -- The sublevels are bounded through `(α / 2) ‖u‖²` if `α > 0`, and by `U_ad` if `α = 0`.
  have hb : HasBoundedSublevelsOn (fun u ↦ lqCost Q qd α (lqState A B g u, u)) K := by
    rcases hα.eq_or_lt with rfl | hα'
    · exact ((hUb rfl).subset inter_subset_left).hasBoundedSublevelsOn _
    · have hpow : HasBoundedSublevelsOn (fun u : U ↦ α / 2 * ‖u‖ ^ 2) K :=
        (hasBoundedSublevelsOn_norm_pow two_ne_zero).const_mul (half_pos hα')
      have hbdd : BddBelow ((fun u ↦ ‖Q (lqState A B g u) - qd‖ ^ 2 / 2) '' K) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨u, -, rfl⟩
        positivity
      refine (hpow.add_left_of_bddBelow hbdd).of_le fun u _ ↦ ?_
      rw [lqCost_def]
  obtain ⟨u, hu, hmin⟩ :=
    ((convexOn_lqCost_lqState Q qd A B g hα).subset (subset_univ K) hKc).quasiconvexOn
      |>.exists_isMinOn_of_isClosed hU hcont.continuousOn.lowerSemicontinuousOn hKne hKc hKcl hb
  have hx : (lqState A B g u, u) ∈ lqFeasible A B g Yad Uad :=
    mem_lqFeasible_iff_lqState.2 ⟨hu.1, hu.2, rfl⟩
  exact ⟨_, hx, (isMinOn_lqCost_iff hx).2 hmin⟩

end Reflexive

end TauCeti
