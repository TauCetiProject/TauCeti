/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.CurveSystem.ArcChain
public import TauCeti.Topology.Instances.AddCircle.StraightCircle

/-!
# Marked straight circles of a torus

Let `S` be a system made of one circle of the torus `UnitAddTorus ι = ι → ℝ / ℤ`, the straight
circle `θ ↦ (w i • θ)ᵢ` of an integer direction `w` (`TauCeti.straightCircleHom`), and let `P` be a
finite set of marked points on it. If, moving from a marked point `x` along the circle, the first
marked point that one meets is `x + [d w]` for some `0 < d ≤ 1`, then this is the marked point
`S.next hP x` following `x` (`TauCeti.CircleSystem.coe_next_eq_add_straightCircleHom`), and the arc
from `x` to it is the straight segment `t ↦ x + [t d w]`
(`TauCeti.CircleSystem.arc_apply_eq_add_straightCircleHom`).

On the two-torus, such circles carry the genus-one Heegaard diagrams of lens spaces.
-/

public section

noncomputable section

open Set unitInterval

namespace TauCeti.CircleSystem

variable {ι : Type} {S : CircleSystem 1 UnitAddCircle (UnitAddTorus ι)} {w : ι → ℤ}
  (hS : S.curve 0 = straightCircleHom UnitAddCircle w) {P : Set (UnitAddTorus ι)} [Finite P]
  (hP : P ⊆ S.support) (x : P) {d : ℝ} (hd₀ : 0 < d) (hd : d ≤ 1)
  (hmem : (x : UnitAddTorus ι) + straightCircleHom UnitAddCircle w (d : UnitAddCircle) ∈ P)
  (hbtw : ∀ t : ℝ, 0 < t → t < d →
    (x : UnitAddTorus ι) + straightCircleHom UnitAddCircle w (t : UnitAddCircle) ∉ P)

include hS hP hd₀ hd hmem hbtw

/-- The marked point `x` has a parameter `θ` on the straight circle, and the next marked parameter
is `θ + d`. -/
private theorem exists_param_of_straight : ∃ (θ : UnitAddCircle) (h : S.curve 0 θ ∈ P),
    x = ⟨S.curve 0 θ, h⟩ ∧
      ((S.markedParams P 0).cyclicSucc ⟨θ, S.mem_markedParams.2 h⟩ : UnitAddCircle) =
        θ + (d : UnitAddCircle) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨i, θ, hθ⟩ := S.mem_support.1 (hP hx)
  obtain rfl := Subsingleton.elim i 0
  subst hθ
  refine ⟨θ, hx, rfl, AddCircle.cyclicSucc_eq_add_of_forall_notMem _ hd₀ hd ?_
    fun t ht₀ ht h ↦ ?_⟩
  · simpa [S.mem_markedParams, hS] using hmem
  · exact hbtw t ht₀ ht (by simpa [S.mem_markedParams, hS] using h)

/-- **The next marked point on a straight circle.** On a system made of the straight circle of
direction `w` in a torus, the marked point following `x` is `x + [d w]` when this is a marked point,
for some `0 < d ≤ 1`, and no marked point lies on the straight segment between them. -/
theorem coe_next_eq_add_straightCircleHom : (S.next hP x : UnitAddTorus ι) =
    x + straightCircleHom UnitAddCircle w (d : UnitAddCircle) := by
  obtain ⟨θ, h, rfl, hsucc⟩ := exists_param_of_straight hS hP x hd₀ hd hmem hbtw
  rw [CircleSystem.coe_next_curve, hsucc]
  exact (congrFun hS _).trans ((map_add _ _ _).trans (congrArg (· + _) (congrFun hS θ).symm))

/-- **The arc to the next marked point on a straight circle.** Under the same conditions, the arc
from `x` to the next marked point is the straight segment `t ↦ x + [t d w]`. -/
theorem arc_apply_eq_add_straightCircleHom (hc : ∀ i, Continuous (S.curve i)) (t : I) :
    S.arc hc hP x t = x + straightCircleHom UnitAddCircle w ((t * d : ℝ) : UnitAddCircle) := by
  obtain ⟨θ, h, rfl, hsucc⟩ := exists_param_of_straight hS hP x hd₀ hd hmem hbtw
  rw [CircleSystem.arc_curve, ContinuousMap.comp_apply, Path.coe_toContinuousMap,
    AddCircle.positiveArc_apply, CircleSystem.curveMap_apply, hsucc,
    AddCircle.positiveArcLength_self_add _ hd₀ hd]
  exact (congrFun hS _).trans ((map_add _ _ _).trans (congrArg (· + _) (congrFun hS θ).symm))

end TauCeti.CircleSystem
