/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Rescale
public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Manifold.Instances.ClosedBall.Extend
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Diffeomorphism.Topology

/-!
# Extending diffeomorphisms of the closed ball by the identity

Let `Dⁿ` be the closed unit ball of an `n`-dimensional real inner product space `E`, with its
structure of manifold with boundary, and `r > 0`. A self-map `g` of `Dⁿ` rescales to the closed
ball of radius `r` and extends by the identity outside it, giving the map
`TauCeti.closedBallExtend r g` of `E`. When `g` is a `C^m` diffeomorphism of `Dⁿ` equal to the
identity on a neighbourhood of the boundary sphere, the extension is `C^m` (by gluing,
`ContMDiffMap.contDiff_extend_closedBall`) and equal to the identity near every point off the open
ball of radius `r`; so it is a `C^m` diffeomorphism of `E`
(`TauCeti.closedBallExtendDiffeomorph`), whose inverse is the extension of the inverse
(`TauCeti.coe_closedBallExtendDiffeomorph_symm`).

## Main definitions

* `TauCeti.closedBallExtendDiffeomorph`: the extension of a diffeomorphism of `Dⁿ` equal to the
  identity near the boundary sphere, as a diffeomorphism of `E`.

## Main results

* `TauCeti.contDiff_closedBallExtend`: the extension of a diffeomorphism equal to the identity near
  the boundary sphere is `C^m`.
* `TauCeti.closedBallExtend_eventuallyEq_id`: it is the identity near every point off the open
  ball of radius `r`.
-/

public section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ} [NeZero n]
  [Fact (Module.finrank ℝ E = n)] {r : ℝ} {m : ℕ∞ω} {g : Diff (𝓡∂ n) (closedBall (0 : E) 1) m}

/-- A diffeomorphism of the closed ball equal to the identity near the boundary sphere agrees with
the identity near the boundary sphere, read in the ambient space. -/
theorem eventually_subtypeValClosedBall_comp_eq_of_mem_nhdsFixingSubgroup
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup ((𝓡∂ n).boundary (closedBall (0 : E) 1))) :
    ∀ᶠ x in 𝓝ˢ ((𝓡∂ n).boundary (closedBall (0 : E) 1)),
      (ContMDiffMap.subtypeValClosedBall.comp g.toContMDiffMap) x = id (x : E) :=
  (Diffeomorph.mem_nhdsFixingSubgroup_iff.mp hg).mono fun x hx ↦ by simp [hx]

/-- The extension by the identity of a diffeomorphism of the closed ball equal to the identity near
the boundary sphere is `C^m`. -/
theorem contDiff_closedBallExtend
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup ((𝓡∂ n).boundary (closedBall (0 : E) 1))) :
    ContDiff ℝ m (closedBallExtend r g) := by
  have h := ContMDiffMap.contDiff_extend_closedBall _ contDiff_id
    (eventually_subtypeValClosedBall_comp_eq_of_mem_nhdsFixingSubgroup hg)
  simp only [ContMDiffMap.coe_subtypeValClosedBall_comp, Diffeomorph.coe_toContMDiffMap] at h
  rw [show closedBallExtend r g = _ from funext (closedBallExtend_def r g)]
  exact (h.comp (contDiff_id.const_smul r⁻¹)).const_smul r

/-- Off the open ball of radius `r`, the extension of a diffeomorphism equal to the identity near
the boundary sphere agrees with the identity near every point. -/
theorem closedBallExtend_eventuallyEq_id (hr : 0 < r)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup ((𝓡∂ n).boundary (closedBall (0 : E) 1)))
    {y : E} (hy : r ≤ ‖y‖) : closedBallExtend r g =ᶠ[𝓝 y] id := by
  have h := extend_closedBall_eventuallyEq_of_one_le_norm
    (eventually_subtypeValClosedBall_comp_eq_of_mem_nhdsFixingSubgroup hg) (y := r⁻¹ • y) (by
      rw [norm_inv_smul_of_nonneg hr.le]
      exact (one_le_div hr).mpr hy)
  filter_upwards [(continuous_const_smul r⁻¹).continuousAt.eventually h] with z hz
  simp only [ContMDiffMap.coe_subtypeValClosedBall_comp, Diffeomorph.coe_toContMDiffMap] at hz
  rw [closedBallExtend_def, hz, id, id, smul_inv_smul₀ hr.ne']

/-- The extension by the identity of a diffeomorphism `g` of the closed unit ball equal to the
identity near the boundary sphere, rescaled to the ball of radius `r`, as a diffeomorphism of `E`.
-/
noncomputable def closedBallExtendDiffeomorph (hr : 0 < r)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup ((𝓡∂ n).boundary (closedBall (0 : E) 1))) :
    E ≃ₘ^m⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E where
  toFun := closedBallExtend r g
  invFun := closedBallExtend r g.symm
  left_inv y := by
    rw [closedBallExtend_closedBallExtend hr, ← Diffeomorph.coe_trans, Diffeomorph.self_trans_symm,
      Diffeomorph.coe_refl, closedBallExtend_id hr]
  right_inv y := by
    rw [closedBallExtend_closedBallExtend hr, ← Diffeomorph.coe_trans, Diffeomorph.symm_trans_self,
      Diffeomorph.coe_refl, closedBallExtend_id hr]
  contMDiff_toFun := (contDiff_closedBallExtend hg).contMDiff
  contMDiff_invFun := (contDiff_closedBallExtend (g := g⁻¹) (inv_mem hg)).contMDiff

@[simp]
theorem coe_closedBallExtendDiffeomorph (hr : 0 < r)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup ((𝓡∂ n).boundary (closedBall (0 : E) 1))) :
    ⇑(closedBallExtendDiffeomorph hr hg) = closedBallExtend r g :=
  (rfl)

@[simp]
theorem coe_closedBallExtendDiffeomorph_symm (hr : 0 < r)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup ((𝓡∂ n).boundary (closedBall (0 : E) 1))) :
    ⇑(closedBallExtendDiffeomorph hr hg).symm = closedBallExtend r g.symm :=
  (rfl)

end TauCeti
