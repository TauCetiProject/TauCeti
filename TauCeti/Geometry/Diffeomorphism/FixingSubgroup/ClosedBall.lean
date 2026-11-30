/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.FixingSubgroup.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.ClosedBall
import TauCeti.Geometry.Diffeomorphism.Topology

/-!
# Extending diffeomorphisms of the closed ball by the identity

Let `Dⁿ` be the closed unit ball of an `n`-dimensional real inner product space `E`, with its
structure of manifold with boundary, and `r > 0`. A self-map `g` of `Dⁿ` rescales to the closed
ball of radius `r` and extends by the identity outside it, giving the map
`TauCeti.closedBallExtend r g` of `E`. This extension is compatible with composition and sends the
identity to the identity. When `g` is a `C^m` diffeomorphism of `Dⁿ` equal to the identity on a
neighbourhood of the boundary sphere, the extension is `C^m` (by gluing,
`ContMDiffMap.contDiff_extend_closedBall`) and equal to the identity near every point off the open
ball of radius `r`; so it is a `C^m` diffeomorphism of `E`
(`TauCeti.closedBallExtendDiffeomorph`).

## Main definitions

* `TauCeti.closedBallExtend r g`: the map of `E` equal to `y ↦ r • g (r⁻¹ • y)` on the closed ball
  of radius `r` and to the identity outside.
* `TauCeti.closedBallExtendDiffeomorph`: the extension of a diffeomorphism of `Dⁿ` equal to the
  identity near the boundary sphere, as a diffeomorphism of `E`.

## Main results

* `TauCeti.closedBallExtend_of_norm_le`, `TauCeti.closedBallExtend_of_lt_norm`: the two cases of
  the definition.
* `TauCeti.closedBallExtend_closedBallExtend`, `TauCeti.closedBallExtend_id`: compatibility with
  composition and the identity.
* `TauCeti.contDiff_closedBallExtend`: the extension of a diffeomorphism equal to the identity near
  the boundary sphere is `C^m`.
* `TauCeti.closedBallExtend_eventuallyEq_id`: it is the identity near every point off the open
  ball of radius `r`.
-/

public section

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The map of `E` equal to `y ↦ r • g (r⁻¹ • y)` on the closed ball of radius `r` and to the
identity outside, for a self-map `g` of the closed unit ball. -/
noncomputable def closedBallExtend (r : ℝ) (g : closedBall (0 : E) 1 → closedBall (0 : E) 1)
    (y : E) : E :=
  r • extend Subtype.val (fun x ↦ (g x : E)) id (r⁻¹ • y)

theorem closedBallExtend_def (r : ℝ) (g : closedBall (0 : E) 1 → closedBall (0 : E) 1) (y : E) :
    closedBallExtend r g y = r • extend Subtype.val (fun x ↦ (g x : E)) id (r⁻¹ • y) :=
  (rfl)

variable {r : ℝ} {g g' : closedBall (0 : E) 1 → closedBall (0 : E) 1}

/-- On the closed ball of radius `r`, the extension of `g` is `g` rescaled. -/
theorem closedBallExtend_of_norm_le (hr : 0 < r) {y : E} (hy : ‖y‖ ≤ r) :
    closedBallExtend r g y =
      r • (g ⟨r⁻¹ • y, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
        exact inv_mul_le_one_of_le₀ hy hr.le⟩ : E) :=
  congrArg (r • ·) (Subtype.val_injective.extend_apply (fun x ↦ (g x : E)) id ⟨r⁻¹ • y, _⟩)

/-- Outside the closed ball of radius `r`, the extension of `g` is the identity. -/
theorem closedBallExtend_of_lt_norm (hr : 0 < r) {y : E} (hy : r < ‖y‖) :
    closedBallExtend r g y = y := by
  have hnot : ¬∃ a : closedBall (0 : E) 1, (a : E) = r⁻¹ • y := by
    rintro ⟨a, ha⟩
    have := mem_closedBall_zero_iff.mp (ha ▸ a.property)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
      at this
    exact this.not_gt hy
  rw [closedBallExtend, extend_apply' _ _ _ hnot, id, smul_inv_smul₀ hr.ne']

/-- The extension of `g` maps the closed ball of radius `r` into itself. -/
theorem norm_closedBallExtend_le (hr : 0 < r) {y : E} (hy : ‖y‖ ≤ r) :
    ‖closedBallExtend r g y‖ ≤ r := by
  rw [closedBallExtend_of_norm_le hr hy, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp (g _).property)

/-- Extension by the identity is compatible with composition. -/
theorem closedBallExtend_closedBallExtend (hr : 0 < r) (y : E) :
    closedBallExtend r g (closedBallExtend r g' y) = closedBallExtend r (g ∘ g') y := by
  rcases le_or_gt ‖y‖ r with hy | hy
  · rw [closedBallExtend_of_norm_le (g := g) hr (norm_closedBallExtend_le hr hy),
      closedBallExtend_of_norm_le (g := g ∘ g') hr hy, Function.comp_apply]
    congr 3
    exact Subtype.ext (by rw [Subtype.coe_mk, closedBallExtend_of_norm_le hr hy,
      inv_smul_smul₀ hr.ne'])
  · rw [closedBallExtend_of_lt_norm hr hy, closedBallExtend_of_lt_norm hr hy,
      closedBallExtend_of_lt_norm hr hy]

/-- The extension of the identity is the identity. -/
theorem closedBallExtend_id (hr : 0 < r) (y : E) : closedBallExtend r id y = y := by
  rcases le_or_gt ‖y‖ r with hy | hy
  · rw [closedBallExtend_of_norm_le hr hy, id, smul_inv_smul₀ hr.ne']
  · exact closedBallExtend_of_lt_norm hr hy

variable [NeZero n] [Fact (Module.finrank ℝ E = n)] {m : ℕ∞ω}
  {g : Diff (𝓡∂ n) (closedBall (0 : E) 1) m}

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
  exact (h.comp (contDiff_id.const_smul r⁻¹)).const_smul r

/-- Off the open ball of radius `r`, the extension of a diffeomorphism equal to the identity near
the boundary sphere agrees with the identity near every point. -/
theorem closedBallExtend_eventuallyEq_id (hr : 0 < r)
    (hg : g ∈ Diffeomorph.nhdsFixingSubgroup ((𝓡∂ n).boundary (closedBall (0 : E) 1)))
    {y : E} (hy : r ≤ ‖y‖) : closedBallExtend r g =ᶠ[𝓝 y] id := by
  have h := extend_closedBall_eventuallyEq_of_one_le_norm
    (eventually_subtypeValClosedBall_comp_eq_of_mem_nhdsFixingSubgroup hg) (y := r⁻¹ • y) (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (one_le_inv_mul₀ hr).mpr hy)
  filter_upwards [(continuous_const_smul r⁻¹).continuousAt.eventually h] with z hz
  simp only [ContMDiffMap.coe_subtypeValClosedBall_comp, Diffeomorph.coe_toContMDiffMap] at hz
  rw [closedBallExtend, hz, id, id, smul_inv_smul₀ hr.ne']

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

end TauCeti
