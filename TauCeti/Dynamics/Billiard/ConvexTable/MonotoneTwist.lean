/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Smooth
public import TauCeti.Dynamics.TwistMap.OpenStrip
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Dynamics.Billiard.ConvexTable.TwistLift
import TauCeti.Dynamics.TwistMap.OpenStripOfClosed

/-!
# The billiard lift of a convex table is a monotone twist map of the open strip

Let `γ` be a convex table of perimeter `ℓ`, of class `C^k`, with billiard lift
`F(s, δ) = (s₁, δ₁)` (`TauCeti.ConvexTable.billiardLift`). On the open strip `ℝ × (0, π)` the lift
is a homeomorphism onto the strip (`TauCeti.ConvexTable.billiardLiftOpenPartialHomeomorph`), and:

* for every table it is a positive twist lift of the open strip
  (`TauCeti.ConvexTable.isOpenStripTwistLift_billiardLift`): it commutes with the deck translation,
  its exit parameter `s₁(s, ·)` is strictly increasing, and `δ₁ → 0` as `δ → 0`, `δ₁ → π` as
  `δ → π`, uniformly in `s`. This is the twist lift of the closed strip
  (`TauCeti.ConvexTable.isTwistLift_closedBilliardLift`) read on the open strip
  (`TauCeti.IsTwistLift.isOpenStripTwistLift`).
* for `k ≥ 2` it is a monotone twist map of the open strip in the coordinates `(s, δ)`
  (`TauCeti.ConvexTable.isMonotoneTwistMap_billiardLift`): a `C¹` diffeomorphism of the strip
  with `∂s₁/∂δ = L / sin δ₁ > 0` (`TauCeti.ConvexTable.deriv_exitParam_pos`).

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

private theorem zero_add_one_le (T : ConvexTable k ℓ) : (0 : WithTop ℕ∞) + 1 ≤ k := by
  simpa using (WithTop.coe_le_coe.2 T.one_le : ((1 : ℕ∞) : WithTop ℕ∞) ≤ k)

private theorem one_add_one_le (hk : 2 ≤ k) : (1 : WithTop ℕ∞) + 1 ≤ k := by
  simpa [one_add_one_eq_two] using (WithTop.coe_le_coe.2 hk : ((2 : ℕ∞) : WithTop ℕ∞) ≤ k)

/-- **The billiard lift as a homeomorphism of the open strip.** The billiard lift of a convex
table, as an open partial homeomorphism of the plane with source and target the open strip
`ℝ × (0, π)`, and inverse `(s, δ) ↦ (s₁ − ℓ, π − δ₁)`, `(s₁, δ₁) = F(s, π − δ)`. -/
def billiardLiftOpenPartialHomeomorph : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) where
  toFun := T.billiardLift
  invFun := T.billiardLiftInv
  source := univ ×ˢ Ioo 0 Real.pi
  target := univ ×ˢ Ioo 0 Real.pi
  map_source' := T.mapsTo_billiardLift
  map_target' := T.mapsTo_billiardLiftInv
  left_inv' _ hx := T.billiardLiftInv_billiardLift hx.2
  right_inv' _ hx := T.billiardLift_billiardLiftInv hx.2
  open_source := isOpen_univ.prod isOpen_Ioo
  open_target := isOpen_univ.prod isOpen_Ioo
  continuousOn_toFun := (T.contDiffOn_billiardLift (n := 0) (zero_add_one_le T)).continuousOn
  continuousOn_invFun := (T.contDiffOn_billiardLiftInv (n := 0) (zero_add_one_le T)).continuousOn

@[simp]
theorem coe_billiardLiftOpenPartialHomeomorph :
    ⇑T.billiardLiftOpenPartialHomeomorph = T.billiardLift :=
  (rfl)

@[simp]
theorem coe_billiardLiftOpenPartialHomeomorph_symm :
    ⇑T.billiardLiftOpenPartialHomeomorph.symm = T.billiardLiftInv :=
  (rfl)

@[simp]
theorem billiardLiftOpenPartialHomeomorph_source :
    T.billiardLiftOpenPartialHomeomorph.source = univ ×ˢ Ioo 0 Real.pi :=
  (rfl)

@[simp]
theorem billiardLiftOpenPartialHomeomorph_target :
    T.billiardLiftOpenPartialHomeomorph.target = univ ×ˢ Ioo 0 Real.pi :=
  (rfl)

/-- **The billiard lift is a twist lift of the open strip.** For every convex table the billiard
lift is a positive twist lift with period `ℓ` on the open strip `ℝ × (0, π)`: it commutes with the
deck translation, the exit parameter `s₁(s, ·)` is strictly increasing, and `δ₁` tends to `0` as
`δ` does and to `π` as `δ` does, uniformly in `s`. -/
theorem isOpenStripTwistLift_billiardLift :
    IsOpenStripTwistLift ℓ (Ioo 0 Real.pi) T.billiardLiftOpenPartialHomeomorph :=
  T.isTwistLift_closedBilliardLift.isOpenStripTwistLift Fact.out Real.pi_pos rfl rfl
    fun x _ hy => T.closedBilliardLift_of_mem_Ioo x hy

/-- On the strip, the derivative of the billiard lift in the direction `(0, 1)` has first
component `∂s₁/∂δ`, for a table of class `C²`. -/
theorem fderiv_billiardLift_apply_zero_one_fst (hk : 2 ≤ k) {s δ : ℝ}
    (hδ : δ ∈ Ioo 0 Real.pi) :
    (fderiv ℝ T.billiardLift (s, δ) (0, 1)).1 = deriv (T.exitParam s) δ := by
  have hd : DifferentiableAt ℝ T.billiardLift (s, δ) := by
    refine ((T.contDiffOn_billiardLift (n := 1) (one_add_one_le hk)).differentiableOn
      one_ne_zero).differentiableAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hδ⟩)
  have h : HasDerivAt (fun δ' => (T.billiardLift (s, δ')).1)
      (fderiv ℝ T.billiardLift (s, δ) (0, 1)).1 δ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt δ
      (hd.hasFDerivAt.comp_hasDerivAt δ (hasDerivAt_prodMk_right s δ))
  have he : (fun δ' => (T.billiardLift (s, δ')).1) =ᶠ[𝓝 δ] T.exitParam s := by
    filter_upwards [isOpen_Ioo.mem_nhds hδ] with δ' hδ'
    exact T.billiardLift_fst hδ'
  exact (h.congr_of_eventuallyEq he.symm).deriv.symm

/-- **The billiard map is a monotone twist map.** For a convex table of class `C^k`, `k ≥ 2`, the
billiard lift is a monotone twist map with period `ℓ` of the open strip `ℝ × (0, π)` in the
coordinates `(s, δ)`: a `C¹` diffeomorphism of the strip, a positive twist lift preserving both
ends, with `∂s₁/∂δ = L / sin δ₁ > 0` everywhere (Katok–Hasselblatt, Section 9.2). -/
theorem isMonotoneTwistMap_billiardLift (hk : 2 ≤ k) :
    IsMonotoneTwistMap ℓ (Ioo 0 Real.pi) T.billiardLiftOpenPartialHomeomorph where
  toIsOpenStripTwistLift := T.isOpenStripTwistLift_billiardLift
  contDiffOn := T.contDiffOn_billiardLift (n := 1) (one_add_one_le hk)
  contDiffOn_symm := T.contDiffOn_billiardLiftInv (n := 1) (one_add_one_le hk)
  fderiv_fst_pos p hp := by
    obtain ⟨s, δ⟩ := p
    rw [coe_billiardLiftOpenPartialHomeomorph, T.fderiv_billiardLift_apply_zero_one_fst hk hp.2]
    exact T.deriv_exitParam_pos hp.2

end ConvexTable

end TauCeti
