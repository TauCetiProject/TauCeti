/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ChordLength
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Dynamics.Billiard.ConvexTable.Smooth
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.Topology.Order.OrderClosed

/-!
# Exactness of the billiard ball map of a convex table

Let `γ` be a convex table of perimeter `ℓ`, with billiard lift `F(s, δ) = (s₁, δ₁)`
(`TauCeti.ConvexTable.billiardLift`) and chord length `L(s, s₁) = |γ(s₁) − γ(s)|`
(`TauCeti.ConvexTable.chordLength`). Along the graph of the lift, the chord length is a primitive
of `cos δ₁ ds₁ − cos δ ds`:

* `dL = cos δ₁ ds₁ − cos δ ds` at `(s, F₁(s, δ))`
  (`TauCeti.ConvexTable.hasFDerivAt_chordLength_billiardLift`), for every table of class `C¹`;
* `∂_δ (L(s, F₁(s, δ))) = cos δ₁ ∂_δ F₁` (`TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam`),
  for every table of class `C¹`;
* `∂_s (L(s, F₁(s, δ))) = cos δ₁ ∂_s F₁ − cos δ` whenever `F₁(·, δ)` is differentiable at `s`
  (`TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam_left`). For a table of class `C²` it is
  differentiable there by `TauCeti.ConvexTable.contDiffOn_billiardLift`;
* The determinant formula `det DF(s, δ) = sin δ / sin δ₁` for a table of class `C²`
  (`TauCeti.ConvexTable.det_fderiv_billiardLift`) holds on the strip `0 < δ < π`.

Here `F₁(s, δ)` is the exit parameter `TauCeti.ConvexTable.exitParam s δ`, which is the first
coordinate of the lift on the strip `0 < δ < π` (`TauCeti.ConvexTable.billiardLift_fst`): the
generating function of the billiard map is `−L`. For tables of class `C²`, the same identity in the
coordinates `(s, v)`, `v = cos δ`, as the differential of the chord length of a state and as
`B^*(v ds) − v ds = dℓ`, is `TauCeti.StrictConvexBilliardTable.hasFDerivAt_chordLength` and
`TauCeti.StrictConvexBilliardTable.realPlaneYDx_compContinuousLinearMap_fderiv_nextCollision_sub`.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set Filter Topology

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- **The differential of the chord length along the graph of the lift**:
`dL = cos δ₁ ds₁ − cos δ ds` at `(s, F₁(s, δ))` on the strip `0 < δ < π`, for every table of
class `C¹`. -/
theorem hasFDerivAt_chordLength_billiardLift {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasFDerivAt (fun q : ℝ × ℝ => T.chordLength q.1 q.2)
      (Real.cos (T.billiardLift (s, δ)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ -
        Real.cos δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, (T.billiardLift (s, δ)).1) := by
  set s₁ := (T.billiardLift (s, δ)).1
  have hL := (T.differentiableAt_chordLength (p := (s, s₁))
    (T.billiardLift_fst_mem_Ioo hδ)).hasFDerivAt
  set L' := fderiv ℝ (fun q : ℝ × ℝ => T.chordLength q.1 q.2) (s, s₁)
  -- The partial derivatives of `L` at `(s, s₁)` are `−cos δ` and `cos δ₁`.
  have h₁ : L' (1, 0) = -Real.cos δ := by
    have h := hL.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s s₁))
    exact h.unique (T.hasDerivAt_chordLength_left (s := s) hδ)
  have h₂ : L' (0, 1) = Real.cos (T.billiardLift (s, δ)).2 := by
    have h := hL.comp_hasDerivAt s₁ ((hasDerivAt_const s₁ s).prodMk (hasDerivAt_id s₁))
    exact h.unique (T.hasDerivAt_chordLength_right (s := s) hδ)
  convert hL using 1
  refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
  have hv : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [hv]
  simp only [map_add, map_smul, h₁, h₂]
  simp

/-- **Exactness in the angle.** `∂_δ (L(s, F₁(s, δ))) = cos δ₁ ∂_δ F₁` on the strip `0 < δ < π`,
for every table of class `C¹`, where `∂_δ F₁ = |γ(s₁) − γ(s)| / sin δ₁`
(`TauCeti.ConvexTable.hasDerivAt_exitParam`). -/
theorem hasDerivAt_chordLength_exitParam {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun δ' => T.chordLength s (T.exitParam s δ'))
      (Real.cos (T.billiardLift (s, δ)).2 *
        (‖T (T.billiardLift (s, δ)).1 - T s‖ / Real.sin (T.billiardLift (s, δ)).2)) δ := by
  have hL := T.hasDerivAt_chordLength_right (s := s) hδ
  rw [T.billiardLift_fst hδ] at hL
  exact hL.comp δ (T.hasDerivAt_exitParam hδ)

/-- **Exactness in the base point.** If the exit parameter `F₁(·, δ)` has derivative `d` at `s`,
then `∂_s (L(s, F₁(s, δ))) = cos δ₁ d − cos δ`. -/
theorem hasDerivAt_chordLength_exitParam_left {s δ d : ℝ} (hδ : δ ∈ Ioo 0 Real.pi)
    (hd : HasDerivAt (fun s' => T.exitParam s' δ) d s) :
    HasDerivAt (fun s' => T.chordLength s' (T.exitParam s' δ))
      (Real.cos (T.billiardLift (s, δ)).2 * d - Real.cos δ) s := by
  have hL := T.hasFDerivAt_chordLength_billiardLift (s := s) hδ
  rw [T.billiardLift_fst hδ] at hL
  have h := hL.comp_hasDerivAt s ((hasDerivAt_id s).prodMk hd)
  rw [show (Real.cos (T.billiardLift (s, δ)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ -
    Real.cos δ • ContinuousLinearMap.fst ℝ ℝ ℝ) (1, d) =
      Real.cos (T.billiardLift (s, δ)).2 * d - Real.cos δ by simp] at h
  exact h

/-- On the strip `0 < δ < π` the Jacobian of the billiard lift of a `C²` table
is `sin δ / sin δ₁`, where `δ₁` is the outgoing angle (Bialy–Mironov, Section 2). -/
theorem det_fderiv_billiardLift (hk : 2 ≤ k) {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    (fderiv ℝ T.billiardLift (s, δ)).det = Real.sin δ / Real.sin (T.billiardLift (s, δ)).2 := by
  set x : ℝ × ℝ := (s, δ)
  have hx : univ ×ˢ Ioo 0 Real.pi ∈ 𝓝 x :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hδ⟩
  let G (q : ℝ × ℝ) := (q.1, (T.billiardLift q).1)
  let L (q : ℝ × ℝ) := T.chordLength q.1 q.2
  set D := fderiv ℝ T.billiardLift x
  have hk₂ : (1 + 1 : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by
    rw [one_add_one_eq_two]
    exact WithTop.coe_le_coe.mpr hk
  have hF := T.contDiffOn_billiardLift (n := 1) hk₂
  have hD := ((hF.contDiffAt hx).differentiableAt one_ne_zero).hasFDerivAt
  have hL : ContDiffAt ℝ (1 + 1) L (G x) :=
    (T.contDiffOn_chordLength.of_le hk₂).contDiffAt <|
      (isOpen_setOf_mem_Ioo_add ℓ).mem_nhds (T.billiardLift_fst_mem_Ioo hδ)
  set H := fderiv ℝ (fderiv ℝ L) (G x)
  have hH : HasFDerivAt (fderiv ℝ L) H (G x) :=
    (hL.fderiv_right_succ.differentiableAt one_ne_zero).hasFDerivAt
  have hEq : (fun q => fderiv ℝ L (G q)) =ᶠ[𝓝 x] fun q =>
      Real.cos (T.billiardLift q).2 • ContinuousLinearMap.snd ℝ ℝ ℝ -
        Real.cos q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    filter_upwards [hx] with q hq
    exact (T.hasFDerivAt_chordLength_billiardLift hq.2).fderiv
  have hChain := (hH.comp x (hasFDerivAt_fst.prodMk hD.fst)).congr_of_eventuallyEq hEq.symm
  have hCos := (hD.snd.cos.smul_const (ContinuousLinearMap.snd ℝ ℝ ℝ)).sub
    (hasFDerivAt_snd.cos.smul_const (ContinuousLinearMap.fst ℝ ℝ ℝ))
  have hEval (v w : ℝ × ℝ) : H (v.1, (D v).1) w =
      (-Real.sin (T.billiardLift x).2 * (D v).2) * w.2 + Real.sin δ * v.2 * w.1 := by
    have h := congr($(hChain.unique hCos) v w)
    simpa [sub_eq_add_neg, mul_assoc] using h
  -- Compare the Hessian on the two images under the derivative of the chord graph.
  have h₁ := hEval (1, 0) (0, (D (0, 1)).1)
  have h₂ := hEval (0, 1) (1, (D (1, 0)).1)
  rw [(hL.isSymmSndFDerivAt (by simp [one_add_one_eq_two])).eq _ _] at h₁
  rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd,
    eq_div_iff (Real.sin_pos_of_mem_Ioo (T.billiardLift_snd_mem_Ioo (s := s) hδ)).ne']
  linear_combination h₂ - h₁

end ConvexTable

end TauCeti
