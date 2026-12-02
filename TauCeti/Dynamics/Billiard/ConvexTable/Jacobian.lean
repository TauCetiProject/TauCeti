/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.Smooth
public import TauCeti.Dynamics.Billiard.Measure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# The Jacobian of the billiard ball map of a convex table

Let `γ` be a convex table of class `C^k`, `k ≥ 2`, with billiard lift `F(s, δ) = (s₁, δ₁)`
(`TauCeti.ConvexTable.billiardLift`). On the open strip `0 < δ < π` the lift is differentiable
with Jacobian determinant

`det DF(s, δ) = sin δ / sin δ₁`

(`TauCeti.ConvexTable.exists_hasFDerivAt_billiardLift_det`). The lift is the next-collision map
`B` of the underlying strictly convex billiard table read through `Ψ(s, δ) = (s, cos δ)` and
`(t, w) ↦ (t, arccos w)` (`TauCeti.ConvexTable.billiardLift_eq_nextCollision`); `B` has Jacobian
determinant `1` (`TauCeti.StrictConvexBilliardTable.exists_hasFDerivAt_nextCollision_det_eq_one`),
`det DΨ(s, δ) = -sin δ` and the inverse change of coordinates contributes `-1 / sin δ₁`.

So `F` multiplies `dδ ds` by `sin δ / sin δ₁` and preserves `sin δ dδ ds`.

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

/-- **The Jacobian of the billiard lift.** For a table of class `C²`, the billiard lift is
differentiable at every state `(s, δ)` of the open strip, with Jacobian determinant
`det DF(s, δ) = sin δ / sin δ₁`, where `δ₁ = F₂(s, δ)`. -/
theorem exists_hasFDerivAt_billiardLift_det (hk : 2 ≤ k) {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, HasFDerivAt T.billiardLift L (s, δ) ∧
      L.det = Real.sin δ / Real.sin (T.billiardLift (s, δ)).2 := by
  set χ := T.toStrictConvexBilliardTable
  have hχ : ContDiff ℝ 2 χ := by
    simpa [χ] using T.contDiff.of_le (WithTop.coe_le_coe.2 hk)
  have hc : Real.cos δ ∈ Ioo (-1) 1 := Real.mapsTo_cos_Ioo hδ
  have hδ₁ := T.billiardLift_snd_mem_Ioo (s := s) hδ
  set δ₁ := (T.billiardLift (s, δ)).2
  set w := χ.nextTangential s (Real.cos δ)
  have hw : w = Real.cos δ₁ := (T.cos_billiardLift_snd hδ).symm
  have hw' : w ∈ Ioo (-1) 1 := χ.nextTangential_mem_Ioo hc
  -- The three factors and their derivatives.
  obtain ⟨LB, hLB, hdetB⟩ :=
    χ.exists_hasFDerivAt_nextCollision_det_eq_one hχ (x := (s, Real.cos δ)) hc
  have hΨ : HasFDerivAt (fun p : ℝ × ℝ => (p.1, Real.cos p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((-Real.sin δ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, δ) := by
    refine hasFDerivAt_fst.prodMk ?_
    have h := (Real.hasDerivAt_cos δ).comp_hasFDerivAt (s, δ)
      (hasFDerivAt_snd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, δ))
    exact h
  set a := -(1 / √(1 - w ^ 2))
  have hΦ : HasFDerivAt (fun q : ℝ × ℝ => (q.1, Real.arccos q.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (χ.nextCollision (s, Real.cos δ)) := by
    refine hasFDerivAt_fst.prodMk ?_
    have hpt : (χ.nextCollision (s, Real.cos δ)).2 = w := by
      simp [StrictConvexBilliardTable.nextCollision_apply, w]
    have harc : HasDerivAt Real.arccos a (χ.nextCollision (s, Real.cos δ)).2 := by
      rw [hpt]
      exact Real.hasDerivAt_arccos hw'.1.ne' hw'.2.ne
    exact harc.comp_hasFDerivAt (χ.nextCollision (s, Real.cos δ))
      (hasFDerivAt_snd : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) (χ.nextCollision (s, Real.cos δ)))
  have hcomp := hΦ.comp (s, δ) (hLB.comp (s, δ) hΨ)
  refine ⟨_, hcomp.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(isOpen_univ.prod isOpen_Ioo).mem_nhds (⟨mem_univ s, hδ⟩ :
      (s, δ) ∈ (univ : Set ℝ) ×ˢ Ioo 0 Real.pi)] with p hp
    rw [T.billiardLift_eq_nextCollision hp.2]
    simp [StrictConvexBilliardTable.nextCollision_apply, χ]
  · have hsin : √(1 - w ^ 2) = Real.sin δ₁ := by
      rw [hw, ← Real.sin_arccos, Real.arccos_cos hδ₁.1.le hδ₁.2.le]
    have hs₁ := Real.sin_pos_of_pos_of_lt_pi hδ₁.1 hδ₁.2
    have hdet : ∀ c : ℝ, ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (c • ContinuousLinearMap.snd ℝ ℝ ℝ)).det = c := by
      intro c
      rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd]
      simp
    have hmul : ∀ f g : ℝ × ℝ →L[ℝ] ℝ × ℝ, (f.comp g).det = f.det * g.det := fun f g =>
      LinearMap.det_comp (f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (g : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
    rw [hmul, hmul, hdet, hdet, hdetB]
    simp only [a]
    rw [hsin]
    field_simp

end ConvexTable

end TauCeti
