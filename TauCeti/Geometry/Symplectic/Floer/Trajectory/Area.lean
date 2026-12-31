/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.CylinderAction
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The symplectic area of a Floer trajectory

Let `(M, ω)` be a closed weakly exact symplectic manifold, `H` a smooth time-dependent Hamiltonian
and `J_t` a smooth family of almost complex structures tamed by `ω`, both of period one in `t`. Let
`u : ℝ × ℝ → M` be a Floer trajectory of `H` and `J` from the one-periodic orbit `x₀` to the
one-periodic orbit `x₁`. The energy of `u` is the drop `A_H(x₀) - A_H(x₁)` of the action. This file
computes its symplectic area: `∫ u^* ω = 𝒜(x₀) - 𝒜(x₁)`, where the cap area `𝒜(x)` is the integral
of `ω` over any disc bounded by the loop `x`. The Hamiltonian no longer enters, so the area vanishes
for a trajectory between two constant loops.

The area density `ω(∂ₛu, ∂ₜu)` has no sign, and the area over the cylinder is taken as the limit of
the areas over `[-R, R] × [0, 1]`.

## Main results

* `TauCeti.SmoothTwoForm.IsFloerTrajectory.tendsto_rectangleIntegral`: the area of a Floer
  trajectory is the difference of the cap areas of its ends.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1 (the energy identity).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsFloerTrajectory

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {x₀ x₁ : ℝ → M} {u : ℝ × ℝ → M}

/-- **The area of a Floer trajectory.** Let `ω` be a nondegenerate weakly exact two-form on a closed
manifold, `H` a smooth Hamiltonian and `J_t` a smooth family of almost complex structures tamed by
`ω`, both of period one in `t`. The area `∫ u^* ω` of a Floer trajectory `u` from `x₀` to `x₁` over
`[-R, R] × [0, 1]` converges, as `R → ∞`, to the difference of the cap areas of `x₀` and `x₁`. -/
theorem tendsto_rectangleIntegral (hu : IsFloerTrajectory ω H J x₀ x₁ u) (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x)) :
    Tendsto (fun R : ℝ ↦ rectangleIntegral ω.val u (-R, 0) (R, 1)) atTop
      (𝓝 (capArea ω.val x₀ - capArea ω.val x₁)) := by
  have hsm := hu.contMDiff hω hH hJ
  have hJ₀ := Floer.exists_smoothAlmostComplexStructure_apply_eq hJ
  -- The Hamiltonian terms of the loops converge to those of the ends.
  obtain ⟨A, hA⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hH.continuous.continuousOn
  have hcap {l : Filter ℝ} [l.IsCountablyGenerated] {x : ℝ → M}
      (h : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t)))
      (hact : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) l
        (𝓝 (contractibleLoopAction ω.val H x))) :
      Tendsto (fun s ↦ capArea ω.val fun t ↦ u (s, t)) l (𝓝 (capArea ω.val x)) := by
    have hham := tendsto_intervalIntegral_comp_of_tendsto_of_norm_le hH.continuous
      (y := fun s t ↦ u (s, t)) (t₁ := 0) (t₂ := 1)
      (.of_forall fun s ↦ (hsm.continuous.comp (.prodMk_right s)).continuousOn)
      (.of_forall fun s t ht ↦ hA (t, u (s, t))
        ⟨Ioc_subset_Icc_self (uIoc_of_le (zero_le_one (α := ℝ)) ▸ ht), mem_univ _⟩)
      fun t _ ↦ h t
    simpa only [contractibleLoopAction_def, sub_add_cancel, uncurry_apply_pair] using
      hact.add hham
  have h₀ := hcap hu.tendsto_apply_atBot
    (hu.tendsto_contractibleLoopAction_atBot hω hωe hH hHper hJ hJper hJt hJ₀)
  have h₁ := hcap hu.tendsto_apply_atTop
    (hu.tendsto_contractibleLoopAction_atTop hω hωe hH hHper hJ hJper hJt hJ₀)
  refine ((h₀.comp tendsto_neg_atTop_atBot).sub h₁).congr' (.of_forall fun R ↦ ?_)
  -- The restriction of `u` to `[-R, R] × ℝ` is a cylinder between the loops at `-R` and `R`.
  have hω₀ : IsSmoothForm I 0 ω.val := ω.isSmoothForm.of_le (by simp)
  obtain ⟨w, hw⟩ := hu.exists_isCap_apply hω hH hJ R
  have h := hωe.capArea_eq_rectangleIntegral_add hω₀
    (isLoopCylinder_comp_prodMap (hsm.of_le (by simp)) (fun z ↦ hu.apply_add_one z.1 z.2) (-R) R)
    hw
  rw [rectangleIntegral_comp_prodMap_affine hω₀ hu.contMDiff_one (-R) R 0 1] at h
  simp only [Function.comp_apply]
  linarith

end TauCeti.SmoothTwoForm.IsFloerTrajectory
