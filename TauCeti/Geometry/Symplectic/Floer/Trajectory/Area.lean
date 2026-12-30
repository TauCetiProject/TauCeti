/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.ModuliSpace
import TauCeti.Geometry.Symplectic.Floer.CylinderAction

/-!
# The symplectic area of a Floer trajectory

Let `(M, ω)` be a closed weakly exact manifold and `u : ℝ × ℝ → M` a Floer trajectory from the
one-periodic orbit `x₀` to the one-periodic orbit `x₁` of a time-dependent Hamiltonian `H`. The
energy of `u` is the drop `A_H(x₀) - A_H(x₁)` of the action. This file computes its symplectic area:
`∫ u^* ω = 𝒜(x₀) - 𝒜(x₁)`, where the cap area `𝒜(x)` is the integral of `ω` over any disc bounded by
the loop `x`. The Hamiltonian no longer enters, so the area vanishes for a trajectory between two
constant loops.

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

/-- **The area of a Floer trajectory.** On a closed weakly exact manifold the area `∫ u^* ω` of a
Floer trajectory `u` from `x₀` to `x₁` over `[-R, R] × [0, 1]` converges, as `R → ∞`, to the
difference of the cap areas of `x₀` and `x₁`. -/
theorem tendsto_rectangleIntegral (hu : IsFloerTrajectory ω H J x₀ x₁ u) (hω : ω.IsNondegenerate)
    (hωe : IsWeaklyExact ω.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ∀ α, ContDiffOn ℝ (⊤ : ℕ∞) (Floer.almostComplexInChartAt I α J)
      (univ ×ˢ (extChartAt I α).target))
    (hJper : Periodic J 1) (hJt : ∀ t x, (hω.symplecticFormAt x).Tames (J t x))
    (hJ₀ : ∀ t, ∃ J₀ : SmoothAlmostComplexStructure I M, ∀ x v, J t x v = J₀ x v) :
    Tendsto (fun R : ℝ ↦ rectangleIntegral ω.val u (-R, 0) (R, 1)) atTop
      (𝓝 (capArea ω.val x₀ - capArea ω.val x₁)) := by
  have hsm := hu.contMDiff hω hH hJ
  have hH₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) 1 (uncurry H) := hH.of_le (by simp)
  -- The Hamiltonian terms of the loops converge to those of the ends.
  obtain ⟨A, hA⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hH.continuous.continuousOn
  have hcont (s : ℝ) : Continuous fun t ↦ H t (u (s, t)) :=
    hH.continuous.comp (continuous_id.prodMk (hsm.continuous.comp (.prodMk_right s)))
  have hham {l : Filter ℝ} [l.IsCountablyGenerated] {x : ℝ → M}
      (h : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t))) :
      Tendsto (fun s ↦ ∫ t in 0..1, H t (u (s, t))) l (𝓝 (∫ t in 0..1, H t (x t))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ A)
      (.of_forall fun s ↦ (hcont s).aestronglyMeasurable) (.of_forall fun s ↦ ae_of_all _ ?_)
      intervalIntegrable_const (ae_of_all _ fun t _ ↦ ?_)
    · intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      exact hA (t, u (s, t)) ⟨Ioc_subset_Icc_self ht, mem_univ _⟩
    · exact (hH.continuous.tendsto (t, x t)).comp (tendsto_const_nhds.prodMk_nhds (h t))
  have hcap {l : Filter ℝ} [l.IsCountablyGenerated] {x : ℝ → M}
      (h : ∀ t, Tendsto (fun s ↦ u (s, t)) l (𝓝 (x t)))
      (hA : Tendsto (fun s ↦ contractibleLoopAction ω.val H fun t ↦ u (s, t)) l
        (𝓝 (contractibleLoopAction ω.val H x))) :
      Tendsto (fun s ↦ capArea ω.val fun t ↦ u (s, t)) l (𝓝 (capArea ω.val x)) := by
    simpa only [contractibleLoopAction_def, sub_add_cancel] using hA.add (hham h)
  have h₀ := hcap hu.tendsto_apply_atBot
    (hu.tendsto_contractibleLoopAction_atBot hω hωe hH hHper hJ hJper hJt hJ₀)
  have h₁ := hcap hu.tendsto_apply_atTop
    (hu.tendsto_contractibleLoopAction_atTop hω hωe hH hHper hJ hJper hJt hJ₀)
  refine ((h₀.comp tendsto_neg_atTop_atBot).sub h₁).congr'
    ((eventually_ge_atTop 0).mono fun R hR ↦ ?_)
  -- Both energy identities compute the energy over `[-R, R] × [0, 1]`.
  obtain ⟨w, hw⟩ := hu.exists_isCap_apply hω hH hJ R
  have hR' : -R ≤ R := by linarith
  have h := (hω.integral_floerEnergyDensity_cylindrical hH₁ hu.contMDiff_one hR').symm.trans
    (hω.integral_floerEnergyDensity_eq_contractibleLoopAction_sub hωe hH₁ (hsm.of_le (by simp))
      (fun z ↦ hu.apply_add_one z.1 z.2) hR' hw)
  simp only [contractibleLoopAction_def] at h
  simp only [Function.comp_apply]
  linarith

end TauCeti.SmoothTwoForm.IsFloerTrajectory
