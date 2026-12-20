/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.SolutionMap
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete
public import TauCeti.NumericalAnalysis.Parabolic.Projection
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence
import TauCeti.Analysis.Semigroups.CauchyProblem.CompactInverse.Perturbation

/-!
# Semidiscrete error in terms of elliptic inverses

For a compact form pair, the homogeneous strong and semidiscrete equations give evolution
equations in the pivot space with the corresponding elliptic inverses. When the form is
nonnegative, the crossed endpoint pairing estimate gives reciprocity for projected initial
data and an error bound in terms of the operator norm of the inverse difference.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.2, pp. 43–44.
-/

public section

open ContinuousLinearMap Filter Set TauCeti.PDE
open scoped InnerProductSpace Topology

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : CompactFormPair ℝ V H} {S : Submodule ℝ V} {U Uh : H →L[ℝ] V}

/-- The pivot curve of a homogeneous strong solution, extended at zero by its given right limit,
is a continuous solution of the inverse equation `T x' + x = 0` at positive times,
where `T` is the pivot composition of the variational solution map. -/
theorem PDE.IsStrongSolution.inverseEvolution {u : ℝ → V} {v : H}
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u) (hU : P.IsSolutionMap ⊤ U)
    (hv : Tendsto (P.inclusion ∘ u) (𝓝[>] 0) (𝓝 v)) :
    let x := Function.update (P.inclusion ∘ u) 0 v
    ContinuousOn x (Ici 0) ∧ (∀ s > 0, DifferentiableAt ℝ x s) ∧
      ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0 := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [continuousOn_update_iff, Ici_sdiff_left]
    exact ⟨P.inclusion.continuous.comp_continuousOn hu.differentiableOn.continuousOn, fun _ ↦ hv⟩
  · have hder (s : ℝ) (hs : 0 < s) := by
      let hd := (hu.differentiableOn s hs).hasDerivWithinAt.hasDerivAt (Ioi_mem_nhds hs)
      exact (P.inclusion.hasFDerivAt.comp_hasDerivAt s hd).congr_of_eventuallyEq
        (f₁ := Function.update (P.inclusion ∘ u) 0 v) <| by
          filter_upwards [Ioi_mem_nhds hs] with r hr
          exact Function.update_of_ne (mem_Ioi.mp hr).ne' _ _
    refine ⟨fun s hs ↦ (hder s hs).differentiableAt, fun s hs ↦ ?_⟩
    rw [(hder s hs).deriv, Function.update_of_ne hs.ne', Function.comp_apply]
    simpa only [ContinuousLinearMap.comp_apply, map_zero] using
      hU.inclusion_comp_add_eq_of_equation Submodule.mem_top
        (f := 0) (fun w _ ↦ by simpa only [Pi.zero_apply] using hu.equation s hs w)

/-- The pivot curve of a homogeneous semidiscrete solution is continuous on nonnegative times
and satisfies the inverse equation `Tₕ x' + x = 0` at positive times, where `Tₕ` is the pivot
composition of the trial-space solution map. -/
theorem PDE.IsSemidiscreteSolution.inverseEvolution {u : ℝ → V}
    (hu : IsSemidiscreteSolution P.inclusion P.form S 0 u) (hU : P.IsSolutionMap S Uh) :
    ContinuousOn (P.inclusion ∘ u) (Ici 0) ∧ (∀ s > 0, DifferentiableAt ℝ (P.inclusion ∘ u) s) ∧
      ∀ s > 0, P.inclusion.comp Uh (deriv (P.inclusion ∘ u) s) + P.inclusion (u s) = 0 := by
  have hd (s : ℝ) (hs : 0 < s) := P.inclusion.hasFDerivAt.comp_hasDerivAt s
    ((hu.differentiableOn s hs.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hs))
  refine ⟨P.inclusion.continuous.comp_continuousOn hu.differentiableOn.continuousOn,
    fun s hs ↦ (hd s hs).differentiableAt, fun s hs ↦ ?_⟩
  rw [(hd s hs).deriv]
  simpa only [ContinuousLinearMap.comp_apply, map_zero] using
    hU.inclusion_comp_add_eq_of_equation (hu.mem_trial s hs.le)
      (f := 0) (fun w hw ↦ by simpa only [Pi.zero_apply] using hu.equation s hs.le w hw)

variable [CompleteSpace H]

/-- Reciprocity for homogeneous semidiscrete solutions initialized by pivot projection.
For a form nonnegative on the trial space, one can evolve either factor before pairing it
with the other factor's unprojected initial datum. -/
theorem inner_semidiscrete_eq_of_isPivotProjection (hUh : P.IsSolutionMap S Uh)
    (hpos : ∀ z ∈ S, 0 ≤ P.energy z)
    {uh yh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hyh : IsSemidiscreteSolution P.inclusion P.form S 0 yh)
    {v w : H} (hπ : IsPivotProjection P.inclusion S v (uh 0))
    (hp : IsPivotProjection P.inclusion S w (yh 0)) {t : ℝ} (ht : 0 < t) :
    ⟪P.inclusion (uh t), w⟫_ℝ = ⟪v, P.inclusion (yh t)⟫_ℝ := by
  have hThc := P.isCompactOperator.comp_clm Uh
  have hThp := hUh.isPositive_inclusion_comp hpos
  obtain ⟨hyc, hyd, hye⟩ := hyh.inverseEvolution hUh
  obtain ⟨huc, hud, hue⟩ := huh.inverseEvolution hUh
  have hsym := abs_inner_sub_inner_endpoints_le_of_apply_deriv_add_eq_zero
    hThc hThp hThc hThp huc hud hue hyc hyd hye ht
  simp only [sub_self, norm_zero, mul_zero, zero_mul, zero_div, abs_nonpos_iff, sub_eq_zero,
    Function.comp_apply] at hsym
  rw [real_inner_comm w (P.inclusion (uh t)), ← hp.inner_eq _ (huh.mem_trial t ht.le),
    real_inner_comm (P.inclusion (uh t)) (P.inclusion (yh 0))]
  rw [hsym, hπ.inner_eq _ (hyh.mem_trial t ht.le)]

private theorem abs_inner_semidiscrete_sub_le [FiniteDimensional ℝ S]
    (hU : P.IsSolutionMap ⊤ U) (hUh : P.IsSolutionMap S Uh)
    (hpos : ∀ z, 0 ≤ P.energy z)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : IsPivotProjection P.inclusion S (x 0) (uh 0)) (w : H) {t : ℝ} (ht : 0 < t) :
    |⟪P.inclusion (uh t) - x t, w⟫_ℝ| ≤
      (18 * ‖P.inclusion.comp Uh - P.inclusion.comp U‖ / t * ‖x 0‖) * ‖w‖ := by
  let T := P.inclusion.comp U
  let Th := P.inclusion.comp Uh
  have hTc : IsCompactOperator T := P.isCompactOperator.comp_clm U
  have hThc : IsCompactOperator Th := P.isCompactOperator.comp_clm Uh
  have hTp := hU.isPositive_inclusion_comp (fun z _ ↦ hpos z)
  have hThp := hUh.isPositive_inclusion_comp (fun z _ ↦ hpos z)
  obtain ⟨p, hp, -⟩ := existsUnique_isPivotProjection P.inclusion S
    (fun z _ hz ↦ P.injective (hz.trans (map_zero _).symm)) w
  obtain ⟨yh, hy0, hyh, -⟩ := exists_isSemidiscreteSolution_uniqueOn (A := P.form)
    (P.injective.injOn (s := S)) (f := 0) (by simpa only [Pi.zero_apply, map_zero] using
      continuousOn_const) hp.mem
  let y := P.inclusion ∘ yh
  obtain ⟨hyc, hyd, hye⟩ := hyh.inverseEvolution hUh
  have htest : ⟪P.inclusion (uh t), w⟫_ℝ = ⟪x 0, y t⟫_ℝ := by
    exact inner_semidiscrete_eq_of_isPivotProjection hUh (fun z _ ↦ hpos z) huh hyh hπ
      (hy0.symm ▸ hp) ht
  have hcross := abs_inner_sub_inner_endpoints_le_of_apply_deriv_add_eq_zero
    hTc hTp hThc hThp hxc hxd hxe hyc hyd hye ht
  have hyNorm : ‖y 0‖ ≤ ‖w‖ := by
    simpa only [y, Function.comp_apply, hy0] using norm_le_of_isPivotProjection hp
  have hdx : ‖deriv x t‖ ≤ ‖x 0‖ / t := by
    simpa [iteratedDeriv_one, div_eq_inv_mul] using
      (differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
        hTc hTp hxc hxd hxe 1 ht).2
  have hdef := hp.abs_inner_defect_le T Th (u := deriv x t)
    ⟨_, hUh.apply_mem _, ContinuousLinearMap.comp_apply _ _ _⟩
  have hxt : x t = -T (deriv x t) := eq_neg_of_add_eq_zero_right (hxe t ht)
  have hdef' : |⟪x t, y 0 - w⟫_ℝ| ≤ ‖T - Th‖ * (‖x 0‖ / t) * (2 * ‖w‖) := by
    rw [hxt, inner_neg_left, abs_neg]
    simp only [y, Function.comp_apply, hy0]
    exact hdef.trans (by gcongr)
  rw [inner_sub_left, htest]
  calc
    _ = |(⟪x 0, y t⟫_ℝ - ⟪x t, y 0⟫_ℝ) + ⟪x t, y 0 - w⟫_ℝ| := by
      rw [inner_sub_right]
      congr 1
      ring
    _ ≤ |⟪x t, y 0⟫_ℝ - ⟪x 0, y t⟫_ℝ| + |⟪x t, y 0 - w⟫_ℝ| := by
      rw [abs_sub_comm ⟪x t, y 0⟫_ℝ]
      exact abs_add_le _ _
    _ ≤ 16 * ‖T - Th‖ * ‖x 0‖ * ‖w‖ / t + ‖T - Th‖ * (‖x 0‖ / t) * (2 * ‖w‖) := by
      exact add_le_add (hcross.trans (by gcongr)) hdef'
    _ = _ := by rw [norm_sub_rev T Th]; dsimp only [T, Th]; ring

/-- For a nonnegative form with continuous and discrete solution maps, the homogeneous
semidiscrete evolution initialized by pivot projection differs from the exact inverse evolution
by at most `18 ‖Tₕ - T‖ ‖x 0‖ / t` in the pivot norm at positive time. -/
theorem norm_semidiscrete_sub_le [FiniteDimensional ℝ S]
    (hU : P.IsSolutionMap ⊤ U) (hUh : P.IsSolutionMap S Uh)
    (hpos : ∀ z, 0 ≤ P.energy z)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : IsPivotProjection P.inclusion S (x 0) (uh 0)) {t : ℝ} (ht : 0 < t) :
    ‖P.inclusion (uh t) - x t‖ ≤ 18 * ‖P.inclusion.comp Uh - P.inclusion.comp U‖ / t * ‖x 0‖ := by
  rw [← innerSL_apply_norm ℝ]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simpa only [innerSL_apply_apply, Real.norm_eq_abs] using
    abs_inner_semidiscrete_sub_le hU hUh hpos hxc hxd hxe huh hπ w ht

end TauCeti
