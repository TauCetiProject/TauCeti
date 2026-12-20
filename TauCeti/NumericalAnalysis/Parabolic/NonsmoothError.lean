/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Parabolic.EllipticInverse
public import TauCeti.Analysis.PDE.Parabolic.Galerkin.Semidiscrete
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence
import TauCeti.Analysis.Semigroups.CauchyProblem.CompactInverse.Perturbation

/-!
# Semidiscrete heat error for square-integrable initial data

For projected `L²` initial data, approximation order two and adjoint `H²` regularity,
the semidiscrete error is bounded by `C h² / (t + h²) ‖v‖` at positive times on a bounded
open set of positive dimension. The spatial operator estimate bounds the difference of
the exact and discrete elliptic inverses. Positive-time smoothing and a backward trial
solution transfer this bound to the evolution. Contractivity supplies the bound for
short times.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.2, pp. 43–44.
-/

public section

open Bornology ContinuousLinearMap Filter MeasureTheory Set TopologicalSpace TauCeti.PDE
open scoped InnerProductSpace Topology

namespace TauCeti

section

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : CompactFormPair ℝ V H} {S : Submodule ℝ V} {U Uh : H →L[ℝ] V}
  {α : ℝ} (hα : 0 < α) (hcoer : ∀ w, α * ‖w‖ ^ 2 ≤ P.energy w)

include hα hcoer in
private theorem strongSolution_inverseEvolution {u : ℝ → V} {v : H} (hU : P.IsSolutionMap ⊤ U)
    (hu : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u)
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
      hU.inclusion_comp_add_eq_of_equation hα (fun w _ ↦ hcoer w) Submodule.mem_top
        (f := 0) (fun w _ ↦ by simpa only [Pi.zero_apply] using hu.equation s hs w)

include hα hcoer in
private theorem semidiscreteSolution_inverseEvolution {u : ℝ → V} (hU : P.IsSolutionMap S Uh)
    (hu : IsSemidiscreteSolution P.inclusion P.form S 0 u) :
    ContinuousOn (P.inclusion ∘ u) (Ici 0) ∧ (∀ s > 0, DifferentiableAt ℝ (P.inclusion ∘ u) s) ∧
      ∀ s > 0, P.inclusion.comp Uh (deriv (P.inclusion ∘ u) s) + P.inclusion (u s) = 0 := by
  have hd (s : ℝ) (hs : 0 < s) := P.inclusion.hasFDerivAt.comp_hasDerivAt s
    ((hu.differentiableOn s hs.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hs))
  refine ⟨P.inclusion.continuous.comp_continuousOn hu.differentiableOn.continuousOn,
    fun s hs ↦ (hd s hs).differentiableAt, fun s hs ↦ ?_⟩
  rw [(hd s hs).deriv]
  simpa only [ContinuousLinearMap.comp_apply, map_zero] using
    hU.inclusion_comp_add_eq_of_equation hα (fun w _ ↦ hcoer w) (hu.mem_trial s hs.le)
      (f := 0) (fun w hw ↦ by simpa only [Pi.zero_apply] using hu.equation s hs.le w hw)

private theorem abs_inner_pivot_defect_le {u v : H} (T Th : H →L[ℝ] H) {p : V}
    (hp : IsPivotProjection P.inclusion S v p)
    (horth : ∃ z ∈ S, Th u = P.inclusion z) :
    |⟪T u, P.inclusion p - v⟫_ℝ| ≤ ‖T - Th‖ * ‖u‖ * (2 * ‖v‖) := by
  obtain ⟨z, hz, hzEq⟩ := horth
  have he : ⟪Th u, P.inclusion p - v⟫_ℝ = 0 := by
    rw [hzEq, real_inner_comm (P.inclusion p - v) (P.inclusion z)]
    exact hp.inner_sub_eq_zero hz
  have hn : ‖P.inclusion p - v‖ ≤ 2 * ‖v‖ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_le_of_isPivotProjection hp) _)
  rw [← sub_zero ⟪T u, P.inclusion p - v⟫_ℝ, ← he, ← inner_sub_left, ← sub_apply]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul ((T - Th).le_opNorm _) hn (norm_nonneg _) (by positivity))

variable [CompleteSpace H]

include hα hcoer in
private theorem inner_semidiscrete_eq_of_isPivotProjection (hUh : P.IsSolutionMap S Uh)
    {uh yh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hyh : IsSemidiscreteSolution P.inclusion P.form S 0 yh)
    {v w : H} (hπ : IsPivotProjection P.inclusion S v (uh 0))
    (hp : IsPivotProjection P.inclusion S w (yh 0)) {t : ℝ} (ht : 0 < t) :
    ⟪P.inclusion (uh t), w⟫_ℝ = ⟪v, P.inclusion (yh t)⟫_ℝ := by
  have hThc := P.isCompactOperator.comp_clm Uh
  have hThp := hUh.isPositive_inclusion_comp (fun z _ ↦
    (by positivity : 0 ≤ α * ‖z‖ ^ 2).trans (hcoer z))
  obtain ⟨hyc, hyd, hye⟩ := semidiscreteSolution_inverseEvolution hα hcoer hUh hyh
  obtain ⟨huc, hud, hue⟩ := semidiscreteSolution_inverseEvolution hα hcoer hUh huh
  have hsym := abs_inner_sub_inner_endpoints_le_of_apply_deriv_add_eq_zero
    hThc hThp hThc hThp huc hud hue hyc hyd hye ht
  simp only [sub_self, norm_zero, mul_zero, zero_mul, zero_div, abs_nonpos_iff, sub_eq_zero,
    Function.comp_apply] at hsym
  rw [real_inner_comm w (P.inclusion (uh t)), ← hp.inner_eq _ (huh.mem_trial t ht.le),
    real_inner_comm (P.inclusion (uh t)) (P.inclusion (yh 0))]
  rw [hsym, hπ.inner_eq _ (hyh.mem_trial t ht.le)]

include hα hcoer in
private theorem abs_inner_semidiscrete_sub_le [FiniteDimensional ℝ S]
    (hU : P.IsSolutionMap ⊤ U) (hUh : P.IsSolutionMap S Uh)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : IsPivotProjection P.inclusion S (x 0) (uh 0)) (w : H) {t : ℝ} (ht : 0 < t) :
    |⟪P.inclusion (uh t) - x t, w⟫_ℝ| ≤
      (18 * ‖P.inclusion.comp Uh - P.inclusion.comp U‖ / t * ‖x 0‖) * ‖w‖ := by
  have hpos (z : V) : 0 ≤ P.energy z := (by positivity : 0 ≤ α * ‖z‖ ^ 2).trans (hcoer z)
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
  obtain ⟨hyc, hyd, hye⟩ := semidiscreteSolution_inverseEvolution hα hcoer hUh hyh
  have htest : ⟪P.inclusion (uh t), w⟫_ℝ = ⟪x 0, y t⟫_ℝ := by
    exact inner_semidiscrete_eq_of_isPivotProjection hα hcoer hUh huh hyh hπ
      (hy0.symm ▸ hp) ht
  have hcross := abs_inner_sub_inner_endpoints_le_of_apply_deriv_add_eq_zero
    hTc hTp hThc hThp hxc hxd hxe hyc hyd hye ht
  have hyNorm : ‖y 0‖ ≤ ‖w‖ := by
    simpa only [y, Function.comp_apply, hy0] using norm_le_of_isPivotProjection hp
  have hdx : ‖deriv x t‖ ≤ ‖x 0‖ / t := by
    simpa [iteratedDeriv_one, div_eq_inv_mul] using
      (differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
        hTc hTp hxc hxd hxe 1 ht).2
  have hdef := abs_inner_pivot_defect_le T Th hp (u := deriv x t)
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

include hα hcoer in
private theorem norm_semidiscrete_sub_le [FiniteDimensional ℝ S]
    (hU : P.IsSolutionMap ⊤ U) (hUh : P.IsSolutionMap S Uh)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : IsPivotProjection P.inclusion S (x 0) (uh 0)) {t : ℝ} (ht : 0 < t) :
    ‖P.inclusion (uh t) - x t‖ ≤ 18 * ‖P.inclusion.comp Uh - P.inclusion.comp U‖ / t * ‖x 0‖ := by
  by_cases hz : ‖P.inclusion (uh t) - x t‖ = 0
  · rw [hz]; positivity
  have h := abs_inner_semidiscrete_sub_le hα hcoer hU hUh hxc hxd hxe huh hπ
    (P.inclusion (uh t) - x t) ht
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), pow_two] at h
  exact le_of_mul_le_mul_right h ((norm_nonneg _).lt_of_ne' hz)

end

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {d : ℕ} [NeZero d] {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- On a bounded open set of positive dimension with adjoint `H²` regularity, a trial family of
approximation order two gives the nonsmooth-data semidiscrete error bound
`C' h² / (t + h²) ‖v‖` for `0 < h < 1` and `t > 0`. The exact homogeneous heat solution
has right limit `v` in `L²(Ω)`, and the finite-dimensional Galerkin solution starts at the
`L²` projection of `v`. -/
theorem exists_nonsmooth_error_le (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω 2 C S)
    (hfin : ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1,
      ∀ (v : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
        (u uh : ℝ → W1p0 volume Ω 2),
      IsStrongSolution W1p0.valueL (dirichletFormH1L0 Ω) 0 (Ioi 0) u →
      Tendsto (W1p0.valueL ∘ u) (𝓝[>] 0) (𝓝 v) →
      IsSemidiscreteSolution W1p0.valueL (dirichletFormH1L0 Ω) (S h) 0 uh →
      IsPivotProjection W1p0.valueL (S h) v (uh 0) →
      ∀ t > 0, ‖W1p0.valueL (uh t - u t)‖ ≤ C' * h ^ 2 / (t + h ^ 2) * ‖v‖ := by
  obtain ⟨K, hK, hKbound⟩ := exists_norm_sub_ellipticInverse_le hΩ hreg hS
  let P := dirichletLaplacianFormPair hΩ
  have hB : IsCoercive P.form := by
    simpa only [P, dirichletLaplacianFormPair_form] using isCoercive_dirichletFormH1L0 hΩ
  have hs := hB
  obtain ⟨α, hα, h⟩ := hs
  have hc (w : W1p0 volume Ω 2) : α * ‖w‖ ^ 2 ≤ P.energy w := by
    simpa only [CompactFormPair.energy_def, RCLike.re_to_real, pow_two, mul_assoc] using h w
  refine ⟨18 * K + 2, by positivity, fun h hh v u uh hu hv huh hπ t ht ↦ ?_⟩
  let := hfin h hh
  obtain ⟨Uh, hUh, -⟩ := P.existsUnique_isSolutionMap hα (fun w _ ↦ hc w)
    (Submodule.isClosed_of_finiteDimensional (S h))
  let U := hB.formSolutionMap P.inclusion
  have hU : P.IsSolutionMap ⊤ U := P.isSolutionMap_top_formSolutionMap hB
  let x := Function.update (P.inclusion ∘ u) 0 v
  have hx0 : x 0 = v := Function.update_self ..
  have hxt : x t = P.inclusion (u t) := Function.update_of_ne ht.ne' _ _
  have hinc : P.inclusion = W1p0.valueL := dirichletLaplacianFormPair_inclusion hΩ
  have hform : P.form = dirichletFormH1L0 Ω := dirichletLaplacianFormPair_form hΩ
  have hu' : IsStrongSolution P.inclusion P.form 0 (Ioi 0) u := by simpa only [hinc, hform] using hu
  have huh' : IsSemidiscreteSolution P.inclusion P.form (S h) 0 uh := by
    simpa only [hinc, hform] using huh
  have hπ' : IsPivotProjection P.inclusion (S h) (x 0) (uh 0) := by
    simpa only [hinc, hx0] using hπ
  obtain ⟨hxc, hxd, hxe⟩ := strongSolution_inverseEvolution hα hc hU hu'
    (by simpa only [hinc] using hv)
  have hlong := norm_semidiscrete_sub_le (x := x) hα hc hU hUh hxc hxd hxe huh' hπ' ht
  rw [hx0, hxt, hinc] at hlong
  have hlong' : ‖W1p0.valueL (uh t - u t)‖ * t ≤ 18 * K * h ^ 2 * ‖v‖ := by
    rw [map_sub, ← le_div_iff₀ ht]
    refine hlong.trans ?_
    calc
      _ ≤ 18 * (K * h ^ 2) / t * ‖v‖ := by gcongr; exact hKbound h hh hU hUh
      _ = _ := by ring
  have hshort : ‖W1p0.valueL (uh t - u t)‖ ≤ 2 * ‖v‖ := by
    have hpos (z : W1p0 volume Ω 2) : 0 ≤ P.energy z :=
      (by positivity : 0 ≤ α * ‖z‖ ^ 2).trans (hc z)
    have hxn := norm_le_of_apply_deriv_add_eq_zero (x := x)
      (P.isCompactOperator.comp_clm U)
      (hU.isPositive_inclusion_comp (fun w _ ↦ hpos w)) hxc hxd hxe ht.le
    obtain ⟨hcc, hd, he⟩ := semidiscreteSolution_inverseEvolution hα hc hUh huh'
    have hun := norm_le_of_apply_deriv_add_eq_zero
      (P.isCompactOperator.comp_clm Uh)
      (hUh.isPositive_inclusion_comp (fun w _ ↦ hpos w)) hcc hd he ht.le
    simp only [hxt, hx0, hinc] at hxn
    simp only [Function.comp_apply, hinc] at hun
    rw [map_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hun.trans (norm_le_of_isPivotProjection hπ)) hxn)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < t + h ^ 2), mul_add]
  exact (add_le_add hlong' (mul_le_mul_of_nonneg_right hshort (sq_nonneg h))).trans_eq (by ring)

end TauCeti
