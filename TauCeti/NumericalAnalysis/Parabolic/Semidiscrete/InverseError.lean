/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.InverseEvolution
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence
import TauCeti.Analysis.Semigroups.CauchyProblem.CompactInverse.Perturbation

/-!
# Semidiscrete error in terms of elliptic inverses

For a nonnegative form, `TauCeti.norm_semidiscrete_sub_le_two_mul` bounds the error by
`2 ‖x(0)‖` at all nonnegative times using contractivity.

For a compact form pair with a complete pivot space, a finite-dimensional trial space and a
nonnegative form, `TauCeti.norm_semidiscrete_sub_le` bounds the error of the homogeneous
semidiscrete solution with pivot-projected initial data by `18 ‖Tₕ - T‖ ‖x(0)‖ / t`, where `T`
and `Tₕ` are the pivot compositions of the solution maps on the whole space and on the trial
space. The proof combines the pivot equations of
`TauCeti.PDE.IsSemidiscreteSolution.continuousOn_and_apply_deriv_add_eq`, the reciprocity
`TauCeti.PDE.inner_semidiscrete_eq_of_isPivotProjection` and the crossed endpoint pairing
estimate `ContinuousLinearMap.abs_inner_sub_inner_endpoints_le_of_apply_deriv_add_eq_zero`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.2, pp. 43–44.
-/

public section

open ContinuousLinearMap MeasureTheory Set TauCeti.PDE
open scoped InnerProductSpace

namespace TauCeti

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P : CompactFormPair ℝ V H} {S : Submodule ℝ V} {U Uh : H →L[ℝ] V}

/-- For a nonnegative form, the homogeneous semidiscrete solution initialized by pivot projection
of `x 0` differs from the exact inverse evolution `x` by at most `2 ‖x 0‖` in the pivot norm at
every nonnegative time. -/
theorem norm_semidiscrete_sub_le_two_mul
    (hU : P.IsSolutionMap ⊤ U) (hpos : ∀ z, 0 ≤ P.energy z)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S (x 0) (uh 0)) {t : ℝ}
    (ht : 0 ≤ t) : ‖P.inclusion (uh t) - x t‖ ≤ 2 * ‖x 0‖ := by
  have hxn := norm_le_of_apply_deriv_add_eq_zero
    (hU.isPositive_inclusion_comp fun w _ ↦ hpos w).inner_nonneg_left hxc hxd hxe ht
  have hun := huh.enorm_le_exp_mul_add_lintegral (lam := 0) (fun χ _ ↦ by
    simpa only [zero_mul, CompactFormPair.energy_def, RCLike.re_to_real] using hpos χ) ht
  simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul, Pi.zero_apply,
    eNorm_zero, mul_zero, lintegral_zero, add_zero, eNorm_le_iff_norm_le] at hun
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hun.trans (by
    simpa only [ContinuousLinearMap.coe_coe] using PDE.norm_le_of_isPivotProjection hπ)) hxn)

variable [CompleteSpace H]

private theorem abs_inner_semidiscrete_sub_le [FiniteDimensional ℝ S]
    (hU : P.IsSolutionMap ⊤ U) (hUh : P.IsSolutionMap S Uh)
    (hpos : ∀ z, 0 ≤ P.energy z)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S (x 0) (uh 0)) (w : H) {t : ℝ}
    (ht : 0 < t) :
    |⟪P.inclusion (uh t) - x t, w⟫_ℝ| ≤
      (18 * ‖P.inclusion.comp Uh - P.inclusion.comp U‖ / t * ‖x 0‖) * ‖w‖ := by
  let T := P.inclusion.comp U
  let Th := P.inclusion.comp Uh
  have hTc : IsCompactOperator T := P.isCompactOperator.comp_clm U
  have hThc : IsCompactOperator Th := P.isCompactOperator.comp_clm Uh
  have hTp := hU.isPositive_inclusion_comp (fun z _ ↦ hpos z)
  have hThp := hUh.isPositive_inclusion_comp (fun z _ ↦ hpos z)
  obtain ⟨p, hp, -⟩ := PDE.existsUnique_isPivotProjection
    (ι := (P.inclusion : V →ₗ[ℝ] H)) (S := S) P.injective.injOn w
  obtain ⟨yh, hy0, hyh, -⟩ := exists_isSemidiscreteSolution_uniqueOn (A := P.form)
    (P.injective.injOn (s := S)) (f := 0) (by simpa only [Pi.zero_apply, map_zero] using
      continuousOn_const) hp.mem
  let y := P.inclusion ∘ yh
  obtain ⟨hyc, hyd, hye⟩ := hyh.continuousOn_and_apply_deriv_add_eq hUh
  simp only [Pi.zero_apply, map_zero] at hye
  have htest : ⟪P.inclusion (uh t), w⟫_ℝ = ⟪x 0, y t⟫_ℝ :=
    PDE.inner_semidiscrete_eq_of_isPivotProjection
      (fun u _ v _ ↦ by simpa only [star_trivial] using P.hermitian u v) huh hyh hπ
      (hy0.symm ▸ hp) ht.le
  have hcross := abs_inner_sub_inner_endpoints_le_of_apply_deriv_add_eq_zero
    hTc hTp hThc hThp hxc hxd hxe hyc hyd hye ht
  have hyNorm : ‖y 0‖ ≤ ‖w‖ := by
    simpa only [y, Function.comp_apply, hy0, ContinuousLinearMap.coe_coe] using
      PDE.norm_le_of_isPivotProjection hp
  have hdx : ‖deriv x t‖ ≤ ‖x 0‖ / t := by
    simpa [iteratedDeriv_one, div_eq_inv_mul] using
      (differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
        hTc hTp hxc hxd hxe 1 ht).2
  have hdef := hp.norm_inner_defect_le T Th (u := deriv x t)
    ⟨_, hUh.apply_mem _, ContinuousLinearMap.comp_apply _ _ _⟩
  rw [Real.norm_eq_abs] at hdef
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

/-- For a nonnegative form with continuous and discrete solution maps, on a finite-dimensional
trial space and with a complete pivot space, the homogeneous semidiscrete evolution initialized
by pivot projection differs from the exact inverse evolution by at most `18 ‖Tₕ - T‖ ‖x 0‖ / t`
in the pivot norm at positive time. -/
theorem norm_semidiscrete_sub_le [FiniteDimensional ℝ S]
    (hU : P.IsSolutionMap ⊤ U) (hUh : P.IsSolutionMap S Uh)
    (hpos : ∀ z, 0 ≤ P.energy z)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S (x 0) (uh 0)) {t : ℝ} (ht : 0 < t) :
    ‖P.inclusion (uh t) - x t‖ ≤ 18 * ‖P.inclusion.comp Uh - P.inclusion.comp U‖ / t * ‖x 0‖ := by
  rw [← innerSL_apply_norm ℝ]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  simpa only [innerSL_apply_apply, Real.norm_eq_abs] using
    abs_inner_semidiscrete_sub_le hU hUh hpos hxc hxd hxe huh hπ w ht

end TauCeti
