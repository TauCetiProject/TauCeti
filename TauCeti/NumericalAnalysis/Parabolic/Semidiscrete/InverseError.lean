/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Galerkin.InverseEvolution
import TauCeti.Analysis.InnerProductSpace.Variational.CompactFormPair.NormConvergence
import TauCeti.Analysis.Semigroups.CauchyProblem.CompactInverse.Perturbation
import TauCeti.NumericalAnalysis.Parabolic.ErrorEquation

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

If the initial value is `x(0) = T g`, `TauCeti.norm_semidiscrete_sub_le_of_eq_apply` bounds the
error by `3 ‖Tₕ - T‖ ‖g‖`, uniformly in `t ≥ 0` and for any trial space with a solution map. The
error solves `Tₕ e' + e = (T - Tₕ) x'` with `Tₕ e(0) = 0`, and the smoothing bounds
`‖x'(t)‖ ≤ ‖g‖`, `t ‖x''(t)‖ ≤ ‖g‖` control the right-hand side in
`TauCeti.mul_norm_sq_le_of_errorEquation`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.1, p. 41, Lemma 3.3, p. 41, Lemma 3.4, p. 42, and Theorem 3.2, pp. 43–44.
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

/-- The defect `ρ = (T - Tₕ) x'` of a solution of `T x' + x = 0` starting at `T g`, in the equation
with `Tₕ` in place of `T`: it is differentiable at positive times, and both `‖ρ(s)‖` and
`s ‖ρ'(s)‖` are at most `‖T - Tₕ‖ ‖g‖`. -/
private theorem differentiableAt_defect_and_norm_le {T : H →L[ℝ] H} (Th : H →L[ℝ] H)
    (hTc : IsCompactOperator T) (hTp : T.IsPositive) {x : ℝ → H} (hxc : ContinuousOn x (Ici 0))
    (hxd : ∀ s > 0, DifferentiableAt ℝ x s) (hxe : ∀ s > 0, T (deriv x s) + x s = 0)
    {g : H} (hg : x 0 = T g) {s : ℝ} (hs : 0 < s) :
    DifferentiableAt ℝ (fun r ↦ (T - Th) (deriv x r)) s ∧
      ‖(T - Th) (deriv x s)‖ ≤ ‖T - Th‖ * ‖g‖ ∧
      s * ‖deriv (fun r ↦ (T - Th) (deriv x r)) s‖ ≤ ‖T - Th‖ * ‖g‖ := by
  have hdd : DifferentiableAt ℝ (deriv x) s := by
    simpa only [iteratedDeriv_one] using
      (differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero
        hTc hTp hxc hxd hxe 1 hs).1
  have hρ := (T - Th).hasFDerivAt.comp_hasDerivAt s hdd.hasDerivAt
  have h (n : ℕ) := norm_iteratedDeriv_succ_le_of_apply_deriv_add_eq_zero
    hTc hTp hxc hxd hxe hg n hs
  have h1 : ‖deriv (deriv x) s‖ ≤ s⁻¹ * ‖g‖ := by
    simpa [iteratedDeriv_succ, iteratedDeriv_zero] using h 1
  refine ⟨hρ.differentiableAt, (T - Th).le_opNorm_of_le (by simpa [iteratedDeriv_one] using h 0),
    ?_⟩
  calc
    _ ≤ s * (‖T - Th‖ * (s⁻¹ * ‖g‖)) :=
      mul_le_mul_of_nonneg_left (hρ.deriv ▸ (T - Th).le_opNorm_of_le h1) hs.le
    _ = _ := by field_simp

/-- **Smooth initial data.** For a nonnegative form with continuous and discrete solution maps and
a complete pivot space, let the exact inverse evolution start at `x 0 = T g`, where `T` is the
pivot composition of the continuous solution map. Then the homogeneous semidiscrete evolution
initialized by pivot projection of `x 0` differs from it by at most `3 ‖Tₕ - T‖ ‖g‖` in the pivot
norm, uniformly in nonnegative time. -/
theorem norm_semidiscrete_sub_le_of_eq_apply
    (hU : P.IsSolutionMap ⊤ U) (hUh : P.IsSolutionMap S Uh)
    (hpos : ∀ z, 0 ≤ P.energy z)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {g : H} (hg : x 0 = P.inclusion (U g))
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S (x 0) (uh 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖P.inclusion (uh t) - x t‖ ≤ 3 * ‖P.inclusion.comp Uh - P.inclusion.comp U‖ * ‖g‖ := by
  let T := P.inclusion.comp U
  let Th := P.inclusion.comp Uh
  let y := P.inclusion ∘ uh
  have hThp := hUh.isPositive_inclusion_comp (fun z _ ↦ hpos z)
  obtain ⟨hyc, hyd, hye⟩ := huh.continuousOn_and_apply_deriv_add_eq hUh
  simp only [Pi.zero_apply, map_zero] at hye
  have hec : ContinuousOn (y - x) (Ici 0) := hyc.sub hxc
  have hρ (s : ℝ) (hs : 0 < s) := differentiableAt_defect_and_norm_le Th
    (P.isCompactOperator.comp_clm U) (hU.isPositive_inclusion_comp fun z _ ↦ hpos z)
    hxc hxd hxe hg hs
  have heq (s : ℝ) (hs : 0 < s) :
      Th (deriv (y - x) s) + (y - x) s = (T - Th) (deriv x s) := by
    rw [deriv_sub (hyd s hs) (hxd s hs), map_sub, Pi.sub_apply, sub_apply,
      eq_neg_of_add_eq_zero_left (hye s hs), eq_neg_of_add_eq_zero_left (hxe s hs)]
    simp only [y, Function.comp_apply]
    abel
  have h0 : Th ((y - x) 0) = 0 := by
    have h := hUh.eq_apply_of_mem S.zero_mem (f := (y - x) 0) fun v hv ↦ by
      rw [map_zero, zero_apply, Pi.sub_apply, inner_sub_left, eq_comm, sub_eq_zero]
      exact hπ.inner_eq hv
    simp only [Th, ContinuousLinearMap.comp_apply, ← h, map_zero]
  have hbound (s : ℝ) (hs : 0 < s) : ‖(y - x) s‖ ≤ 3 * (‖T - Th‖ * ‖g‖) := by
    have h := mul_norm_sq_le_of_errorEquation hThp.isSymmetric hThp.inner_nonneg_left
      (hec 0 self_mem_Ici) (fun s hs ↦ (hyd s hs).sub (hxd s hs)) (fun s hs ↦ (hρ s hs).1)
      heq h0 hs (integrableOn_const (C := (‖T - Th‖ * ‖g‖) ^ 2) measure_Ioc_lt_top.ne)
      fun r hr ↦ by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hr.1.le (norm_nonneg _)) (hρ r hr.1).2.2 2
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    have h' := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hρ s hs).2.1 2) hs.le
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (le_of_mul_le_mul_left ?_ hs)
    nlinarith [mul_nonneg hs.le (sq_nonneg (‖T - Th‖ * ‖g‖))]
  rw [norm_sub_rev (P.inclusion.comp Uh), mul_assoc]
  obtain rfl | ht := ht.eq_or_lt
  · exact le_of_tendsto ((hec 0 self_mem_Ici).mono Ioi_subset_Ici_self).norm
      (eventually_mem_nhdsWithin.mono hbound)
  · exact hbound t ht

end TauCeti
