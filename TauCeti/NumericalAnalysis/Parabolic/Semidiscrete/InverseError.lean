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

For smooth initial data `x(0) = T g`, `TauCeti.norm_semidiscrete_sub_le_sqrt_six_mul` bounds the
same error by `√6 ‖Tₕ - T‖ ‖g‖` at all nonnegative times, without the factor `1 / t`. The error
`e` solves the error equation `Tₕ e' + e = (T - Tₕ) x'` with `Tₕ e(0) = 0`, and the time-weighted
energy estimate `TauCeti.mul_norm_sq_le_of_errorEquation` applies, because `‖x'(s)‖ ≤ ‖g‖` and
`‖x''(s)‖ ≤ ‖g‖ / s`
(`ContinuousLinearMap.norm_iteratedDeriv_succ_le_of_apply_deriv_add_eq_zero_of_eq_apply`).

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Theorem 3.2, pp. 43–44, for the nonsmooth bound, and Lemma 3.4, p. 42, with the proof of
  Theorem 3.1, p. 41, for the smooth bound.
-/

public section

open ContinuousLinearMap MeasureTheory Set TauCeti.PDE
open scoped InnerProductSpace Topology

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

/-- The pivot projection defect `j p - x` of a pivot projection `p` of `x` is annihilated by the
discrete solution operator `Tₕ`, the pivot composition of the trial-space solution map. -/
private theorem inclusion_comp_apply_sub_eq_zero (hUh : P.IsSolutionMap S Uh) {y : H} {p : V}
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S y p) :
    P.inclusion.comp Uh (P.inclusion p - y) = 0 := by
  have h0 : 0 = Uh (P.inclusion p - y) := hUh.eq_apply_of_mem S.zero_mem fun v hv ↦ by
    have h := hπ.inner_eq hv
    rw [ContinuousLinearMap.coe_coe] at h
    rw [map_zero, zero_apply, inner_sub_left, h, sub_self]
  rw [ContinuousLinearMap.comp_apply, ← h0, map_zero]

variable [CompleteSpace H]

/-- Smoothing of an inverse evolution `T x' + x = 0` from `x 0 = T g`: at positive times
`‖x'(s)‖ ≤ ‖g‖`, `x'` is differentiable, and `s ‖x''(s)‖ ≤ ‖g‖`. -/
private theorem deriv_bounds_of_eq_apply {T : H →L[ℝ] H} (hTc : IsCompactOperator T)
    (hT : T.IsPositive) {x : ℝ → H} (hxc : ContinuousOn x (Ici 0))
    (hxd : ∀ s > 0, DifferentiableAt ℝ x s) (hxe : ∀ s > 0, T (deriv x s) + x s = 0) {g : H}
    (hg : x 0 = T g) {s : ℝ} (hs : 0 < s) :
    ‖deriv x s‖ ≤ ‖g‖ ∧ DifferentiableAt ℝ (deriv x) s ∧ s * ‖deriv (deriv x) s‖ ≤ ‖g‖ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [zero_add, iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one,
      one_mul] using
      norm_iteratedDeriv_succ_le_of_apply_deriv_add_eq_zero_of_eq_apply hTc hT hxc hxd hxe hg 0 hs
  · simpa only [iteratedDeriv_one] using
      (differentiableAt_iteratedDeriv_and_norm_le_of_apply_deriv_add_eq_zero hTc hT hxc hxd hxe 1
        hs).1
  · have h := norm_iteratedDeriv_succ_le_of_apply_deriv_add_eq_zero_of_eq_apply hTc hT hxc hxd
      hxe hg 1 hs
    rwa [iteratedDeriv_succ, iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, pow_one,
      one_div, inv_mul_eq_div, le_div_iff₀' hs] at h

/-- The smooth-data semidiscrete error bound at positive times, in squared form. -/
private theorem norm_sq_semidiscrete_sub_le (hU : P.IsSolutionMap ⊤ U) (hUh : P.IsSolutionMap S Uh)
    (hpos : ∀ z, 0 ≤ P.energy z)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {g : H} (hg : x 0 = P.inclusion.comp U g)
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S (x 0) (uh 0)) {t : ℝ}
    (ht : 0 < t) :
    ‖P.inclusion (uh t) - x t‖ ^ 2 ≤
      6 * (‖P.inclusion.comp Uh - P.inclusion.comp U‖ * ‖g‖) ^ 2 := by
  set T := P.inclusion.comp U
  set Th := P.inclusion.comp Uh
  have hTc : IsCompactOperator T := P.isCompactOperator.comp_clm U
  have hTp := hU.isPositive_inclusion_comp (fun z _ ↦ hpos z)
  have hThp := hUh.isPositive_inclusion_comp (fun z _ ↦ hpos z)
  obtain ⟨hyc, hyd, hye⟩ := huh.continuousOn_and_apply_deriv_add_eq hUh
  simp only [Pi.zero_apply, map_zero] at hye
  have hd1 {s : ℝ} (hs : 0 < s) := (deriv_bounds_of_eq_apply hTc hTp hxc hxd hxe hg hs).1
  have hdd {s : ℝ} (hs : 0 < s) := (deriv_bounds_of_eq_apply hTc hTp hxc hxd hxe hg hs).2.1
  have hd2 {s : ℝ} (hs : 0 < s) := (deriv_bounds_of_eq_apply hTc hTp hxc hxd hxe hg hs).2.2
  -- The error equation `Tₕ e' + e = ρ` with `ρ = (T - Tₕ) x'`.
  let e : ℝ → H := fun s ↦ P.inclusion (uh s) - x s
  let ρ : ℝ → H := fun s ↦ (T - Th) (deriv x s)
  have hed (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ e s := (hyd s hs).sub (hxd s hs)
  have hρd (s : ℝ) (hs : 0 < s) : DifferentiableAt ℝ ρ s :=
    (T - Th).differentiableAt.comp s (hdd hs)
  have hρ' {s : ℝ} (hs : 0 < s) : deriv ρ s = (T - Th) (deriv (deriv x) s) :=
    ((T - Th).hasFDerivAt.comp_hasDerivAt s (hdd hs).hasDerivAt).deriv
  have heq (s : ℝ) (hs : 0 < s) : Th (deriv e s) + e s = ρ s := by
    have hde : deriv e s = deriv (P.inclusion ∘ uh) s - deriv x s :=
      deriv_sub (hyd s hs) (hxd s hs)
    simp only [hde, map_sub, e, ρ, sub_apply]
    rw [eq_neg_of_add_eq_zero_left (hye s hs), eq_neg_of_add_eq_zero_right (hxe s hs)]
    abel
  -- The forcing and its time-weighted derivative are bounded by `‖Tₕ - T‖ ‖g‖`.
  have hρt : ‖ρ t‖ ≤ ‖Th - T‖ * ‖g‖ :=
    ((T - Th).le_opNorm _).trans (by rw [norm_sub_rev]; gcongr; exact hd1 ht)
  have hge (s : ℝ) (hs : s ∈ Ioo 0 t) : s ^ 2 * ‖deriv ρ s‖ ^ 2 ≤ (‖Th - T‖ * ‖g‖) ^ 2 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg hs.1.le (norm_nonneg _)) ?_ 2
    rw [hρ' hs.1]
    calc
      _ ≤ s * (‖Th - T‖ * ‖deriv (deriv x) s‖) := by
        rw [norm_sub_rev Th T]
        exact mul_le_mul_of_nonneg_left ((T - Th).le_opNorm _) hs.1.le
      _ = ‖Th - T‖ * (s * ‖deriv (deriv x) s‖) := by ring
      _ ≤ ‖Th - T‖ * ‖g‖ := mul_le_mul_of_nonneg_left (hd2 hs.1) (norm_nonneg _)
  have hmain := mul_norm_sq_le_of_errorEquation hThp.isSymmetric hThp.inner_nonneg_left
    ((hyc.sub hxc) 0 self_mem_Ici) hed hρd heq (inclusion_comp_apply_sub_eq_zero hUh hπ) ht
    integrableOn_const hge
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, Pi.sub_apply,
    Function.comp_apply] at hmain
  have hρt2 : ‖ρ t‖ ^ 2 ≤ (‖Th - T‖ * ‖g‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hρt 2
  refine le_of_mul_le_mul_left ?_ ht
  nlinarith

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

/-- **Semidiscrete error for smooth initial data.** For a nonnegative form with continuous and
discrete solution maps `U` and `Uₕ`, and a complete pivot space, let `x` solve the exact inverse
evolution `T x' + x = 0` from smooth data `x 0 = T g`, where `T` and `Tₕ` are the pivot
compositions of `U` and `Uₕ`. Then the homogeneous semidiscrete evolution initialized by pivot
projection of `x 0` differs from `x` by at most `√6 ‖Tₕ - T‖ ‖g‖` in the pivot norm at every
nonnegative time. For the heat equation `T` is the inverse of the Dirichlet Laplacian and
`g = -Δ(x 0)`. -/
theorem norm_semidiscrete_sub_le_sqrt_six_mul
    (hU : P.IsSolutionMap ⊤ U) (hUh : P.IsSolutionMap S Uh) (hpos : ∀ z, 0 ≤ P.energy z)
    {x : ℝ → H} (hxc : ContinuousOn x (Ici 0)) (hxd : ∀ s > 0, DifferentiableAt ℝ x s)
    (hxe : ∀ s > 0, P.inclusion.comp U (deriv x s) + x s = 0)
    {g : H} (hg : x 0 = P.inclusion.comp U g)
    {uh : ℝ → V} (huh : IsSemidiscreteSolution P.inclusion P.form S 0 uh)
    (hπ : PDE.IsPivotProjection (P.inclusion : V →ₗ[ℝ] H) S (x 0) (uh 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖P.inclusion (uh t) - x t‖ ≤
      √6 * ‖P.inclusion.comp Uh - P.inclusion.comp U‖ * ‖g‖ := by
  have hpos' {s : ℝ} (hs : 0 < s) :
      ‖P.inclusion (uh s) - x s‖ ≤ √6 * ‖P.inclusion.comp Uh - P.inclusion.comp U‖ * ‖g‖ := by
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_assoc, mul_pow,
      Real.sq_sqrt (by norm_num)]
    exact norm_sq_semidiscrete_sub_le hU hUh hpos hxc hxd hxe hg huh hπ hs
  rcases ht.lt_or_eq with ht | rfl
  · exact hpos' ht
  -- At time zero, pass to the limit from positive times.
  have hlim : Filter.Tendsto (fun s ↦ ‖P.inclusion (uh s) - x s‖) (𝓝[>] 0)
      (𝓝 ‖P.inclusion (uh 0) - x 0‖) :=
    ((((P.inclusion.continuous.comp_continuousOn huh.differentiableOn.continuousOn).sub hxc) 0
      self_mem_Ici).mono Ioi_subset_Ici_self).norm
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ hpos' hs)

end TauCeti
