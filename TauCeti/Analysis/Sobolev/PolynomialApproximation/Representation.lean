/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedGradient.Contraction
public import TauCeti.Analysis.Sobolev.PolynomialApproximation.Wkp
public import TauCeti.MeasureTheory.Integral.RieszPotential.Bounded
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.Join
import TauCeti.Analysis.Convex.Star
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Exponent
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin
import TauCeti.Analysis.Sobolev.Wkp.Polynomial

/-!
# Sobolev integral representation formula for `u - Q^m u`

This file develops the Sobolev integral representation formula expressing the remainder `u - Q^m u`
of the averaged Taylor polynomial `TauCeti.averagedTaylorPolynomialLp` on an open set `Ω`
star-convex with respect to a ball `Metric.ball x₀ ρ` containing `tsupport φ`
(with `∫ φ = 1`), as a weakly singular integral operator applied to the `(m + 1)`-st weak
derivative:

`(u - Q^m u)(x) = ∫ z in Ω, sobolevRepresentationKernel φ m x z (D^{m+1} u z) ∂μ`,

where
`sobolevRepresentationKernel φ m x z = ((m!)⁻¹ * sobolevRepresentationScalarKernel φ x z) •`
`IteratedGradient.fullContractL m (x - z)`
and
`sobolevRepresentationScalarKernel φ x z =`
`∫ s in Set.Ioc 0 1, s ^ (-(finrank ℝ E : ℝ) - 1) * φ (x + s⁻¹ • (z - x))`.

## Main declarations

* `TauCeti.sobolevRepresentationScalarKernel`: radial weight
  `∫₀¹ s^{-n-1} φ(x + s⁻¹(z - x)) ds`.
* `TauCeti.sobolevRepresentationKernel`: operator-valued Sobolev representation kernel
  `E → E → IteratedGradient E m →L[ℝ] ℝ`.
* `TauCeti.stronglyMeasurable_uncurry_sobolevRepresentationKernel`,
  `TauCeti.aestronglyMeasurable_uncurry_sobolevRepresentationKernel`: joint strong measurability
  of the kernel.
* `TauCeti.norm_sobolevRepresentationKernel_le`,
  `TauCeti.norm_sobolevRepresentationKernel_le_of_diam_le`,
  `TauCeti.norm_sobolevRepresentationKernel_normed_ballBump_le`: Riesz kernel bounds
  `‖sobolevRepresentationKernel φ m x z‖ ≤ C * ‖x - z‖ ^ (m + 1 - n)`, including the
  uniform chunkiness bound independent of `ρ` and `diam Ω`.
* `TauCeti.sub_integral_taylorPolynomial_eq_setIntegral_sobolevRepresentationKernel`: the
  representation formula for `ContDiffOn ℝ (m + 1) f Ω` functions.
* `TauCeti.sub_averagedTaylorPolynomialLp_value_ae_eq_setIntegral_sobolevRepresentationKernel` and
  `TauCeti.sub_averagedTaylorPolynomialLp_normed_ballBump_value_ae_eq_setIntegral`: the Sobolev
  representation formula for all `u : Wkp μ Ω p (m + 1)` (`1 ≤ p ≤ ∞`) on bounded
  star-convex domains.

## References

* Susanne C. Brenner and L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  3rd ed., Springer (2008), Chapter 4, §4.2 (Lemma 4.2.8 / Proposition 4.2.8).
* V. G. Maz'ya, *Sobolev Spaces*, 2nd ed., Springer (2011), §1.1.10.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal

namespace TauCeti

/-! ### Representation kernels: definitions and support properties -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radial weight `∫ s in (0, 1], s ^ (-n - 1) * φ (x + s⁻¹ • (z - x))` in the Sobolev
representation kernel, where `n = Module.finrank ℝ E`. On the diagonal `z = x`, the integral may
diverge when `φ x ≠ 0` and defaults to `0` under Bochner integration. -/
def sobolevRepresentationScalarKernel (φ : E → ℝ) (x z : E) : ℝ :=
  ∫ s in Ioc (0 : ℝ) 1, s ^ (-(Module.finrank ℝ E : ℝ) - 1) * φ (x + s⁻¹ • (z - x))

theorem sobolevRepresentationScalarKernel_def (φ : E → ℝ) (x z : E) :
    sobolevRepresentationScalarKernel φ x z =
      ∫ s in Ioc (0 : ℝ) 1,
        s ^ (-(Module.finrank ℝ E : ℝ) - 1) * φ (x + s⁻¹ • (z - x)) := by
  rw [sobolevRepresentationScalarKernel]

/-- If `z` does not belong to `convexHull ℝ (insert x (tsupport φ))`, then the integrand of
`sobolevRepresentationScalarKernel φ x z` vanishes for every `s ∈ (0, 1]`. -/
theorem sobolevRepresentationScalarKernel_eq_zero_of_notMem_convexHull {φ : E → ℝ} {x z : E}
    (hz : z ∉ convexHull ℝ (insert x (tsupport φ))) :
    sobolevRepresentationScalarKernel φ x z = 0 := by
  rw [sobolevRepresentationScalarKernel_def]
  refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
  have hzero : φ (x + s⁻¹ • (z - x)) = 0 := by
    by_contra hne
    have hy : x + s⁻¹ • (z - x) ∈ tsupport φ :=
      subset_tsupport φ (Function.mem_support.2 hne)
    have hmem : z ∈ convexHull ℝ (insert x (tsupport φ)) := by
      have hz_eq : z = (1 - s) • x + s • (x + s⁻¹ • (z - x)) := by
        rw [smul_add, smul_smul, mul_inv_cancel₀ hs.1.ne', one_smul]
        module
      rw [hz_eq]
      exact (convex_convexHull ℝ (insert x (tsupport φ)))
        (subset_convexHull ℝ _ (mem_insert _ _))
        (subset_convexHull ℝ _ (mem_insert_of_mem _ hy))
        (sub_nonneg.2 hs.2) hs.1.le (sub_add_cancel 1 s)
    exact hz hmem
  rw [hzero, mul_zero]

/-- On a domain `Ω` star-convex with respect to `ball x₀ ρ` containing `tsupport φ`, the scalar
kernel at `x ∈ Ω` vanishes for every `z ∉ Ω`. -/
theorem sobolevRepresentationScalarKernel_eq_zero_of_notMem_of_forall_starConvex
    {Ω : Set E} {φ : E → ℝ} {x x₀ : E} {ρ : ℝ} (hx : x ∈ Ω)
    (hsupp : tsupport φ ⊆ ball x₀ ρ) (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω) {z : E}
    (hz : z ∉ Ω) :
    sobolevRepresentationScalarKernel φ x z = 0 := by
  refine sobolevRepresentationScalarKernel_eq_zero_of_notMem_convexHull fun hmem => hz ?_
  have hsub :
      convexHull ℝ (insert x (tsupport φ)) ⊆ convexHull ℝ (insert x (ball x₀ ρ)) :=
    convexHull_mono (insert_subset_insert hsupp)
  exact Convex.convexHull_insert_subset_of_forall_starConvex (convex_ball x₀ ρ) hx hstar
    (hsub hmem)

end Kernel

section KernelInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Sobolev representation kernel** of order `m` associated with cutoff `φ`:
`k(x, z) = (m!)⁻¹ * sobolevRepresentationScalarKernel φ x z • fullContractL m (x - z)`.
It maps `IteratedGradient E m` linearly to `ℝ` and vanishes identically on the diagonal
`x = z`. -/
def sobolevRepresentationKernel (φ : E → ℝ) (m : ℕ) (x z : E) :
    IteratedGradient E m →L[ℝ] ℝ :=
  ((m.factorial : ℝ)⁻¹ * sobolevRepresentationScalarKernel φ x z) •
    IteratedGradient.fullContractL m (x - z)

theorem sobolevRepresentationKernel_def (φ : E → ℝ) (m : ℕ) (x z : E) :
    sobolevRepresentationKernel φ m x z =
      ((m.factorial : ℝ)⁻¹ * sobolevRepresentationScalarKernel φ x z) •
        IteratedGradient.fullContractL m (x - z) := by
  rw [sobolevRepresentationKernel]

@[simp]
theorem sobolevRepresentationKernel_self (φ : E → ℝ) (m : ℕ) (x : E) :
    sobolevRepresentationKernel φ m x x = 0 := by
  simp [sobolevRepresentationKernel_def]

theorem sobolevRepresentationKernel_eq_zero_of_subsingleton [Subsingleton E]
    (φ : E → ℝ) (m : ℕ) (x z : E) :
    sobolevRepresentationKernel φ m x z = 0 := by
  rw [Subsingleton.elim z x, sobolevRepresentationKernel_self]

theorem sobolevRepresentationKernel_eq_zero_of_notMem_convexHull {φ : E → ℝ} (m : ℕ)
    {x z : E} (hz : z ∉ convexHull ℝ (insert x (tsupport φ))) :
    sobolevRepresentationKernel φ m x z = 0 := by
  rw [sobolevRepresentationKernel_def,
    sobolevRepresentationScalarKernel_eq_zero_of_notMem_convexHull hz, mul_zero, zero_smul]

theorem sobolevRepresentationKernel_eq_zero_of_notMem_of_forall_starConvex
    {Ω : Set E} {φ : E → ℝ} (m : ℕ) {x x₀ : E} {ρ : ℝ} (hx : x ∈ Ω)
    (hsupp : tsupport φ ⊆ ball x₀ ρ) (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω)
    {z : E} (hz : z ∉ Ω) :
    sobolevRepresentationKernel φ m x z = 0 := by
  rw [sobolevRepresentationKernel_def,
    sobolevRepresentationScalarKernel_eq_zero_of_notMem_of_forall_starConvex hx hsupp hstar hz,
    mul_zero, zero_smul]

end KernelInnerProduct

/-! ### Measurability, scalar integrability, and Riesz kernel bounds -/

section Bounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Joint strong measurability of `(x, z) ↦ sobolevRepresentationScalarKernel φ x z`. -/
theorem stronglyMeasurable_uncurry_sobolevRepresentationScalarKernel {φ : E → ℝ}
    (hφ : Continuous φ) :
    StronglyMeasurable (Function.uncurry (sobolevRepresentationScalarKernel φ)) := by
  let F : (E × E) × ℝ → ℝ := fun q =>
    q.2 ^ (-(Module.finrank ℝ E : ℝ) - 1) * φ (q.1.1 + q.2⁻¹ • (q.1.2 - q.1.1))
  have hFm : Measurable F := by fun_prop
  have heq : Function.uncurry (sobolevRepresentationScalarKernel φ) =
      fun q : E × E => ∫ s in Ioc (0 : ℝ) 1, F (q, s) := by
    ext ⟨x, z⟩
    rfl
  rw [heq]
  exact hFm.stronglyMeasurable.integral_prod_right'

/-- Joint strong measurability of `(x, z) ↦ sobolevRepresentationKernel φ m x z`. -/
theorem stronglyMeasurable_uncurry_sobolevRepresentationKernel {φ : E → ℝ}
    (hφ : Continuous φ) (m : ℕ) :
    StronglyMeasurable (Function.uncurry (sobolevRepresentationKernel φ m)) := by
  have h1 : StronglyMeasurable fun q : E × E =>
      (m.factorial : ℝ)⁻¹ * Function.uncurry (sobolevRepresentationScalarKernel φ) q :=
    (stronglyMeasurable_uncurry_sobolevRepresentationScalarKernel hφ).const_mul _
  have h2 : StronglyMeasurable fun q : E × E => IteratedGradient.fullContractL m (q.1 - q.2) :=
    ((IteratedGradient.contDiff_fullContractL (n := 0) m).continuous.comp
      (continuous_fst.sub continuous_snd)).stronglyMeasurable
  have heq : Function.uncurry (sobolevRepresentationKernel φ m) =
      (fun q : E × E =>
        (m.factorial : ℝ)⁻¹ * Function.uncurry (sobolevRepresentationScalarKernel φ) q) •
      (fun q : E × E => IteratedGradient.fullContractL m (q.1 - q.2)) := by
    funext ⟨x, z⟩
    exact sobolevRepresentationKernel_def φ m x z
  rw [heq]
  exact h1.smul h2

/-- Joint a.e. strong measurability of `Function.uncurry (sobolevRepresentationKernel φ m)` on
`(μ.restrict Ω).prod (μ.restrict Ω)`. -/
theorem aestronglyMeasurable_uncurry_sobolevRepresentationKernel {μ : Measure E} {Ω : Set E}
    {φ : E → ℝ} (hφ : Continuous φ) (m : ℕ) :
    AEStronglyMeasurable (Function.uncurry (sobolevRepresentationKernel φ m))
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
  (stronglyMeasurable_uncurry_sobolevRepresentationKernel hφ m).aestronglyMeasurable

/-- Strong measurability of `z ↦ sobolevRepresentationKernel φ m x z` for each fixed `x`. -/
theorem stronglyMeasurable_sobolevRepresentationKernel_right {φ : E → ℝ} (hφ : Continuous φ)
    (m : ℕ) (x : E) :
    StronglyMeasurable (sobolevRepresentationKernel φ m x) :=
  (stronglyMeasurable_uncurry_sobolevRepresentationKernel hφ m).comp_measurable
    ((measurable_const (a := x)).prodMk measurable_id)

/-- A.e. strong measurability of `z ↦ sobolevRepresentationKernel φ m x z` on `μ.restrict Ω`. -/
theorem aestronglyMeasurable_sobolevRepresentationKernel_right {μ : Measure E} {Ω : Set E}
    {φ : E → ℝ} (hφ : Continuous φ) (m : ℕ) (x : E) :
    AEStronglyMeasurable (sobolevRepresentationKernel φ m x) (μ.restrict Ω) :=
  (stronglyMeasurable_sobolevRepresentationKernel_right hφ m x).aestronglyMeasurable

/-- Scalar integrand `s ↦ s ^ (-n - 1) * φ (x + s⁻¹ • (z - x))` is integrable on `Ioc 0 1`
whenever `0 < finrank ℝ E`, `φ` is continuous and bounded by `B` on `closedBall x D`,
`Function.support φ ⊆ closedBall x D`, and `x ≠ z`. -/
theorem integrableOn_sobolevRepresentationScalarKernel_of_support_subset_closedBall
    [Nontrivial E] {φ : E → ℝ} (hφ : Continuous φ) {x z : E} (hxz : x ≠ z) {D B : ℝ}
    (hsupp : Function.support φ ⊆ closedBall x D)
    (hφ_bd : ∀ y ∈ closedBall x D, ‖φ y‖ ≤ B) :
    IntegrableOn
      (fun s : ℝ => s ^ (-(Module.finrank ℝ E : ℝ) - 1) * φ (x + s⁻¹ • (z - x)))
      (Ioc (0 : ℝ) 1) := by
  let n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ => s ^ (-(n : ℝ) - 1) * φ (x + s⁻¹ • (z - x)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    have hm : Measurable fun s : ℝ =>
        s ^ (-(n : ℝ) - 1) * φ (x + s⁻¹ • (z - x)) := by fun_prop
    exact hm.aestronglyMeasurable
  rcases le_or_gt D 0 with hD | hD
  · refine (integrableOn_zero (μ := volume) (s := Ioc (0 : ℝ) 1)).congr_fun ?_
      measurableSet_Ioc
    intro s hs
    have hnot : x + s⁻¹ • (z - x) ∉ closedBall x D := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
        Real.norm_of_nonneg hs.1.le]
      have hpos : 0 < s⁻¹ * ‖z - x‖ :=
        mul_pos (inv_pos.2 hs.1) (norm_pos_iff.2 (sub_ne_zero.2 hxz.symm))
      linarith
    have hφ0 : φ (x + s⁻¹ • (z - x)) = 0 :=
      Function.notMem_support.1 fun h => hnot (hsupp h)
    simp [hφ0]
  · let c : ℝ := ‖x - z‖ / D
    have hc : 0 < c := div_pos (norm_pos_iff.2 (sub_ne_zero.2 hxz)) hD
    have hexp : -(n : ℝ) - 1 < -1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      linarith
    have hint_Ioi : IntegrableOn (fun s : ℝ => s ^ (-(n : ℝ) - 1)) (Ioi c) :=
      integrableOn_Ioi_rpow_of_lt hexp hc
    have hint_Ici :
        Integrable ((Ici c).indicator fun s : ℝ => ‖B‖ * s ^ (-(n : ℝ) - 1)) := by
      rw [integrable_indicator_iff measurableSet_Ici]
      exact IntegrableOn.congr_set_ae (hint_Ioi.const_mul ‖B‖) Ioi_ae_eq_Ici.symm
    refine (hint_Ici.integrableOn (s := Ioc (0 : ℝ) 1)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_pos : 0 < s := hs.1
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
    by_cases hmem : x + s⁻¹ • (z - x) ∈ closedBall x D
    · have hsc : c ≤ s := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
          Real.norm_of_nonneg hs_pos.le, norm_sub_rev] at hmem
        rw [div_le_iff₀ hD]
        calc ‖x - z‖ = s * (s⁻¹ * ‖x - z‖) := by rw [mul_inv_cancel_left₀ hs_pos.ne']
          _ ≤ s * D := mul_le_mul_of_nonneg_left hmem hs_pos.le
      rw [indicator_of_mem hsc]
      calc s ^ (-(n : ℝ) - 1) * ‖φ (x + s⁻¹ • (z - x))‖
          ≤ s ^ (-(n : ℝ) - 1) * B :=
            mul_le_mul_of_nonneg_left (hφ_bd _ hmem) (Real.rpow_nonneg hs_pos.le _)
        _ ≤ ‖B‖ * s ^ (-(n : ℝ) - 1) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (Real.le_norm_self B)
              (Real.rpow_nonneg hs_pos.le _)
    · have hφ0 : φ (x + s⁻¹ • (z - x)) = 0 :=
        Function.notMem_support.1 fun h => hmem (hsupp h)
      rw [hφ0, norm_zero, mul_zero]
      exact indicator_nonneg (fun s hs => mul_nonneg (norm_nonneg _)
        (Real.rpow_nonneg (hc.le.trans hs) _)) _

/-- Pointwise bound on `sobolevRepresentationScalarKernel φ x z` when
`Function.support φ ⊆ closedBall x D`, `0 ≤ D`, `0 ≤ B`, and
`∀ y ∈ closedBall x D, ‖φ y‖ ≤ B` (for `x ≠ z` and `Nontrivial E`). -/
theorem norm_sobolevRepresentationScalarKernel_le_of_support_subset_closedBall
    [Nontrivial E] {φ : E → ℝ} (hφ : Continuous φ) {x z : E} (hxz : x ≠ z) {D B : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hsupp : Function.support φ ⊆ closedBall x D)
    (hφ_bd : ∀ y ∈ closedBall x D, ‖φ y‖ ≤ B) :
    ‖sobolevRepresentationScalarKernel φ x z‖ ≤
      (B * D ^ Module.finrank ℝ E / Module.finrank ℝ E) *
        ‖x - z‖ ^ (-(Module.finrank ℝ E : ℝ)) := by
  let n := Module.finrank ℝ E
  have hn_pos : 0 < n := Module.finrank_pos
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
  rcases hD.eq_or_lt with rfl | hD_pos
  · have hzero : sobolevRepresentationScalarKernel φ x z = 0 := by
      rw [sobolevRepresentationScalarKernel_def]
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
      have hnot : x + s⁻¹ • (z - x) ∉ closedBall x 0 := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
          Real.norm_of_nonneg hs.1.le]
        exact not_le_of_gt (mul_pos (inv_pos.2 hs.1) (norm_pos_iff.2 (sub_ne_zero.2 hxz.symm)))
      rw [Function.notMem_support.1 fun h => hnot (hsupp h), mul_zero]
    rw [hzero, norm_zero, zero_pow hn_pos.ne', mul_zero, zero_div, zero_mul]
  · let c : ℝ := ‖x - z‖ / D
    have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
    have hc : 0 < c := div_pos hxz_pos hD_pos
    have hexp : -(n : ℝ) - 1 < -1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
      linarith
    have hint_Ioi : IntegrableOn (fun s : ℝ => s ^ (-(n : ℝ) - 1)) (Ioi c) :=
      integrableOn_Ioi_rpow_of_lt hexp hc
    have hint_Ici : Integrable ((Ici c).indicator fun s : ℝ => B * s ^ (-(n : ℝ) - 1)) := by
      rw [integrable_indicator_iff measurableSet_Ici]
      exact IntegrableOn.congr_set_ae (hint_Ioi.const_mul B) Ioi_ae_eq_Ici.symm
    have hint_f : IntegrableOn
        (fun s : ℝ => s ^ (-(n : ℝ) - 1) * φ (x + s⁻¹ • (z - x))) (Ioc (0 : ℝ) 1) :=
      integrableOn_sobolevRepresentationScalarKernel_of_support_subset_closedBall
        hφ hxz hsupp hφ_bd
    have hmono :
        ∫ s in Ioc (0 : ℝ) 1, ‖s ^ (-(n : ℝ) - 1) * φ (x + s⁻¹ • (z - x))‖ ≤
          ∫ s in Ioc (0 : ℝ) 1,
            (Ici c).indicator (fun s : ℝ => B * s ^ (-(n : ℝ) - 1)) s := by
      refine setIntegral_mono_on hint_f.norm hint_Ici.integrableOn measurableSet_Ioc fun s hs => ?_
      have hs_pos : 0 < s := hs.1
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
      by_cases hmem : x + s⁻¹ • (z - x) ∈ closedBall x D
      · have hsc : c ≤ s := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
            Real.norm_of_nonneg hs_pos.le, norm_sub_rev] at hmem
          rw [div_le_iff₀ hD_pos]
          calc ‖x - z‖ = s * (s⁻¹ * ‖x - z‖) := by rw [mul_inv_cancel_left₀ hs_pos.ne']
            _ ≤ s * D := mul_le_mul_of_nonneg_left hmem hs_pos.le
        rw [indicator_of_mem hsc, mul_comm B]
        exact mul_le_mul_of_nonneg_left (hφ_bd _ hmem) (Real.rpow_nonneg hs_pos.le _)
      · have hφ0 : φ (x + s⁻¹ • (z - x)) = 0 :=
          Function.notMem_support.1 fun h => hmem (hsupp h)
        rw [hφ0, norm_zero, mul_zero]
        exact indicator_nonneg (fun s hs => mul_nonneg hB (Real.rpow_nonneg (hc.le.trans hs) _)) _
    have hset : ∫ s in Ioc (0 : ℝ) 1,
          (Ici c).indicator (fun s : ℝ => B * s ^ (-(n : ℝ) - 1)) s ≤
        ∫ s, (Ici c).indicator (fun s : ℝ => B * s ^ (-(n : ℝ) - 1)) s :=
      setIntegral_le_integral hint_Ici (ae_of_all _ fun s =>
        indicator_nonneg (fun s hs => mul_nonneg hB (Real.rpow_nonneg (hc.le.trans hs) _)) s)
    have heval : ∫ s, (Ici c).indicator (fun s : ℝ => B * s ^ (-(n : ℝ) - 1)) s =
        (B * D ^ n / n) * ‖x - z‖ ^ (-(n : ℝ)) := by
      rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul,
        integral_Ioi_rpow_of_lt hexp hc]
      have hexp_eq : -(n : ℝ) - 1 + 1 = -(n : ℝ) := by ring
      rw [hexp_eq, Real.div_rpow hxz_pos.le hD_pos.le, Real.rpow_neg hxz_pos.le,
        Real.rpow_neg hD_pos.le]
      simp_rw [Real.rpow_natCast]
      field_simp [hn_real_pos.ne']
    exact (norm_integral_le_integral_norm _).trans (hmono.trans (hset.trans_eq heval))

/-- **Diameter-weighted Riesz bound for `sobolevRepresentationKernel`.** If `Ω` is bounded,
`Function.support φ ⊆ Ω`, `‖φ y‖ ≤ B` on `Ω` (`0 ≤ B`), and `x ∈ closure Ω`, then for
every `z : E`, `‖sobolevRepresentationKernel φ m x z‖` is at most
`((m!)⁻¹ * B * (diam Ω) ^ n / n) * ‖x - z‖ ^ (m + 1 - n)`. -/
theorem norm_sobolevRepresentationKernel_le {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω)
    {m : ℕ} {φ : E → ℝ} (hφ : Continuous φ) (hΩ : Function.support φ ⊆ Ω)
    {B : ℝ} (hB : 0 ≤ B) (hφ_bd : ∀ y ∈ Ω, ‖φ y‖ ≤ B)
    {x : E} (hx : x ∈ closure Ω) (z : E) :
    ‖sobolevRepresentationKernel φ m x z‖ ≤
      ((m.factorial : ℝ)⁻¹ * B * Metric.diam Ω ^ Module.finrank ℝ E /
        Module.finrank ℝ E) *
        ‖x - z‖ ^ ((m + 1 : ℝ) - Module.finrank ℝ E) := by
  by_cases hxz : x = z
  · subst hxz
    rw [sobolevRepresentationKernel_self, norm_zero]
    positivity
  have hnt : Nontrivial E := ⟨⟨x, z, hxz⟩⟩
  have hsupp_diam : Function.support φ ⊆ closedBall x (Metric.diam Ω) := fun y hy =>
    mem_closedBall.2 ((Metric.dist_le_diam_of_mem hΩ_bdd.closure
      (subset_closure (hΩ hy)) hx).trans_eq (Metric.diam_closure Ω))
  have hbd_all : ∀ y ∈ closedBall x (Metric.diam Ω), ‖φ y‖ ≤ B := fun y _ => by
    by_cases hy : y ∈ Ω
    · exact hφ_bd y hy
    · rw [Function.notMem_support.1 fun h => hy (hΩ h), norm_zero]; exact hB
  have hscalar := norm_sobolevRepresentationScalarKernel_le_of_support_subset_closedBall
    hφ hxz Metric.diam_nonneg hB hsupp_diam hbd_all
  have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
  calc ‖sobolevRepresentationKernel φ m x z‖
      = ‖(m.factorial : ℝ)⁻¹ * sobolevRepresentationScalarKernel φ x z‖ *
          ‖IteratedGradient.fullContractL m (x - z)‖ := by
        rw [sobolevRepresentationKernel_def, norm_smul]
    _ ≤ ((m.factorial : ℝ)⁻¹ *
          ((B * Metric.diam Ω ^ Module.finrank ℝ E / Module.finrank ℝ E) *
            ‖x - z‖ ^ (-(Module.finrank ℝ E : ℝ)))) *
          ‖x - z‖ ^ (m + 1) := by
        refine mul_le_mul ?_ (IteratedGradient.norm_fullContractL_le m (x - z))
          (norm_nonneg _) (by positivity)
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hscalar (by positivity)
    _ = ((m.factorial : ℝ)⁻¹ * B * Metric.diam Ω ^ Module.finrank ℝ E /
          Module.finrank ℝ E) *
          ‖x - z‖ ^ ((m + 1 : ℝ) - Module.finrank ℝ E) := by
        rw [← Real.rpow_natCast ‖x - z‖ (m + 1), mul_assoc, mul_assoc,
          ← Real.rpow_add hxz_pos]
        have hexp : -(Module.finrank ℝ E : ℝ) + ((m + 1 : ℕ) : ℝ) =
            (m + 1 : ℝ) - Module.finrank ℝ E := by push_cast; ring
        rw [hexp]; ring

/-- **Scale-invariant chunkiness Riesz bound for `sobolevRepresentationKernel`.** When `Ω` is
bounded with `diam Ω ≤ γ * ρ`, `Function.support φ ⊆ Ω`, and `‖φ y‖ ≤ M * ρ ^ (-n)` on
`Ω`, both `ρ` and `diam Ω` cancel in the kernel bound:
`‖sobolevRepresentationKernel φ m x z‖ ≤`
`((m!)⁻¹ * M * γ ^ n / n) * ‖x - z‖ ^ (m + 1 - n)`. -/
theorem norm_sobolevRepresentationKernel_le_of_diam_le
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) {m : ℕ} {φ : E → ℝ}
    (hφ : Continuous φ) (hΩ : Function.support φ ⊆ Ω)
    {ρ M γ : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hdiam : Metric.diam Ω ≤ γ * ρ)
    (hφ_bd : ∀ y ∈ Ω, ‖φ y‖ ≤ M * ρ ^ (-(Module.finrank ℝ E : ℝ)))
    {x : E} (hx : x ∈ closure Ω) (z : E) :
    ‖sobolevRepresentationKernel φ m x z‖ ≤
      ((m.factorial : ℝ)⁻¹ * M * γ ^ Module.finrank ℝ E / Module.finrank ℝ E) *
        ‖x - z‖ ^ ((m + 1 : ℝ) - Module.finrank ℝ E) := by
  have hB : 0 ≤ M * ρ ^ (-(Module.finrank ℝ E : ℝ)) :=
    mul_nonneg hM (Real.rpow_nonneg hρ.le _)
  refine (norm_sobolevRepresentationKernel_le hΩ_bdd hφ hΩ hB hφ_bd hx z).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hpow : ρ ^ (-(Module.finrank ℝ E : ℝ)) * Metric.diam Ω ^ Module.finrank ℝ E ≤
      γ ^ Module.finrank ℝ E := by
    calc ρ ^ (-(Module.finrank ℝ E : ℝ)) * Metric.diam Ω ^ Module.finrank ℝ E
        ≤ ρ ^ (-(Module.finrank ℝ E : ℝ)) * (γ * ρ) ^ Module.finrank ℝ E := by gcongr
      _ = γ ^ Module.finrank ℝ E *
            (ρ ^ (-(Module.finrank ℝ E : ℝ)) * ρ ^ Module.finrank ℝ E) := by
          rw [mul_pow]; ring
      _ = γ ^ Module.finrank ℝ E := by
          rw [Real.rpow_neg hρ.le, Real.rpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hρ.ne'),
            mul_one]
  calc (m.factorial : ℝ)⁻¹ * (M * ρ ^ (-(Module.finrank ℝ E : ℝ))) *
        Metric.diam Ω ^ Module.finrank ℝ E
      = (m.factorial : ℝ)⁻¹ * M *
          (ρ ^ (-(Module.finrank ℝ E : ℝ)) * Metric.diam Ω ^ Module.finrank ℝ E) := by ring
    _ ≤ (m.factorial : ℝ)⁻¹ * M * γ ^ Module.finrank ℝ E := by gcongr

/-- Explicit chunkiness Riesz bound for `sobolevRepresentationKernel` with the canonical normalized
ball bump `(ballBump x₀ hρ).normed μ`. -/
theorem norm_sobolevRepresentationKernel_normed_ballBump_le {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Set E} (hΩ_bdd : Bornology.IsBounded Ω) (m : ℕ) {x₀ : E} {ρ γ : ℝ}
    (hρ : 0 < ρ) (hball : ball x₀ ρ ⊆ Ω) (hdiam : Metric.diam Ω ≤ γ * ρ)
    {x : E} (hx : x ∈ closure Ω) (z : E) :
    ‖sobolevRepresentationKernel ((ballBump x₀ hρ).normed μ) m x z‖ ≤
      ((m.factorial : ℝ)⁻¹ * (4 ^ Module.finrank ℝ E / μ.real (closedBall (0 : E) 1)) *
        γ ^ Module.finrank ℝ E / Module.finrank ℝ E) *
        ‖x - z‖ ^ ((m + 1 : ℝ) - Module.finrank ℝ E) :=
  norm_sobolevRepresentationKernel_le_of_diam_le hΩ_bdd (ballBump x₀ hρ).continuous_normed
    ((subset_tsupport _).trans ((tsupport_normed_ballBump_subset_ball μ x₀ hρ).trans hball))
    hρ (by positivity) hdiam (fun y _ => norm_normed_ballBump_le μ x₀ hρ y) hx z

end Bounds

/-! ### Smooth Sobolev representation formula -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Smooth Sobolev representation formula.** Let `Ω` be an open set star-convex with respect to
`ball x₀ ρ`, `φ` be continuous with compact support `tsupport φ ⊆ ball x₀ ρ` and `∫ φ = 1`,
and `f` be `C^{m+1}` on `Ω`. Then at every `x ∈ Ω`,
`f x - ∫ y, taylorPolynomial m f y x * φ y ∂μ =`
`∫ z in Ω, sobolevRepresentationKernel φ m x z (iteratedGradientChain f m z) ∂μ`. -/
theorem sub_integral_taylorPolynomial_eq_setIntegral_sobolevRepresentationKernel
    {Ω : Set E} (hΩ : IsOpen Ω) {m : ℕ} {φ f : E → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) (hint1 : ∫ y, φ y ∂μ = 1)
    {x₀ : E} {ρ : ℝ} (hsupp_ball : tsupport φ ⊆ ball x₀ ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω)
    (hf : ContDiffOn ℝ (m + 1) f Ω) {x : E} (hx : x ∈ Ω) :
    f x - ∫ y, taylorPolynomial m f y x * φ y ∂μ =
      ∫ z in Ω, sobolevRepresentationKernel φ m x z (iteratedGradientChain f m z) ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hrhs : ∫ z in Ω,
          sobolevRepresentationKernel φ m x z (iteratedGradientChain f m z) ∂μ = 0 := by
      simp [sobolevRepresentationKernel_eq_zero_of_subsingleton]
    have htaylor : (fun y => taylorPolynomial m f y x * φ y) = fun y => f x * φ y := by
      ext y; rw [Subsingleton.elim y x, taylorPolynomial_self]
    rw [hrhs, htaylor, integral_const_mul, hint1, mul_one, sub_self]
  -- Nonzero dimension: enclose `x` and `tsupport φ` in a compact convex subset `K ⊆ Ω`.
  let n := Module.finrank ℝ E
  have hts_ne : (tsupport φ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have h0 : φ = 0 := funext fun y => image_eq_zero_of_notMem_tsupport (hne ▸ notMem_empty y)
    simp [h0] at hint1
  obtain ⟨yₘ, hyₘ, hyₘ_max⟩ :=
    hsupp.isCompact.exists_isMaxOn hts_ne (continuous_id.dist continuous_const).continuousOn
  let r : ℝ := dist yₘ x₀
  have hrρ : r < ρ := mem_ball.1 (hsupp_ball hyₘ)
  have hsupp_r : tsupport φ ⊆ closedBall x₀ r := fun y hy => mem_closedBall.2 (hyₘ_max hy)
  let K : Set E := closure (convexHull ℝ (insert x (closedBall x₀ r)))
  have hK_bdd : Bornology.IsBounded K :=
    isBounded_closure_iff.2 (isBounded_convexHull.2 (isBounded_closedBall.insert x))
  have hK_cpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hK_bdd
  have hK_meas : MeasurableSet K := isClosed_closure.measurableSet
  have hK_sub : K ⊆ Ω :=
    closure_convexHull_insert_closedBall_subset_of_forall_starConvex hrρ hx hstar
  have hxK : x ∈ K := subset_closure (subset_convexHull ℝ _ (mem_insert _ _))
  have hball_K : closedBall x₀ r ⊆ K := fun y hy =>
    subset_closure (subset_convexHull ℝ _ (mem_insert_of_mem _ hy))
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ _).closure
  let G : E → IteratedGradient E m := iteratedGradientChain f m
  have hG_cont : ContinuousOn G Ω := fun z hz =>
    (contDiffAt_iteratedGradientChain (hf.contDiffAt (hΩ.mem_nhds hz)) m (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  have hG_contK : ContinuousOn G K := hG_cont.mono hK_sub
  obtain ⟨M_G, hM_G⟩ := hK_cpt.exists_bound_of_continuousOn hG_contK
  have hM_G0 : 0 ≤ M_G := by
    have := norm_nonneg (G x)
    linarith [hM_G x hxK]
  have hts_sub_K : tsupport φ ⊆ K := hsupp_r.trans hball_K
  have hts_sub_Ω : tsupport φ ⊆ Ω := hts_sub_K.trans hK_sub
  -- Step A: express `f x - ∫ y, taylorPolynomial m f y x * φ y ∂μ` as an integral over
  -- `closedBall x₀ r`.
  have hφ_int : Integrable (fun y => f x * φ y) μ :=
    (continuous_const.mul hφ).integrable_of_hasCompactSupport hsupp.mul_left
  have htay_cont : ContinuousOn (fun y => taylorPolynomial m f y x * φ y) (tsupport φ) := by
    refine ContinuousOn.mul ?_ hφ.continuousOn
    simp_rw [taylorPolynomial_apply, smul_eq_mul]
    refine continuousOn_finsetSum _ fun k hk => continuousOn_const.mul ?_
    have hk_le : (k : ℕ∞ω) ≤ (m + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans (Nat.le_succ m)
    have hdk : ContinuousOn (iteratedFDeriv ℝ k f) (tsupport φ) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hf hΩ hk_le).mono hts_sub_Ω
    exact continuous_eval.comp_continuousOn
      (hdk.prodMk (continuousOn_pi.2 fun _ => continuousOn_const.sub continuousOn_id))
  have htay_int : Integrable (fun y => taylorPolynomial m f y x * φ y) μ := by
    refine (htay_cont.integrableOn_compact hsupp.isCompact).integrable_of_forall_notMem_eq_zero
      fun y hy => ?_
    rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hsub_int : f x - ∫ y, taylorPolynomial m f y x * φ y ∂μ =
      ∫ y in closedBall x₀ r, (f x - taylorPolynomial m f y x) * φ y ∂μ := by
    have hfx : f x = ∫ y, f x * φ y ∂μ := by
      rw [integral_const_mul, hint1, mul_one]
    conv_lhs => rw [hfx, ← integral_sub hφ_int htay_int]
    simp_rw [← sub_mul]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have hy0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hsupp_r h)
    simp [hy0]
  -- Step B: rewrite `(f x - taylorPolynomial m f y x) * φ y` via Taylor's integral remainder
  -- and the substitution `t = 1 - s`.
  let F₁ : E → ℝ → ℝ := fun y s =>
    s ^ m * IteratedGradient.fullContractL m (x - y) (G (x + s • (y - x))) * φ y
  have hseg_mem : ∀ y ∈ closedBall x₀ r, ∀ s ∈ Icc (0 : ℝ) 1, x + s • (y - x) ∈ K :=
    fun y hy s hs => by
      have hx_eq : x + s • (y - x) = (1 - s) • x + s • y := by module
      rw [hx_eq]
      exact hK_conv hxK (hball_K hy) (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
  have hstepB : ∫ y in closedBall x₀ r, (f x - taylorPolynomial m f y x) * φ y ∂μ =
      (m.factorial : ℝ)⁻¹ *
        ∫ y in closedBall x₀ r, (∫ s in Ioc (0 : ℝ) 1, F₁ y s) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_closedBall fun y hy => ?_
    have hcd : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (m + 1) f (y + t • (x - y)) :=
      fun t ht => by
        have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
        have heq : y + t • (x - y) = x + (1 - t) • (y - x) := by module
        rw [heq]
        exact hf.contDiffAt (hΩ.mem_nhds (hK_sub (hseg_mem y hy (1 - t) ht')))
    have hrem := sub_taylorPolynomial_eq_integral hcd
    simp only [smul_eq_mul] at hrem
    have hswap : (∫ t in (0 : ℝ)..1,
          (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ => x - y)) =
        ∫ s in (0 : ℝ)..1,
          s ^ m * iteratedFDeriv ℝ (m + 1) f (y + (1 - s) • (x - y)) (fun _ => x - y) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun t => (1 - t) ^ m * iteratedFDeriv ℝ (m + 1) f (y + t • (x - y)) (fun _ => x - y))
        (a := (0 : ℝ)) (b := 1) 1
      simpa only [sub_zero, sub_self, sub_sub_cancel] using h.symm
    rw [hswap] at hrem
    have hsub_pt : ∀ s ∈ Ioc (0 : ℝ) 1,
        s ^ m * iteratedFDeriv ℝ (m + 1) f (y + (1 - s) • (x - y)) (fun _ => x - y) * φ y =
          F₁ y s := fun s hs => by
      have heq : y + (1 - s) • (x - y) = x + s • (y - x) := by module
      have hcd_s : ContDiffAt ℝ (m + 1) f (x + s • (y - x)) :=
        hf.contDiffAt (hΩ.mem_nhds (hK_sub (hseg_mem y hy s (Ioc_subset_Icc_self hs))))
      have hfc :=
        IteratedGradient.fullContractL_iteratedGradientChain_eq_iteratedFDerivAlong m hcd_s (x - y)
      rw [← List.ofFn_const (m + 1) (x - y),
        hcd_s.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv le_rfl] at hfc
      dsimp only [F₁, G]
      rw [heq, ← hfc]
    rw [hrem, intervalIntegral.integral_of_le zero_le_one, mul_assoc, ← integral_mul_const]
    exact congrArg ((m.factorial : ℝ)⁻¹ * ·) (setIntegral_congr_fun measurableSet_Ioc hsub_pt)
  -- Step C: swap `y ∈ closedBall x₀ r` and `s ∈ Ioc 0 1` on the compact rectangle
  -- `closedBall x₀ r ×ˢ Icc 0 1`.
  have hF₁_cont :
      ContinuousOn (Function.uncurry F₁) (closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun q : E × ℝ => q.2 ^ m) (closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) :=
      (continuous_snd.pow m).continuousOn
    have h2 : ContinuousOn
        (fun q : E × ℝ => IteratedGradient.fullContractL m (x - q.1) (G (x + q.2 • (q.1 - x))))
        (closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) := by
      have hL : ContinuousOn (fun q : E × ℝ => IteratedGradient.fullContractL m (x - q.1))
          (closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) :=
        ((IteratedGradient.contDiff_fullContractL (n := 0) m).continuous.comp
          (continuous_const.sub continuous_fst)).continuousOn
      have hR : ContinuousOn (fun q : E × ℝ => G (x + q.2 • (q.1 - x)))
          (closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) :=
        hG_contK.comp (continuous_const.add (continuous_snd.smul (continuous_fst.sub
          continuous_const))).continuousOn fun q hq => hseg_mem q.1 hq.1 q.2 hq.2
      exact hL.clm_apply hR
    have h3 : ContinuousOn (fun q : E × ℝ => φ q.1) (closedBall x₀ r ×ˢ Icc (0 : ℝ) 1) :=
      (hφ.comp continuous_fst).continuousOn
    exact (h1.mul h2).mul h3
  have hF₁_int : Integrable (Function.uncurry F₁)
      ((μ.restrict (closedBall x₀ r)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hcomp := (hF₁_cont.integrableOn_compact (μ := μ.prod (volume : Measure ℝ))
      ((isCompact_closedBall x₀ r).prod isCompact_Icc)).mono_set
      (Set.prod_mono Subset.rfl Ioc_subset_Icc_self)
    rwa [IntegrableOn, ← Measure.prod_restrict] at hcomp
  have hstepC : ∫ y in closedBall x₀ r, (∫ s in Ioc (0 : ℝ) 1, F₁ y s) ∂μ =
      ∫ s in Ioc (0 : ℝ) 1, ∫ y in closedBall x₀ r, F₁ y s ∂μ :=
    integral_integral_swap hF₁_int
  -- Step D: substitute `z = x + s • (y - x)` for each `s ∈ Ioc 0 1`.
  let F₂ : ℝ → E → ℝ := fun s z =>
    s ^ (-(n : ℝ) - 1) * φ (x + s⁻¹ • (z - x)) *
      IteratedGradient.fullContractL m (x - z) (G z)
  have hstepD : ∀ s ∈ Ioc (0 : ℝ) 1,
      ∫ y in closedBall x₀ r, F₁ y s ∂μ = ∫ z in K, F₂ s z ∂μ := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hsupp_F₁ : ∫ y in closedBall x₀ r, F₁ y s ∂μ = ∫ y, F₁ y s ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
      have h0 : φ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hsupp_r h)
      simp [F₁, h0]
    have hpt_y : ∀ y : E, F₁ y s = (s ^ n) * F₂ s (x + s • (y - x)) := fun y => by
      have hinv : x + s⁻¹ • ((x + s • (y - x)) - x) = y := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul,
          add_sub_cancel]
      have hfc_smul : IteratedGradient.fullContractL m (x - (x + s • (y - x))) =
          s ^ (m + 1) • IteratedGradient.fullContractL m (x - y) := by
        have hsub_eq : x - (x + s • (y - x)) = s • (x - y) := by module
        rw [hsub_eq, IteratedGradient.fullContractL_smul_direction]
      have hsp : s ^ n * s ^ (-(n : ℝ) - 1) * s ^ (m + 1) = s ^ m := by
        rw [← Real.rpow_natCast s n, ← Real.rpow_natCast s (m + 1),
          ← Real.rpow_add hs_pos, ← Real.rpow_add hs_pos, ← Real.rpow_natCast s m]
        congr 1; push_cast; ring
      dsimp only [F₁, F₂]
      rw [hinv, hfc_smul, smul_apply, smul_eq_mul]
      calc s ^ m * IteratedGradient.fullContractL m (x - y) (G (x + s • (y - x))) * φ y
          = (s ^ n * s ^ (-(n : ℝ) - 1) * s ^ (m + 1)) *
              (φ y * IteratedGradient.fullContractL m (x - y) (G (x + s • (y - x)))) := by
            rw [hsp]; ring
        _ = s ^ n * (s ^ (-(n : ℝ) - 1) * φ y * (s ^ (m + 1) *
              IteratedGradient.fullContractL m (x - y) (G (x + s • (y - x))))) := by
            ring
    have hch : ∫ y, F₂ s (x + s • (y - x)) ∂μ = (s ^ n)⁻¹ * ∫ z, F₂ s z ∂μ := by
      have h1 :
          (fun y => F₂ s (x + s • (y - x))) = fun y => (fun w => F₂ s (x + s • w)) (y - x) :=
        rfl
      rw [h1, integral_sub_right_eq_self (fun w => F₂ s (x + s • w)) x,
        Measure.integral_comp_smul_of_nonneg μ (fun w => F₂ s (x + w)) s (hR := hs_pos.le),
        integral_add_left_eq_self (F₂ s) x, smul_eq_mul]
    have hsupp_F₂ : ∫ z in K, F₂ s z ∂μ = ∫ z, F₂ s z ∂μ := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have h0 : φ (x + s⁻¹ • (z - x)) = 0 := by
        by_contra hne
        have hy : x + s⁻¹ • (z - x) ∈ closedBall x₀ r :=
          hsupp_r (subset_tsupport φ (Function.mem_support.2 hne))
        have hz_eq : z = (1 - s) • x + s • (x + s⁻¹ • (z - x)) := by
          rw [smul_add, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
          module
        exact hz (hz_eq ▸ hK_conv hxK (hball_K hy) (sub_nonneg.2 hs.2) hs_pos.le
          (sub_add_cancel 1 s))
      simp [F₂, h0]
    rw [hsupp_F₁, funext hpt_y, integral_const_mul, hch, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero n hs_pos.ne'), one_mul, hsupp_F₂]
  -- Step E: prove joint integrability of `(z, s) ↦ F₂ s z` on `(μ.restrict K) × (Ioc 0 1)`
  -- and swap the integrals.
  obtain ⟨B, hB⟩ := hsupp.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  have hB0 : 0 ≤ B := by
    have := norm_nonneg (φ yₘ)
    linarith [hB yₘ hyₘ]
  have hφ_bd_all : ∀ y, ‖φ y‖ ≤ B := fun y => by
    by_cases hy : y ∈ tsupport φ
    · exact hB y hy
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]; exact hB0
  have hsupp_K : Function.support φ ⊆ closedBall x (Metric.diam K) := fun y hy =>
    mem_closedBall.2 ((Metric.dist_le_diam_of_mem hK_bdd (hball_K (hsupp_r (subset_tsupport _ hy)))
      hxK))
  have hF₂_meas : AEStronglyMeasurable (fun q : E × ℝ => F₂ q.2 q.1)
      ((μ.restrict K).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hG_aesm : AEStronglyMeasurable (fun q : E × ℝ => G q.1)
        ((μ.restrict K).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
      (hG_contK.aestronglyMeasurable hK_meas).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst
    have hcoeff_meas : Measurable fun q : E × ℝ =>
        q.2 ^ (-(n : ℝ) - 1) * φ (x + q.2⁻¹ • (q.1 - x)) := by fun_prop
    have hfc_cont : Continuous fun q : E × ℝ => IteratedGradient.fullContractL m (x - q.1) :=
      (IteratedGradient.contDiff_fullContractL (n := 0) m).continuous.comp
        (continuous_const.sub continuous_fst)
    exact hcoeff_meas.aestronglyMeasurable.mul
      ((ContinuousLinearMap.id ℝ (IteratedGradient E m →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
        hfc_cont.aestronglyMeasurable hG_aesm)
  have hF₂_inner_int : ∀ᵐ z ∂μ.restrict K, Integrable (fun s => F₂ s z)
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := μ) x))]
      with z hz
    have hxz : x ≠ z := Ne.symm hz
    have hs_int := integrableOn_sobolevRepresentationScalarKernel_of_support_subset_closedBall
      hφ hxz hsupp_K fun y _ => hφ_bd_all y
    simpa [F₂, mul_assoc] using hs_int.mul_const (IteratedGradient.fullContractL m (x - z) (G z))
  have hF₂_outer_int : Integrable (fun z => ∫ s in Ioc (0 : ℝ) 1, ‖F₂ s z‖) (μ.restrict K) := by
    let C₀ : ℝ := (B * Metric.diam K ^ n / n) * M_G
    have hC₀ : 0 ≤ C₀ := mul_nonneg (div_nonneg (mul_nonneg hB0 (pow_nonneg Metric.diam_nonneg _))
      (Nat.cast_nonneg _)) hM_G0
    have hdom_int : Integrable (fun z : E => C₀ * ‖x - z‖ ^ ((m + 1 : ℝ) - n))
        (μ.restrict K) := by
      have hm_meas : AEStronglyMeasurable (fun z : E => C₀ * ‖x - z‖ ^ ((m + 1 : ℝ) - n))
          (μ.restrict K) := (by fun_prop : Measurable _).aestronglyMeasurable
      have hfin_riesz : ∫⁻ z in K, ‖C₀ * ‖x - z‖ ^ ((m + 1 : ℝ) - n)‖ₑ ∂μ < (∞ : ℝ≥0∞) := by
        have hle : ∫⁻ z in K, ‖C₀ * ‖x - z‖ ^ ((m + 1 : ℝ) - n)‖ₑ ∂μ ≤
            ENNReal.ofReal C₀ * rieszPotential (μ.restrict K) (m + 1) (fun _ => (1 : ℝ)) x := by
          rw [rieszPotential_def, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := μ) x))]
            with z hz
          have hxz : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hz))
          rw [Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg hxz.le _)),
            ENNReal.ofReal_mul hC₀, ← ENNReal.ofReal_rpow_of_pos hxz, ← ofReal_norm, eNorm_one,
            mul_one]
        exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (rieszPotential_restrict_lt_top_of_mem_closure (α := (m + 1 : ℝ))
            hK_bdd (subset_closure hxK) le_top
              (Or.inl (by simp only [ENNReal.toReal_top, inv_zero, mul_zero]; positivity))
            (memLp_top_const (1 : ℝ))))
      exact ⟨hm_meas, hfin_riesz⟩
    refine hdom_int.mono' hF₂_meas.norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem hK_meas,
      ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton (μ := μ) x))] with z hzK hz
    have hxz : x ≠ z := Ne.symm hz
    have hxz_pos : 0 < ‖x - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hxz)
    have hfc_bd : ‖IteratedGradient.fullContractL m (x - z) (G z)‖ ≤
        M_G * ‖x - z‖ ^ (m + 1) := by
      refine (IteratedGradient.norm_fullContractL_apply_le m (x - z) (G z)).trans ?_
      exact mul_le_mul_of_nonneg_right (hM_G z hzK) (pow_nonneg (norm_nonneg _) _)
    let c : ℝ := ‖x - z‖ / Metric.diam K
    rcases (Metric.diam_nonneg (s := K)).eq_or_lt with hd0 | hd_pos
    · have hzero : ∀ s ∈ Ioc (0 : ℝ) 1, F₂ s z = 0 := fun s hs => by
        have hnot : x + s⁻¹ • (z - x) ∉ closedBall x (Metric.diam K) := by
          rw [← hd0, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
            Real.norm_of_nonneg hs.1.le]
          exact not_le_of_gt (mul_pos (inv_pos.2 hs.1) (norm_sub_rev x z ▸ hxz_pos))
        simp [F₂, Function.notMem_support.1 fun h => hnot (hsupp_K h)]
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      rw [setIntegral_eq_zero_of_forall_eq_zero fun s hs => by rw [hzero s hs, norm_zero]]
      exact mul_nonneg hC₀ (Real.rpow_nonneg (norm_nonneg _) _)
    · have hn_pos : 0 < n := Module.finrank_pos
      have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_pos
      have hc : 0 < c := div_pos hxz_pos hd_pos
      have hexp : -(n : ℝ) - 1 < -1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
        linarith
      have hint_Ici : Integrable ((Ici c).indicator fun s : ℝ =>
          B * s ^ (-(n : ℝ) - 1) * (M_G * ‖x - z‖ ^ (m + 1))) := by
        rw [integrable_indicator_iff measurableSet_Ici]
        exact IntegrableOn.congr_set_ae
          (((integrableOn_Ioi_rpow_of_lt hexp hc).const_mul B).mul_const
            (M_G * ‖x - z‖ ^ (m + 1))) Ioi_ae_eq_Ici.symm
      have hint_norm : IntegrableOn (fun s => ‖F₂ s z‖) (Ioc (0 : ℝ) 1) := by
        have hs_int := integrableOn_sobolevRepresentationScalarKernel_of_support_subset_closedBall
          hφ hxz hsupp_K fun y _ => hφ_bd_all y
        exact (IntegrableOn.congr_fun
          (hs_int.mul_const (IteratedGradient.fullContractL m (x - z) (G z)))
          (fun s _ => by simp [F₂, n, mul_assoc]) measurableSet_Ioc).norm
      have hmono : ∫ s in Ioc (0 : ℝ) 1, ‖F₂ s z‖ ≤
          ∫ s in Ioc (0 : ℝ) 1, (Ici c).indicator
            (fun s : ℝ => B * s ^ (-(n : ℝ) - 1) * (M_G * ‖x - z‖ ^ (m + 1))) s := by
        refine setIntegral_mono_on hint_norm hint_Ici.integrableOn measurableSet_Ioc fun s hs => ?_
        have hs_pos : 0 < s := hs.1
        dsimp only [F₂]
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
        by_cases hmem : x + s⁻¹ • (z - x) ∈ closedBall x (Metric.diam K)
        · have hsc : c ≤ s := by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
              Real.norm_of_nonneg hs_pos.le, norm_sub_rev] at hmem
            rw [div_le_iff₀ hd_pos, mul_comm s]
            calc ‖x - z‖ = s * (s⁻¹ * ‖x - z‖) := by rw [mul_inv_cancel_left₀ hs_pos.ne']
              _ ≤ s * Metric.diam K := mul_le_mul_of_nonneg_left hmem hs_pos.le
              _ = Metric.diam K * s := mul_comm _ _
          rw [indicator_of_mem hsc]
          refine mul_le_mul ?_ hfc_bd (norm_nonneg _) (by positivity)
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (hφ_bd_all _) (Real.rpow_nonneg hs_pos.le _)
        · have hφ0 : φ (x + s⁻¹ • (z - x)) = 0 :=
            Function.notMem_support.1 fun h => hmem (hsupp_K h)
          rw [hφ0, norm_zero, mul_zero, zero_mul]
          exact indicator_nonneg (fun _ hs_mem => mul_nonneg
            (mul_nonneg hB0 (Real.rpow_nonneg (hc.le.trans hs_mem) _))
            (mul_nonneg hM_G0 (pow_nonneg (norm_nonneg _) _))) _
      have hset : ∫ s in Ioc (0 : ℝ) 1, (Ici c).indicator
            (fun s : ℝ => B * s ^ (-(n : ℝ) - 1) * (M_G * ‖x - z‖ ^ (m + 1))) s ≤
          ∫ s, (Ici c).indicator
            (fun s : ℝ => B * s ^ (-(n : ℝ) - 1) * (M_G * ‖x - z‖ ^ (m + 1))) s :=
        setIntegral_le_integral hint_Ici (ae_of_all _ fun s =>
          indicator_nonneg (fun _ hs_mem => mul_nonneg
            (mul_nonneg hB0 (Real.rpow_nonneg (hc.le.trans hs_mem) _))
            (mul_nonneg hM_G0 (pow_nonneg (norm_nonneg _) _))) s)
      have heval : ∫ s, (Ici c).indicator
            (fun s : ℝ => B * s ^ (-(n : ℝ) - 1) * (M_G * ‖x - z‖ ^ (m + 1))) s =
          C₀ * ‖x - z‖ ^ ((m + 1 : ℝ) - n) := by
        rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
          integral_mul_const, integral_const_mul, integral_Ioi_rpow_of_lt hexp hc]
        have hexp_eq : -(n : ℝ) - 1 + 1 = -(n : ℝ) := by ring
        rw [hexp_eq, Real.div_rpow hxz_pos.le hd_pos.le, Real.rpow_neg hxz_pos.le,
          Real.rpow_neg hd_pos.le, Real.rpow_natCast, Real.rpow_natCast]
        have hrpow : ‖x - z‖ ^ ((m + 1 : ℝ) - n) = (‖x - z‖ ^ n)⁻¹ * ‖x - z‖ ^ (m + 1) := by
          rw [← Real.rpow_natCast ‖x - z‖ n, ← Real.rpow_neg hxz_pos.le,
            ← Real.rpow_natCast ‖x - z‖ (m + 1), ← Real.rpow_add hxz_pos]
          congr 1; push_cast; ring
        rw [hrpow]
        dsimp only [C₀]
        field_simp [hn_real_pos.ne']
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      exact hmono.trans (hset.trans_eq heval)
  have hF₂_int : Integrable (fun q : E × ℝ => F₂ q.2 q.1)
      ((μ.restrict K).prod (volume.restrict (Ioc (0 : ℝ) 1))) :=
    (integrable_prod_iff hF₂_meas).2 ⟨hF₂_inner_int, hF₂_outer_int⟩
  have hstepE : ∫ s in Ioc (0 : ℝ) 1, ∫ z in K, F₂ s z ∂μ =
      ∫ z in K, (∫ s in Ioc (0 : ℝ) 1, F₂ s z) ∂μ :=
    (integral_integral_swap hF₂_int).symm
  -- Step F: pull `(m!)⁻¹` and `fullContractL m (x - z) (G z)` into the kernel and extend from `K`
  -- to `Ω`.
  have hstepF : (m.factorial : ℝ)⁻¹ * ∫ z in K, (∫ s in Ioc (0 : ℝ) 1, F₂ s z) ∂μ =
      ∫ z in K, sobolevRepresentationKernel φ m x z (G z) ∂μ := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hK_meas fun z _ => ?_
    have hpt_s : (fun s => F₂ s z) = fun s =>
        (s ^ (-(n : ℝ) - 1) * φ (x + s⁻¹ • (z - x))) *
          IteratedGradient.fullContractL m (x - z) (G z) := rfl
    rw [hpt_s, integral_mul_const]
    dsimp only [sobolevRepresentationKernel, sobolevRepresentationScalarKernel]
    rw [smul_apply, smul_eq_mul]
    ring
  have hK_to_Ω : ∫ z in K, sobolevRepresentationKernel φ m x z (G z) ∂μ =
      ∫ z in Ω, sobolevRepresentationKernel φ m x z (G z) ∂μ := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hK_sub
      fun z hz => ?_).symm
    have hz_not : z ∉ convexHull ℝ (insert x (tsupport φ)) := fun hmem =>
      hz.2 (subset_closure ((convexHull_mono (insert_subset_insert hsupp_r)) hmem))
    rw [sobolevRepresentationKernel_eq_zero_of_notMem_convexHull m hz_not, zero_apply]
  calc f x - ∫ y, taylorPolynomial m f y x * φ y ∂μ
      = ∫ y in closedBall x₀ r, (f x - taylorPolynomial m f y x) * φ y ∂μ := hsub_int
    _ = (m.factorial : ℝ)⁻¹ * ∫ y in closedBall x₀ r, (∫ s in Ioc (0 : ℝ) 1, F₁ y s) ∂μ :=
        hstepB
    _ = (m.factorial : ℝ)⁻¹ * ∫ s in Ioc (0 : ℝ) 1, ∫ y in closedBall x₀ r, F₁ y s ∂μ := by
        rw [hstepC]
    _ = (m.factorial : ℝ)⁻¹ * ∫ s in Ioc (0 : ℝ) 1, ∫ z in K, F₂ s z ∂μ := by
        rw [setIntegral_congr_fun measurableSet_Ioc hstepD]
    _ = (m.factorial : ℝ)⁻¹ * ∫ z in K, (∫ s in Ioc (0 : ℝ) 1, F₂ s z) ∂μ := by rw [hstepE]
    _ = ∫ z in K, sobolevRepresentationKernel φ m x z (G z) ∂μ := hstepF
    _ = ∫ z in Ω, sobolevRepresentationKernel φ m x z (G z) ∂μ := hK_to_Ω

/-- Set-integral form of the smooth Sobolev representation formula when `tsupport φ ⊆ Ω`. -/
theorem sub_setIntegral_taylorPolynomial_eq_setIntegral_sobolevRepresentationKernel
    {Ω : Set E} (hΩ : IsOpen Ω) {m : ℕ} {φ f : E → ℝ} (hφ : Continuous φ)
    (hsupp : HasCompactSupport φ) (hΩ_supp : tsupport φ ⊆ Ω) (hint1 : ∫ y, φ y ∂μ = 1)
    {x₀ : E} {ρ : ℝ} (hsupp_ball : tsupport φ ⊆ ball x₀ ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω)
    (hf : ContDiffOn ℝ (m + 1) f Ω) {x : E} (hx : x ∈ Ω) :
    f x - ∫ y in Ω, taylorPolynomial m f y x * φ y ∂μ =
      ∫ z in Ω, sobolevRepresentationKernel φ m x z (iteratedGradientChain f m z) ∂μ := by
  have heq : ∫ y in Ω, taylorPolynomial m f y x * φ y ∂μ =
      ∫ y, taylorPolynomial m f y x * φ y ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hΩ_supp h)), mul_zero]
  rw [heq]
  exact sub_integral_taylorPolynomial_eq_setIntegral_sobolevRepresentationKernel
    hΩ hφ hsupp hint1 hsupp_ball hstar hf hx

end Smooth

/-! ### Sobolev representation formula on `W^{m+1,p}(Ω)` -/

section AveragedTaylor

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
  {Ω : Opens (EuclideanSpace ℝ ι)}

/-- Auxiliary `L¹` Sobolev representation formula proved by Meyers–Serrin density from
`sub_integral_taylorPolynomial_eq_setIntegral_sobolevRepresentationKernel`. -/
private theorem sub_averagedTaylorPolynomial_value_ae_eq_setIntegral_sobolevRepresentationKernel_aux
    [Nonempty ι] (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ)
    (hsupp : HasCompactSupport φ) (hΩ_supp : tsupport φ ⊆ Ω) (hint1 : ∫ y, φ y ∂μ = 1)
    {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ} (hsupp_ball : tsupport φ ⊆ ball x₀ ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω)
    (u : Wkp μ Ω 1 (m + 1)) :
    (fun x => Wkp.value (m + 1) u x -
      (averagedTaylorPolynomial (μ.restrict Ω) m φ hφ hsupp (Wkp.value (m + 1) u) :
        EuclideanSpace ℝ ι → ℝ) x) =ᵐ[μ.restrict Ω]
      fun x => ∫ z in Ω,
        sobolevRepresentationKernel φ m x z (Wkp.iteratedGradient m u z) ∂μ := by
  have : Nontrivial (EuclideanSpace ℝ ι) := inferInstance
  let K := sobolevRepresentationKernel φ m
  have hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((μ.restrict Ω).prod (μ.restrict Ω)) :=
    aestronglyMeasurable_uncurry_sobolevRepresentationKernel hφ.continuous m
  obtain ⟨B, hB⟩ := hsupp.isCompact.exists_bound_of_continuousOn hφ.continuous.continuousOn
  let B' := max B 0
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hφ_bd : ∀ y ∈ (Ω : Set (EuclideanSpace ℝ ι)), ‖φ y‖ ≤ B' := fun y _ => by
    by_cases hy : y ∈ tsupport φ
    · exact (hB y hy).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
      exact hB'0
  let C : ℝ := (m.factorial : ℝ)⁻¹ * B' * Metric.diam (Ω : Set (EuclideanSpace ℝ ι)) ^
    Module.finrank ℝ (EuclideanSpace ℝ ι) / Module.finrank ℝ (EuclideanSpace ℝ ι)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg (by positivity) hB'0)
    (pow_nonneg Metric.diam_nonneg _)) (Nat.cast_nonneg _)
  have hK_bd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ ι)),
      ∀ z ∈ (Ω : Set (EuclideanSpace ℝ ι)), x ≠ z →
        ‖K x z‖ ≤ C * ‖x - z‖ ^ ((m + 1 : ℝ) - Module.finrank ℝ (EuclideanSpace ℝ ι)) :=
    fun x hx z _ _ => norm_sobolevRepresentationKernel_le hΩ_bdd hφ.continuous
      ((subset_tsupport _).trans hΩ_supp) hB'0 hφ_bd (subset_closure hx) z
  let P : Wkp μ Ω 1 (m + 1) →L[ℝ] Lp ℝ 1 (μ.restrict Ω) :=
    ((Wkp.valueL (mu := μ) (Omega := Ω) (p := 1) 0).comp
      (Wkp.polynomialL hΩ_bdd 0 m)).comp
      ((averagedTaylorPolynomial (μ.restrict Ω) m φ hφ hsupp).comp (Wkp.valueL (m + 1)))
  let L₁ : Wkp μ Ω 1 (m + 1) →L[ℝ] Lp ℝ 1 (μ.restrict Ω) := Wkp.valueL (m + 1) - P
  let L₂ : Wkp μ Ω 1 (m + 1) →L[ℝ] Lp ℝ 1 (μ.restrict Ω) :=
    (integralOperatorLpOfRieszBound Ω.isOpen.measurableSet hΩ_bdd K 1 hK_meas
      (α := (m + 1 : ℝ)) (by positivity) hC hK_bd).comp (Wkp.iteratedGradientL m)
  have hdense : ∀ v ∈ {v : Wkp μ Ω 1 (m + 1) | ∃ f : EuclideanSpace ℝ ι → ℝ,
      ContDiffOn ℝ ∞ f Ω ∧
        (Wkp.value (m + 1) v : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f},
      L₁ v = L₂ v := by
    rintro v ⟨f, hf, hv⟩
    have hf_m1 : ContDiffOn ℝ (m + 1) f Ω := hf.of_le (by simp)
    have hf_m : ContDiffOn ℝ m f Ω := hf.of_le (by simp)
    have hL₁ : (L₁ v : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω]
        fun x => f x - ∫ y, taylorPolynomial m f y x * φ y ∂μ := by
      have hsub := Lp.coeFn_sub (Wkp.valueL (m + 1) v) (P v)
      have hP : (P v : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω]
          (averagedTaylorPolynomial (μ.restrict Ω) m φ hφ hsupp (Wkp.value (m + 1) v) :
            EuclideanSpace ℝ ι → ℝ) := by
        dsimp only [P]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.comp_apply, Wkp.valueL_apply, Wkp.valueL_apply]
        exact Wkp.value_polynomialL_ae (mu := μ) (Omega := Ω) (p := 1) hΩ_bdd 0 m _
      filter_upwards [hsub, hv, hP] with x hx_sub hx_v hx_P
      dsimp only [L₁]
      rw [sub_apply, hx_sub, Pi.sub_apply, Wkp.valueL_apply, hx_v, hx_P,
        averagedTaylorPolynomial_restrict_eq_integral_taylorPolynomial hφ hsupp hΩ_supp
          (fun _y hy => hf_m.contDiffAt (Ω.isOpen.mem_nhds (hΩ_supp hy))) hv x]
    have hL₂ : (L₂ v : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω]
        fun x => ∫ z in Ω, K x z (iteratedGradientChain f m z) ∂μ := by
      have hcoe := coeFn_integralOperatorLpOfRieszBound (hΩ := Ω.isOpen.measurableSet)
        (hb := hΩ_bdd) (K := K) (p := 1) (hK_meas := hK_meas)
        (hα := (by positivity : (0 : ℝ) < m + 1)) (hC := hC) (hK := hK_bd)
        (Wkp.iteratedGradientL m v)
      have hgrad := Wkp.iteratedGradient_ae_eq_of_contDiffOn m v hf_m1 hv
      filter_upwards [hcoe] with x hx_coe
      dsimp only [L₂, ContinuousLinearMap.comp_apply]
      rw [hx_coe, Wkp.iteratedGradientL_apply]
      exact integral_congr_ae (hgrad.mono fun z hz => by dsimp only; rw [hz])
    refine Lp.ext ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hL₁, hL₂] with x hx hx₁ hx₂
    rw [hx₁, hx₂]
    exact sub_integral_taylorPolynomial_eq_setIntegral_sobolevRepresentationKernel
      Ω.isOpen hφ.continuous hsupp hint1 hsupp_ball hstar hf_m1 hx
  have hLeq : L₁ = L₂ := DFunLike.coe_injective <|
    Continuous.ext_on (Wkp.dense_contDiffOn_representatives ENNReal.one_ne_top (m + 1))
      L₁.continuous L₂.continuous hdense
  have hu_eq :=
    congrArg (fun T : Wkp μ Ω 1 (m + 1) →L[ℝ] Lp ℝ 1 (μ.restrict Ω) => T u) hLeq
  have hL₁_u : (L₁ u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] fun x =>
      Wkp.value (m + 1) u x -
        (averagedTaylorPolynomial (μ.restrict Ω) m φ hφ hsupp (Wkp.value (m + 1) u) :
          EuclideanSpace ℝ ι → ℝ) x := by
    have hsub := Lp.coeFn_sub (Wkp.valueL (m + 1) u) (P u)
    have hP : (P u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω]
        (averagedTaylorPolynomial (μ.restrict Ω) m φ hφ hsupp (Wkp.value (m + 1) u) :
          EuclideanSpace ℝ ι → ℝ) := by
      dsimp only [P]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, Wkp.valueL_apply, Wkp.valueL_apply]
      exact Wkp.value_polynomialL_ae (mu := μ) (Omega := Ω) (p := 1) hΩ_bdd 0 m _
    filter_upwards [hsub, hP] with x hx_sub hx_P
    dsimp only [L₁]
    rw [sub_apply, hx_sub, Pi.sub_apply, Wkp.valueL_apply, hx_P]
  have hL₂_u : (L₂ u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] fun x =>
      ∫ z in Ω, K x z (Wkp.iteratedGradient m u z) ∂μ := by
    have hcoe := coeFn_integralOperatorLpOfRieszBound (hΩ := Ω.isOpen.measurableSet)
      (hb := hΩ_bdd) (K := K) (p := 1) (hK_meas := hK_meas)
      (hα := (by positivity : (0 : ℝ) < m + 1)) (hC := hC) (hK := hK_bd)
      (Wkp.iteratedGradientL m u)
    filter_upwards [hcoe] with x hx_coe
    dsimp only [L₂, ContinuousLinearMap.comp_apply]
    rw [hx_coe, Wkp.iteratedGradientL_apply]
  filter_upwards [hL₁_u, hL₂_u] with x hx₁ hx₂
  rw [← hx₁, hu_eq, hx₂]

/-- **Sobolev integral representation formula on `W^{m+1,p}(Ω)` (`1 ≤ p ≤ ∞`).**
On a bounded open set `Ω` star-convex with respect to `ball x₀ ρ` containing `tsupport φ` (with
`φ` of class `C^m` and `∫ φ = 1`), for every `u : Wkp μ Ω p (m + 1)` we have almost everywhere
on `Ω`:
`(Wkp.value (m + 1) u) x - (Q^m u) x =`
`∫ z in Ω, sobolevRepresentationKernel φ m x z (Wkp.iteratedGradient m u z) ∂μ`. -/
theorem sub_averagedTaylorPolynomialLp_value_ae_eq_setIntegral_sobolevRepresentationKernel
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ)
    (hsupp : HasCompactSupport φ) (hΩ_supp : tsupport φ ⊆ Ω) (hint1 : ∫ y, φ y ∂μ = 1)
    {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ} (hsupp_ball : tsupport φ ⊆ ball x₀ ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω)
    (u : Wkp μ Ω p (m + 1)) :
    (fun x => Wkp.value (m + 1) u x -
      (averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value (m + 1) u) :
        EuclideanSpace ℝ ι → ℝ) x) =ᵐ[μ.restrict Ω]
      fun x => ∫ z in Ω,
        sobolevRepresentationKernel φ m x z (Wkp.iteratedGradient m u z) ∂μ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · let f : EuclideanSpace ℝ ι → ℝ := fun _ => Wkp.value (m + 1) u 0
    have hf : ContDiffOn ℝ (m + 1) f Ω := contDiffOn_const
    have hf_m : ContDiffOn ℝ m f Ω := contDiffOn_const
    have hu : (Wkp.value (m + 1) u : EuclideanSpace ℝ ι → ℝ) =ᵐ[μ.restrict Ω] f :=
      ae_of_all _ fun y => congrArg (Wkp.value (m + 1) u) (Subsingleton.elim y 0)
    have hgrad := Wkp.iteratedGradient_ae_eq_of_contDiffOn m u hf hu
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, hu] with x hx hx_u
    rw [hx_u, averagedTaylorPolynomialLp_restrict_eq_integral_taylorPolynomial p hφ hsupp hΩ_supp
      (fun _y hy => hf_m.contDiffAt (Ω.isOpen.mem_nhds (hΩ_supp hy))) hu x,
      sub_integral_taylorPolynomial_eq_setIntegral_sobolevRepresentationKernel
        Ω.isOpen hφ.continuous hsupp hint1 hsupp_ball hstar hf hx]
    exact integral_congr_ae (hgrad.symm.mono fun z hz => by dsimp only; rw [hz])
  · have : IsFiniteMeasure (μ.restrict (Ω : Set (EuclideanSpace ℝ ι))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
    let u₁ : Wkp μ Ω 1 (m + 1) :=
      Wkp.ofExponentLEL (Fact.out : (1 : ℝ≥0∞) ≤ p) (m + 1) u
    have hval := Wkp.value_ofExponentLEL_ae (Fact.out : (1 : ℝ≥0∞) ≤ p) (m + 1) u
    have hgrad := Wkp.iteratedGradient_ofExponentLEL_ae (Fact.out : (1 : ℝ≥0∞) ≤ p) m u
    have hQ : (averagedTaylorPolynomial (μ.restrict Ω) m φ hφ hsupp (Wkp.value (m + 1) u₁) :
        EuclideanSpace ℝ ι → ℝ) =
        averagedTaylorPolynomialLp (μ.restrict Ω) p m φ hφ hsupp (Wkp.value (m + 1) u) := by
      ext x
      rw [averagedTaylorPolynomial_apply, averagedTaylorPolynomialLp_apply]
      exact integral_congr_ae (hval.mono fun y hy => by dsimp only [u₁]; rw [hy])
    have haux :=
      sub_averagedTaylorPolynomial_value_ae_eq_setIntegral_sobolevRepresentationKernel_aux
        hΩ_bdd hφ hsupp hΩ_supp hint1 hsupp_ball hstar u₁
    filter_upwards [haux, hval] with x hx_aux hx_val
    rw [← hx_val, ← hQ, hx_aux]
    exact integral_congr_ae (hgrad.mono fun z hz => by dsimp only [u₁]; rw [hz])

/-- **`L¹` Sobolev integral representation formula on `W^{m+1,1}(Ω)`.** -/
theorem sub_averagedTaylorPolynomial_value_ae_eq_setIntegral_sobolevRepresentationKernel
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    {m : ℕ} {φ : EuclideanSpace ℝ ι → ℝ} (hφ : ContDiff ℝ m φ)
    (hsupp : HasCompactSupport φ) (hΩ_supp : tsupport φ ⊆ Ω) (hint1 : ∫ y, φ y ∂μ = 1)
    {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ} (hsupp_ball : tsupport φ ⊆ ball x₀ ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω)
    (u : Wkp μ Ω 1 (m + 1)) :
    (fun x => Wkp.value (m + 1) u x -
      (averagedTaylorPolynomial (μ.restrict Ω) m φ hφ hsupp (Wkp.value (m + 1) u) :
        EuclideanSpace ℝ ι → ℝ) x) =ᵐ[μ.restrict Ω]
      fun x => ∫ z in Ω,
        sobolevRepresentationKernel φ m x z (Wkp.iteratedGradient m u z) ∂μ := by
  simpa only [averagedTaylorPolynomialLp_one] using
    sub_averagedTaylorPolynomialLp_value_ae_eq_setIntegral_sobolevRepresentationKernel
      1 hΩ_bdd hφ hsupp hΩ_supp hint1 hsupp_ball hstar u

/-- **Sobolev integral representation formula with the canonical normalized ball bump
`(ballBump x₀ hρ).normed μ` on `W^{m+1,p}(Ω)`.** -/
theorem sub_averagedTaylorPolynomialLp_normed_ballBump_value_ae_eq_setIntegral
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hΩ_bdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι)))
    (hne : (Ω : Set (EuclideanSpace ℝ ι)).Nonempty)
    {m : ℕ} {x₀ : EuclideanSpace ℝ ι} {ρ : ℝ} (hρ : 0 < ρ)
    (hstar : ∀ y ∈ ball x₀ ρ, StarConvex ℝ y Ω)
    (u : Wkp μ Ω p (m + 1)) :
    (fun x => Wkp.value (m + 1) u x -
      (averagedTaylorPolynomialLp (μ.restrict Ω) p m ((ballBump x₀ hρ).normed μ)
        ((ballBump x₀ hρ).contDiff_normed (n := (m : ℕ)))
        (ballBump x₀ hρ).hasCompactSupport_normed (Wkp.value (m + 1) u) :
        EuclideanSpace ℝ ι → ℝ) x) =ᵐ[μ.restrict Ω]
      fun x => ∫ z in Ω, sobolevRepresentationKernel ((ballBump x₀ hρ).normed μ) m x z
        (Wkp.iteratedGradient m u z) ∂μ :=
  sub_averagedTaylorPolynomialLp_value_ae_eq_setIntegral_sobolevRepresentationKernel
    p hΩ_bdd ((ballBump x₀ hρ).contDiff_normed (n := (m : ℕ)))
    (ballBump x₀ hρ).hasCompactSupport_normed
    ((tsupport_normed_ballBump_subset_ball μ x₀ hρ).trans
      (Set.Nonempty.subset_of_forall_starConvex hne hstar))
    (ballBump x₀ hρ).integral_normed
    (tsupport_normed_ballBump_subset_ball μ x₀ hρ) hstar u

end AveragedTaylor

/-! ### Examples -/

section Examples

/-- In a `0`-dimensional (empty-index) Euclidean space, `sobolevRepresentationKernel` vanishes
identically. -/
example (φ : EuclideanSpace ℝ Empty → ℝ) (m : ℕ) (x z : EuclideanSpace ℝ Empty) :
    sobolevRepresentationKernel φ m x z = 0 :=
  sobolevRepresentationKernel_eq_zero_of_subsingleton φ m x z

/-- Explicit chunkiness Riesz bound in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) on a ball `ball 0 R`
with radius `R > 0` and `(ballBump 0 hR).normed volume`, where `diam (ball 0 R) ≤ 2 * R`. -/
example {m : ℕ} {R : ℝ} (hR : 0 < R) (x z : EuclideanSpace ℝ (Fin 2))
    (hx : x ∈ closedBall 0 R) :
    ‖sobolevRepresentationKernel ((ballBump (0 : EuclideanSpace ℝ (Fin 2)) hR).normed volume)
        m x z‖ ≤
      ((m.factorial : ℝ)⁻¹ *
          (4 ^ 2 / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) *
          2 ^ 2 / 2) *
        ‖x - z‖ ^ ((m + 1 : ℝ) - 2) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    rw [finrank_euclideanSpace_fin]
  have hdiam : Metric.diam (ball (0 : EuclideanSpace ℝ (Fin 2)) R) ≤ 2 * R :=
    Metric.diam_ball hR.le
  have hcl : x ∈ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) R) := by
    rwa [closure_ball 0 hR.ne']
  simpa only [hfin, Nat.cast_ofNat] using
    norm_sobolevRepresentationKernel_normed_ballBump_le (μ := volume) isBounded_ball m hR
      Subset.rfl hdiam hcl z

/-- On a 1D interval `(-1, 1)`, the `W^{1,2}` representation formula expresses
`u - Q^0 u` via `sobolevRepresentationKernel` with `(ballBump 0 one_pos).normed volume`. -/
example (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩ 2 1) :
    (fun x => Wkp.value 1 u x -
      (averagedTaylorPolynomialLp
        ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (ball 0 1))
        2 0 ((ballBump (0 : EuclideanSpace ℝ (Fin 1)) one_pos).normed volume)
        ((ballBump (0 : EuclideanSpace ℝ (Fin 1)) one_pos).contDiff_normed (n := (0 : ℕ)))
        (ballBump (0 : EuclideanSpace ℝ (Fin 1)) one_pos).hasCompactSupport_normed
        (Wkp.value 1 u) : EuclideanSpace ℝ (Fin 1) → ℝ) x) =ᵐ[
          (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (ball 0 1)]
      fun x => ∫ z in ball (0 : EuclideanSpace ℝ (Fin 1)) 1,
        sobolevRepresentationKernel
          ((ballBump (0 : EuclideanSpace ℝ (Fin 1)) one_pos).normed volume) 0 x z
          (Wkp.iteratedGradient 0 u z) :=
  sub_averagedTaylorPolynomialLp_normed_ballBump_value_ae_eq_setIntegral
    (Ω := ⟨ball (0 : EuclideanSpace ℝ (Fin 1)) 1, isOpen_ball⟩) 2 isBounded_ball
    ⟨0, mem_ball_self one_pos⟩ one_pos
    (fun _y hy => (convex_ball (0 : EuclideanSpace ℝ (Fin 1)) 1).starConvex hy) u

end Examples

end TauCeti
