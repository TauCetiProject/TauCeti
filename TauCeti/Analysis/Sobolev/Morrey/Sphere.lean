/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.AlgebraicTopology.Sphere.Zero
import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
import TauCeti.Analysis.InnerProductSpace.LinearIsometry
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.FDeriv
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Analysis.Normed.MulAction
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere.Shell
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Topology.ContinuousMap.Compact
import TauCeti.Topology.EMetricSpace.Rpow
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Morrey's inequality on spheres

Let `E` be a real inner product space of finite dimension `d`. The unit sphere has dimension
`d - 1`, so for `p > d - 1` Morrey's inequality holds on it: for `f : E → F` of class `C¹` near the
unit sphere `S`,

`‖f x‖ ^ p ≤ C ∫_S (‖f‖ ^ p + ‖Df‖ ^ p)`, `x ∈ S`

(`TauCeti.exists_enorm_rpow_le_mul_lintegral_toSphere`). Here `Df` is the derivative of `f` in the
ambient space `E`, whose norm dominates that of the derivative along the sphere; the integral is
therefore not the intrinsic `W^{1,p}` norm of the restriction of `f` to `S`. The exponent `p = d`,
which is critical for functions on `E`, is allowed here. Hence a sequence of `C¹` maps,
with values in a complete space, that converges in `W^{1,p}` of a shell `{a < ‖x‖ < b}` has a
subsequence that converges uniformly on almost every sphere
(`TauCeti.exists_tendsto_ae_exists_tendstoUniformly_sphere`). When `p ≤ d` the sequence need not be
uniformly bounded, nor its limit locally bounded, near a point of `E`. In particular such a limit of
`C¹` maps has a continuous representative on almost every sphere.

The inequality on the sphere is reduced to Morrey's inequality on a ball of a hyperplane. Extend
`f` to `E \ {0}` by `g x = f (‖x‖⁻¹ • x)`, and let `e ∈ S`. On each affine hyperplane `t e + eᗮ`,
`1 < t < 2`, Morrey's inequality in dimension `d - 1` bounds `g (t e) = f e` by the `W^{1,p}` norm
of `g` over the ball of radius one about `t e`. Averaging over `t` bounds it by the `W^{1,p}` norm
of `g` over a shell, which polar coordinates turn into an integral over `S`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.20.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module NormedSpace Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0}

/-! ### Morrey's inequality on the unit sphere -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `y` orthogonal to the unit vector `e` with `‖y‖ < 1`, and `1 < t < 2`, the point
`y + t • e` has norm between `1` and `3`. -/
private theorem norm_add_smul_mem_Ioo {e : E} (he : ‖e‖ = 1) (y : (ℝ ∙ e)ᗮ) (hy : ‖y‖ < 1)
    {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) : ‖(y : E) + t • e‖ ∈ Ioo (1 : ℝ) 3 := by
  have hinner : ⟪(y : E) + t • e, e⟫_ℝ = t := by
    rw [real_inner_comm, inner_add_smul e he]
  refine ⟨ht.1.trans_le ?_, ?_⟩
  · simpa [hinner, he] using real_inner_le_norm ((y : E) + t • e) e
  · have hte : ‖t • e‖ = t := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
    have hy' : ‖(y : E)‖ < 1 := by simpa using hy
    linarith [norm_add_le (y : E) (t • e), ht.2]

omit [FiniteDimensional ℝ E] in
/-- Morrey's inequality on the ball of radius one about `t • e` in the hyperplane `t • e + eᗮ`,
`1 < t < 2`, which lies in the shell `1 < ‖x‖ < 3`. -/
private theorem enorm_rpow_le_mul_lintegral_slice {e : E} (he : ‖e‖ = 1) {ν : Measure (ℝ ∙ e)ᗮ}
    {C : ℝ≥0} (hC : ∀ u : (ℝ ∙ e)ᗮ → F, ContDiff ℝ 1 u → ‖u 0‖ₑ ^ (p : ℝ) ≤
      C * ∫⁻ y in ball 0 1, (‖u y‖ₑ ^ (p : ℝ) + ‖fderiv ℝ u y‖ₑ ^ (p : ℝ)) ∂ν)
    {g : E → F} (hg : ContDiffOn ℝ 1 g {0}ᶜ) {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
    ‖g (t • e)‖ₑ ^ (p : ℝ) ≤ C * ∫⁻ y : (ℝ ∙ e)ᗮ, ((fun x : E ↦ ‖x‖) ⁻¹' Ioo 1 3).indicator
      (fun x ↦ ‖g x‖ₑ ^ (p : ℝ) + ‖fderiv ℝ g x‖ₑ ^ (p : ℝ)) ((y : E) + t • e) ∂ν := by
  let u : (ℝ ∙ e)ᗮ → F := fun y ↦ g ((y : E) + t • e)
  have hne : ∀ y : (ℝ ∙ e)ᗮ, (y : E) + t • e ∈ ({0}ᶜ : Set E) := fun y h0 ↦ by
    have h := inner_add_smul e he y t
    rw [mem_singleton_iff.1 h0, inner_zero_right] at h
    linarith [ht.1]
  have hu : ContDiff ℝ 1 u := by
    rw [← contDiffOn_univ]
    exact hg.comp (((ℝ ∙ e)ᗮ.subtypeL.contDiff.add contDiff_const).contDiffOn) fun y _ ↦ hne y
  have hDu : ∀ y, ‖fderiv ℝ u y‖ₑ ≤ ‖fderiv ℝ g ((y : E) + t • e)‖ₑ := fun y ↦ by
    have h1 : DifferentiableAt ℝ g ((y : E) + t • e) :=
      (hg.contDiffAt (isOpen_compl_singleton.mem_nhds (hne y))).differentiableAt one_ne_zero
    have h2 : HasFDerivAt (fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + t • e) (ℝ ∙ e)ᗮ.subtypeL y :=
      (ℝ ∙ e)ᗮ.subtypeL.hasFDerivAt.add_const _
    simp only [u]
    rw [fderiv_fun_comp (g := g) (f := fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + t • e) y h1
      h2.differentiableAt, h2.fderiv, eNorm_le_iff_norm_le]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le _)
  have h0 : u 0 = g (t • e) := by simp only [u, ZeroMemClass.coe_zero, zero_add]
  rw [← h0]
  refine (hC u hu).trans ?_
  gcongr 1
  refine (setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_).trans
    (setLIntegral_le_lintegral (ball 0 1) _)
  rw [indicator_of_mem (mem_preimage.2 (norm_add_smul_mem_Ioo he y (mem_ball_zero_iff.1 hy) ht))]
  exact add_le_add le_rfl (ENNReal.rpow_le_rpow (hDu y) p.coe_nonneg)

/-- Morrey's inequality on the hyperplane slices through `t • e`, integrated: for `g` positively
homogeneous of degree zero along `e`, `‖g e‖ ^ p` is bounded by the integral of
`‖g‖ ^ p + ‖Dg‖ ^ p` over the shell `1 < ‖x‖ < 3`. -/
private theorem exists_enorm_rpow_le_mul_setLIntegral_shell [CompleteSpace F] (hp1 : 1 ≤ p)
    (hp : (finrank ℝ E : ℝ≥0) < p + 1) {e : E} (he : ‖e‖ = 1) :
    ∃ C : ℝ≥0, ∀ g : E → F, ContDiffOn ℝ 1 g {0}ᶜ → (∀ t : ℝ, 0 < t → g (t • e) = g e) →
      ‖g e‖ₑ ^ (p : ℝ) ≤ C * ∫⁻ x in (fun x : E ↦ ‖x‖) ⁻¹' Ioo 1 3,
        (‖g x‖ₑ ^ (p : ℝ) + ‖fderiv ℝ g x‖ₑ ^ (p : ℝ)) ∂μ := by
  have hHp : (finrank ℝ (ℝ ∙ e)ᗮ : ℝ≥0) < p := by
    rw [← (ℝ ∙ e).finrank_add_finrank_orthogonal,
      finrank_span_singleton (norm_ne_zero_iff.1 (by simp [he])), add_comm, Nat.cast_add,
      Nat.cast_one] at hp
    exact lt_of_add_lt_add_right hp
  -- The coordinates `(y, t) ↦ y + t • e` carry a product measure to a multiple of `μ`.
  let T := orthogonalLineEquiv e he
  let ν : Measure (ℝ ∙ e)ᗮ := Measure.addHaar
  have : ((ν.prod volume).map T).IsAddHaarMeasure := T.isAddHaarMeasure_map _
  set c := Measure.addHaarScalarFactor ((ν.prod volume).map T) μ
  have hc : (ν.prod volume).map T = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  obtain ⟨C, hC⟩ := exists_enorm_rpow_le_mul_setLIntegral_ball (F := F) (μ := ν) hp1 hHp
  refine ⟨C * c, fun g hg hge ↦ ?_⟩
  set Φ : E → ℝ≥0∞ := fun x ↦ ‖g x‖ₑ ^ (p : ℝ) + ‖fderiv ℝ g x‖ₑ ^ (p : ℝ)
  set A : Set E := (fun x : E ↦ ‖x‖) ⁻¹' Ioo 1 3
  have hA : MeasurableSet A := measurableSet_preimage_norm_Ioo
  have hA0 : A ⊆ {0}ᶜ := fun x hx h0 ↦ by
    simp only [mem_singleton_iff.1 h0, A, mem_preimage, norm_zero, mem_Ioo] at hx
    linarith [hx.1]
  have hΦm : Measurable (A.indicator Φ) := ContinuousOn.measurable_indicator
    ((ENNReal.continuous_rpow_const.comp_continuousOn (hg.continuousOn.mono hA0).eNorm).add
      (ENNReal.continuous_rpow_const.comp_continuousOn
        ((hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).mono hA0).eNorm)) hA
  have hslice : ∀ t ∈ Ioo (1 : ℝ) 2, ‖g e‖ₑ ^ (p : ℝ) ≤
      C * ∫⁻ y, A.indicator Φ (T (y, t)) ∂ν := fun t ht ↦ by
    simpa only [T, orthogonalLineEquiv_apply, hge t (zero_lt_one.trans ht.1)] using
      enorm_rpow_le_mul_lintegral_slice he (fun u hu ↦ hC u 0 hu.contDiffOn) hg ht
  calc ‖g e‖ₑ ^ (p : ℝ) = ∫⁻ _t in Ioo (1 : ℝ) 2, ‖g e‖ₑ ^ (p : ℝ) := by
        rw [setLIntegral_const, Real.volume_Ioo]
        norm_num
    _ ≤ ∫⁻ t in Ioo (1 : ℝ) 2, C * ∫⁻ y, A.indicator Φ (T (y, t)) ∂ν :=
        setLIntegral_mono' measurableSet_Ioo hslice
    _ ≤ C * ∫⁻ t : ℝ, ∫⁻ y, A.indicator Φ (T (y, t)) ∂ν := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        gcongr 1
        exact setLIntegral_le_lintegral _ _
    _ = C * ∫⁻ x, A.indicator Φ x ∂(c • μ) := by
        rw [← hc, lintegral_map hΦm T.continuous.measurable,
          lintegral_prod_symm' (fun z ↦ A.indicator Φ (T z)) (hΦm.comp T.continuous.measurable)]
    _ = _ := by
        rw [lintegral_smul_measure, lintegral_indicator hA, ENNReal.smul_def, smul_eq_mul,
          ← mul_assoc, ← ENNReal.coe_mul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The chain rule for `f ∘ normalize ∘ L` with `L` a linear isometry, as a bound of norms. -/
private theorem enorm_fderiv_comp_normalize_comp_le (L : E ≃ₗᵢ[ℝ] E) {f : E → F} {y : E}
    (hy : L y ≠ 0) (hf : ContDiffAt ℝ 1 f (normalize (L y))) :
    ‖fderiv ℝ (fun y ↦ f (normalize (L y))) y‖ₑ ≤
      ‖fderiv ℝ (normalize : E → E) (L y)‖ₑ * ‖fderiv ℝ f (normalize (L y))‖ₑ := by
  have h1 := hf.differentiableAt one_ne_zero
  have h2 := (contDiffAt_normalize (n := 1) hy).differentiableAt one_ne_zero
  have hLn : ‖(L.toContinuousLinearEquiv : E →L[ℝ] E)‖ₑ ≤ 1 := by
    rw [← eNorm_one (G := ℝ), eNorm_le_iff_norm_le, norm_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
  rw [fderiv_fun_comp (g := f) (f := fun y ↦ normalize (L y)) y h1
      (DifferentiableAt.fun_comp' y h2 L.differentiableAt),
    fderiv_fun_comp (g := normalize) (f := L) y h2 L.differentiableAt, L.fderiv, mul_comm]
  refine (ContinuousLinearMap.opENorm_comp_le _ _).trans ?_
  gcongr
  exact (ContinuousLinearMap.opENorm_comp_le _ _).trans (mul_le_of_le_one_right' hLn)

omit [FiniteDimensional ℝ E] in
/-- For `f` of class `C¹` near the unit sphere, the density `‖f‖ ^ p + c ‖Df‖ ^ p` on the sphere,
extended by zero, is measurable. -/
private theorem measurable_indicator_sphere_enorm_rpow_add {f : E → F}
    (hf : ∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 f x) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measurable ((sphere (0 : E) 1).indicator fun z ↦
      ‖f z‖ₑ ^ (p : ℝ) + c * ‖fderiv ℝ f z‖ₑ ^ (p : ℝ)) := by
  have h₀ : ContinuousOn f (sphere 0 1) := fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt
  have h₁ : ContinuousOn (fderiv ℝ f) (sphere 0 1) := fun z hz ↦
    ((hf z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  exact ContinuousOn.measurable_indicator
    ((ENNReal.continuous_rpow_const.comp_continuousOn h₀.eNorm).add
      ((ENNReal.continuous_const_mul hc).comp_continuousOn
        (ENNReal.continuous_rpow_const.comp_continuousOn h₁.eNorm)))
    isClosed_sphere.measurableSet

/-- Morrey's inequality for the extension `f ∘ normalize` of `f`, homogeneous of degree zero, on the
shell `1 < ‖x‖ < 3`. -/
private theorem exists_enorm_rpow_le_mul_setLIntegral_shell_comp_normalize [Nontrivial E]
    [CompleteSpace F] (hp1 : 1 ≤ p) (hp : (finrank ℝ E : ℝ≥0) < p + 1) :
    ∃ C K : ℝ≥0, ∀ f : E → F, (∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 f x) →
      Measurable ((sphere (0 : E) 1).indicator fun z ↦
        ‖f z‖ₑ ^ (p : ℝ) + (K : ℝ≥0∞) ^ (p : ℝ) * ‖fderiv ℝ f z‖ₑ ^ (p : ℝ)) ∧
      ∀ x : sphere (0 : E) 1, ‖f x‖ₑ ^ (p : ℝ) ≤
        C * ∫⁻ y in (fun x : E ↦ ‖x‖) ⁻¹' Ioo 1 3, (sphere (0 : E) 1).indicator (fun z ↦
          ‖f z‖ₑ ^ (p : ℝ) + (K : ℝ≥0∞) ^ (p : ℝ) * ‖fderiv ℝ f z‖ₑ ^ (p : ℝ))
            (normalize y) ∂μ := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨C, hC⟩ := exists_enorm_rpow_le_mul_setLIntegral_shell (F := F) (μ := μ) hp1 hp he
  -- The derivative of the normalization is bounded on the shell.
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ x : E, ‖x‖ ∈ Ioo (1 : ℝ) 3 →
      ‖fderiv ℝ (normalize : E → E) x‖ₑ ≤ K := ⟨2, fun x hx ↦ by
    have hx0 : 0 < ‖x‖ := zero_lt_one.trans hx.1
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
    exact (norm_fderiv_normalize_le (norm_pos_iff.1 hx0)).trans
      (div_le_self zero_le_two hx.1.le)⟩
  refine ⟨C, K, fun f hf ↦ ?_⟩
  have hNS : ∀ y : E, y ≠ 0 → normalize y ∈ sphere (0 : E) 1 := fun y hy ↦
    mem_sphere_zero_iff_norm.2 (norm_normalize hy)
  set Ψ : E → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ ^ (p : ℝ) + (K : ℝ≥0∞) ^ (p : ℝ) * ‖fderiv ℝ f z‖ₑ ^ (p : ℝ)
  have hΨm : Measurable ((sphere (0 : E) 1).indicator Ψ) :=
    measurable_indicator_sphere_enorm_rpow_add hf
      (ENNReal.rpow_ne_top_of_nonneg p.coe_nonneg ENNReal.coe_ne_top)
  refine ⟨hΨm, fun x ↦ ?_⟩
  have hx : ‖(x : E)‖ = 1 := norm_eq_of_mem_sphere x
  -- Rotate `e` to `x`.
  let L : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (e - x))ᗮ.reflection
  have hLμ : MeasurePreserving L μ μ := by
    simpa [L, funext (hyperplaneReflection_eq_reflection_add (e - (x : E)) 0)] using
      measurePreserving_hyperplaneReflection (μ := μ) (e - (x : E)) 0
  have hL0 : ∀ y : E, y ≠ 0 → L y ≠ 0 := fun y hy ↦ by simpa using hy
  let g : E → F := fun y ↦ f (normalize (L y))
  have hg : ContDiffOn ℝ 1 g {0}ᶜ := fun y hy ↦ ((hf _ (hNS _ (hL0 y hy))).comp y
    ((contDiffAt_normalize (hL0 y hy)).comp y L.contDiff.contDiffAt)).contDiffWithinAt
  have hge : ∀ t : ℝ, 0 < t → g (t • e) = f x := fun t ht ↦ by
    simp only [g, map_smul, L, Submodule.reflection_sub (he.trans hx.symm),
      normalize_smul_of_pos ht, normalize_eq_self_of_norm_eq_one hx]
  have hge1 : g e = f x := by simpa using hge 1 one_pos
  set A : Set E := (fun x : E ↦ ‖x‖) ⁻¹' Ioo 1 3
  have hA : MeasurableSet A := measurableSet_preimage_norm_Ioo
  have hbound : ∀ y ∈ A, ‖g y‖ₑ ^ (p : ℝ) + ‖fderiv ℝ g y‖ₑ ^ (p : ℝ) ≤
      (sphere (0 : E) 1).indicator Ψ (normalize (L y)) := fun y hy ↦ by
    have hy0 := hL0 y (norm_pos_iff.1 (zero_lt_one.trans hy.1))
    rw [indicator_of_mem (hNS _ hy0)]
    refine add_le_add le_rfl ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ p.coe_nonneg]
    refine ENNReal.rpow_le_rpow ?_ p.coe_nonneg
    exact (enorm_fderiv_comp_normalize_comp_le L hy0 (hf _ (hNS _ hy0))).trans
      (by gcongr; exact hK _ (by simpa [A] using hy))
  have hLA : L ⁻¹' A = A := by ext y; simp [A]
  rw [← hge1, ← hLμ.setLIntegral_comp_preimage hA
    (f := fun y ↦ (sphere (0 : E) 1).indicator Ψ (normalize y)) (hΨm.comp measurable_normalize),
    hLA]
  refine (hC g hg fun t ht ↦ (hge t ht).trans hge1.symm).trans ?_
  gcongr 1
  exact setLIntegral_mono' hA hbound

/-- `exists_enorm_rpow_le_mul_lintegral_toSphere` for `p ≥ 1` and functions into a complete
space. -/
private theorem exists_enorm_rpow_le_mul_lintegral_toSphere_of_one_le [Nontrivial E]
    [CompleteSpace F] (hp1 : 1 ≤ p) (hp : (finrank ℝ E : ℝ≥0) < p + 1) :
    ∃ C : ℝ≥0, ∀ f : E → F, (∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 f x) →
      ∀ x : sphere (0 : E) 1, ‖f x‖ₑ ^ (p : ℝ) ≤
        C * ∫⁻ θ : sphere (0 : E) 1,
          (‖f θ‖ₑ ^ (p : ℝ) + ‖fderiv ℝ f θ‖ₑ ^ (p : ℝ)) ∂μ.toSphere := by
  obtain ⟨C, K, hCK⟩ :=
    exists_enorm_rpow_le_mul_setLIntegral_shell_comp_normalize (F := F) (μ := μ) hp1 hp
  set k : ℝ≥0∞ := ∫⁻ r in Ioo (1 : ℝ) 3, ENNReal.ofReal (r ^ (finrank ℝ E - 1)) with hk
  have hk' : k ≠ ∞ := by
    refine ((setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal (3 ^ (finrank ℝ E - 1)))
      measurableSet_Ioo fun r hr ↦ ?_).trans_lt ?_).ne
    · exact ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (zero_le_one.trans hr.1.le) hr.2.le _)
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioo_lt_top
  refine ⟨C * (k.toNNReal * (1 + K ^ (p : ℝ))), fun f hf x ↦ ?_⟩
  obtain ⟨hΨm, hCf⟩ := hCK f hf
  refine (hCf x).trans ?_
  rw [setLIntegral_preimage_norm_Ioo_comp_normalize hΨm zero_le_one, ← hk]
  simp only [indicator_of_mem (Subtype.coe_prop _)]
  have h1K : (1 + (K : ℝ≥0∞) ^ (p : ℝ)) = ((1 + K ^ (p : ℝ) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_rpow_of_nonneg _ p.coe_nonneg]
  calc _ ≤ C * (k * ∫⁻ θ : sphere (0 : E) 1, (1 + (K : ℝ≥0∞) ^ (p : ℝ)) *
          (‖f θ‖ₑ ^ (p : ℝ) + ‖fderiv ℝ f θ‖ₑ ^ (p : ℝ)) ∂μ.toSphere) := by
        gcongr with θ
        rw [mul_add]
        exact add_le_add (le_mul_of_one_le_left' le_self_add) (by gcongr; exact le_add_self)
    _ = _ := by
        rw [h1K, lintegral_const_mul' _ _ ENNReal.coe_ne_top, ENNReal.coe_mul, ENNReal.coe_mul,
          ENNReal.coe_toNNReal hk']
        simp only [mul_assoc]

/-- **Morrey's inequality on the unit sphere.** In dimension `d`, for `p > d - 1` there is a
constant `C` such that every `f : E → F` of class `C¹` near the unit sphere `S` satisfies
`‖f x‖ ^ p ≤ C ∫_S (‖f‖ ^ p + ‖Df‖ ^ p)` at every `x ∈ S`. Here `Df` is the derivative of `f` in the
ambient space `E`, whose norm dominates that of the derivative along the sphere. -/
theorem exists_enorm_rpow_le_mul_lintegral_toSphere (hp : (finrank ℝ E : ℝ≥0) < p + 1) :
    ∃ C : ℝ≥0, ∀ f : E → F, (∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 f x) →
      ∀ x : sphere (0 : E) 1, ‖f x‖ₑ ^ (p : ℝ) ≤
        C * ∫⁻ θ : sphere (0 : E) 1,
          (‖f θ‖ₑ ^ (p : ℝ) + ‖fderiv ℝ f θ‖ₑ ^ (p : ℝ)) ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have := sphere_isEmpty_of_subsingleton (x := (0 : E)) (ε := 1)
    exact ⟨0, fun _ _ ↦ isEmptyElim⟩
  rcases (Nat.one_le_iff_ne_zero.2 (finrank_pos (R := ℝ) (M := E)).ne').eq_or_lt with hd | hd
  · -- In dimension one the points of the sphere have positive measure.
    have := discreteTopology_sphere_of_finrank_eq_one hd.symm (0 : E) 1
    have := finite_sphere_of_finrank_eq_one hd.symm (0 : E) 1
    have hm : ∀ x : sphere (0 : E) 1, μ.toSphere {x} ≠ 0 := fun x ↦
      ((isOpen_discrete {x}).measure_pos _ (singleton_nonempty x)).ne'
    obtain ⟨C, hC⟩ := (finite_range fun x : sphere (0 : E) 1 ↦
      (μ.toSphere {x})⁻¹.toNNReal).bddAbove
    refine ⟨C, fun f _ x ↦ ?_⟩
    have hx : (μ.toSphere {x})⁻¹ ≤ C := by
      rw [← ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 (hm x))]
      exact_mod_cast hC (mem_range_self x)
    calc ‖f x‖ₑ ^ (p : ℝ) = (μ.toSphere {x})⁻¹ * (‖f x‖ₑ ^ (p : ℝ) * μ.toSphere {x}) := by
          rw [mul_left_comm, ENNReal.inv_mul_cancel (hm x) (measure_ne_top _ _), mul_one]
      _ = (μ.toSphere {x})⁻¹ * ∫⁻ θ in {x}, ‖f θ‖ₑ ^ (p : ℝ) ∂μ.toSphere := by
          rw [lintegral_singleton]
      _ ≤ _ := mul_le_mul' hx
          ((setLIntegral_le_lintegral _ _).trans (lintegral_mono fun θ ↦ le_self_add))
  · have hp1 : 1 ≤ p := by
      have h2 : (2 : ℝ≥0) ≤ finrank ℝ E := by exact_mod_cast hd
      have := h2.trans_lt hp
      rw [← one_add_one_eq_two] at this
      exact (lt_of_add_lt_add_right this).le
    -- Pass to the completion of `F`, which preserves the norms of `f` and of its derivative.
    obtain ⟨C, hC⟩ := exists_enorm_rpow_le_mul_lintegral_toSphere_of_one_le
      (F := UniformSpace.Completion F) (μ := μ) hp1 hp
    let ι : F →ₗᵢ[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
    refine ⟨C, fun f hf x ↦ ?_⟩
    have hι : ∀ θ : sphere (0 : E) 1, ‖fderiv ℝ (ι ∘ f) θ‖ₑ = ‖fderiv ℝ f θ‖ₑ := fun θ ↦ by
      have h := ι.toContinuousLinearMap.hasFDerivAt.comp (θ : E)
        ((hf θ θ.property).differentiableAt one_ne_zero).hasFDerivAt
      rw [ι.coe_toContinuousLinearMap] at h
      rw [h.fderiv, ← ofReal_norm, ← ofReal_norm, ι.norm_toContinuousLinearMap_comp]
    simpa only [hι, Function.comp_apply, ι.eNorm_map] using
      hC (ι ∘ f) (fun y hy ↦ ι.contDiff.contDiffAt.comp y (hf y hy)) x

/-! ### Uniform convergence on almost every sphere -/

/-- Morrey's inequality on the sphere of radius `r`, for the difference of two functions that are
of class `C¹` near it, in terms of their distances to a pair `(u, D)`. -/
private theorem exists_enorm_sub_rpow_le
    (hp : (finrank ℝ E : ℝ≥0) < p + 1) (r : ℝ) (u : E → F) (D : E → E →L[ℝ] F) :
    ∃ C : ℝ≥0, ∀ v w : E → F, (∀ θ ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 v (r • θ)) →
      (∀ θ ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 w (r • θ)) →
      AEMeasurable (fun θ : sphere (0 : E) 1 ↦ ‖v (r • (θ : E)) - u (r • (θ : E))‖ₑ ^ (p : ℝ) +
        ‖fderiv ℝ v (r • (θ : E)) - D (r • (θ : E))‖ₑ ^ (p : ℝ)) μ.toSphere →
      ∀ x : sphere (0 : E) 1, ‖v (r • (x : E)) - w (r • (x : E))‖ₑ ^ (p : ℝ) ≤
        C * (∫⁻ θ : sphere (0 : E) 1, (‖v (r • (θ : E)) - u (r • (θ : E))‖ₑ ^ (p : ℝ) +
            ‖fderiv ℝ v (r • (θ : E)) - D (r • (θ : E))‖ₑ ^ (p : ℝ)) ∂μ.toSphere +
          ∫⁻ θ : sphere (0 : E) 1, (‖w (r • (θ : E)) - u (r • (θ : E))‖ₑ ^ (p : ℝ) +
            ‖fderiv ℝ w (r • (θ : E)) - D (r • (θ : E))‖ₑ ^ (p : ℝ)) ∂μ.toSphere) := by
  obtain ⟨C, hC⟩ := exists_enorm_rpow_le_mul_lintegral_toSphere (F := F) (μ := μ) hp
  -- The constant of the triangle inequality for `p`-th powers of distances.
  set K : ℝ≥0∞ := ENNReal.LpAddConst (ENNReal.ofReal (p : ℝ))⁻¹
  set M : ℝ≥0∞ := K * (1 + ‖r‖ₑ ^ (p : ℝ)) with hM
  have hM' : M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top _).ne
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
      ENNReal.rpow_ne_top_of_nonneg p.coe_nonneg eNorm_ne_top⟩)
  refine ⟨C * M.toNNReal, fun v w hv hw hm x ↦ ?_⟩
  have hdil : ∀ x : E, ContDiffAt ℝ 1 (fun y : E ↦ r • y) x := fun x ↦
    (contDiff_const_smul r).contDiffAt
  have hf : ∀ θ ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 (fun y ↦ (v - w) (r • y)) θ := fun θ hθ ↦
    ((hv θ hθ).sub (hw θ hθ)).comp θ (hdil θ)
  refine (hC _ hf x).trans ?_
  rw [← lintegral_add_left' hm, ENNReal.coe_mul, mul_assoc, ENNReal.coe_toNNReal hM',
    ← lintegral_const_mul' _ _ hM']
  gcongr 1
  refine lintegral_mono fun θ ↦ ?_
  have hd : fderiv ℝ (fun y ↦ (v - w) (r • y)) (θ : E) =
      r • (fderiv ℝ v (r • (θ : E)) - fderiv ℝ w (r • (θ : E))) := by
    rw [fderiv_comp_smul, fderiv_sub ((hv θ θ.property).differentiableAt one_ne_zero)
      ((hw θ θ.property).differentiableAt one_ne_zero)]
  rw [hd, eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ p.coe_nonneg, Pi.sub_apply]
  set v₀ := ‖v (r • (θ : E)) - u (r • (θ : E))‖ₑ ^ (p : ℝ)
  set w₀ := ‖w (r • (θ : E)) - u (r • (θ : E))‖ₑ ^ (p : ℝ)
  set v₁ := ‖fderiv ℝ v (r • (θ : E)) - D (r • (θ : E))‖ₑ ^ (p : ℝ)
  set w₁ := ‖fderiv ℝ w (r • (θ : E)) - D (r • (θ : E))‖ₑ ^ (p : ℝ)
  have h₀ : ‖v (r • (θ : E)) - w (r • (θ : E))‖ₑ ^ (p : ℝ) ≤ K * (v₀ + w₀) := by
    simpa only [mul_add, edist_comm (u _), eDist_eq_eNorm_sub] using
      edist_rpow_le_mul_edist_rpow_add_mul_edist_rpow p.coe_nonneg (u (r • (θ : E)))
        (v (r • (θ : E))) (w (r • (θ : E)))
  have h₁ : ‖fderiv ℝ v (r • (θ : E)) - fderiv ℝ w (r • (θ : E))‖ₑ ^ (p : ℝ) ≤
      K * (v₁ + w₁) := by
    simpa only [mul_add, edist_comm (D _), eDist_eq_eNorm_sub] using
      edist_rpow_le_mul_edist_rpow_add_mul_edist_rpow p.coe_nonneg (D (r • (θ : E)))
        (fderiv ℝ v (r • (θ : E))) (fderiv ℝ w (r • (θ : E)))
  calc _ ≤ K * (v₀ + w₀) + ‖r‖ₑ ^ (p : ℝ) * (K * (v₁ + w₁)) := add_le_add h₀ (by gcongr)
    _ ≤ K * ((1 + ‖r‖ₑ ^ (p : ℝ)) * (v₀ + w₀)) + K * ((1 + ‖r‖ₑ ^ (p : ℝ)) * (v₁ + w₁)) := by
        refine add_le_add ?_ ?_
        · gcongr
          exact le_mul_of_one_le_left' le_self_add
        · rw [mul_left_comm]
          gcongr
          exact le_add_self
    _ = M * (v₀ + v₁ + (w₀ + w₁)) := by rw [hM]; ring

/-- **Convergence in `W^{1,p}` of a shell is uniform on almost every sphere, along a
subsequence.** In dimension `d`, let `p > d - 1`, and let the `v j` be of class `C¹` on the shell
`{a < ‖x‖ < b}`, `0 ≤ a`, with `v j → u` and `Dv j → D` in `Lᵖ` of the shell. Then along one
subsequence, for almost every `r ∈ (a, b)`, the restrictions of the `v j` to the sphere of radius
`r` converge uniformly to a continuous map that is equal to `u` almost everywhere on that sphere.
The sphere is parametrized by the unit sphere. For `p ≤ d` the limit `u` need not have a
continuous representative on the shell. -/
theorem exists_tendsto_ae_exists_tendstoUniformly_sphere [CompleteSpace F]
    (hp : (finrank ℝ E : ℝ≥0) < p + 1) {a b : ℝ} (ha : 0 ≤ a) {v : ℕ → E → F} {u : E → F}
    {D : E → E →L[ℝ] F} (hv : ∀ j, ContDiffOn ℝ 1 (v j) ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))
    (hvu : Tendsto (fun j ↦ eLpNorm (v j - u) p (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b)))
      atTop (𝓝 0))
    (hvD : Tendsto (fun j ↦ eLpNorm (fun x ↦ fderiv ℝ (v j) x - D x) p
      (μ.restrict ((fun x : E ↦ ‖x‖) ⁻¹' Ioo a b))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ᵐ r ∂volume.restrict (Ioo a b),
      ∃ g : C(sphere (0 : E) 1, F), (∀ᵐ θ : sphere (0 : E) 1 ∂μ.toSphere, u (r • (θ : E)) = g θ) ∧
        TendstoUniformly (fun j (θ : sphere (0 : E) 1) ↦ v (φ j) (r • (θ : E))) g atTop := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have := sphere_isEmpty_of_subsingleton (x := (0 : E)) (ε := 1)
    exact ⟨id, tendsto_id, ae_of_all _ fun r ↦ ⟨⟨isEmptyElim, continuous_of_const isEmptyElim⟩,
      ae_of_all _ isEmptyElim, fun _ _ ↦ Eventually.of_forall fun _ ↦ isEmptyElim⟩⟩
  have hp0 : p ≠ 0 := by
    rintro rfl
    have : finrank ℝ E < 1 := by exact_mod_cast (zero_add (1 : ℝ≥0)) ▸ hp
    exact this.not_ge finrank_pos
  set A : Set E := (fun x : E ↦ ‖x‖) ⁻¹' Ioo a b
  have hAo : IsOpen A := isOpen_preimage_norm_Ioo
  have hm₀ j := (hv j).continuousOn.aestronglyMeasurable (μ := μ) hAo.measurableSet
  have hm₁ j := ((hv j).continuousOn_fderiv_of_isOpen hAo le_rfl).aestronglyMeasurable (μ := μ)
    hAo.measurableSet
  have hm₀' : ∀ j, AEMeasurable (fun x ↦ ‖v j x - u x‖ₑ ^ (p : ℝ)) (μ.restrict A) := fun j ↦
    ((hm₀ j).sub (aestronglyMeasurable_of_tendsto_eLpNorm_sub hm₀ hvu)).eNorm.pow_const _
  set Φ : ℕ → E → ℝ≥0∞ := fun j x ↦
    ‖v j x - u x‖ₑ ^ (p : ℝ) + ‖fderiv ℝ (v j) x - D x‖ₑ ^ (p : ℝ)
  have hΦm : ∀ j, AEMeasurable (Φ j) (μ.restrict A) := fun j ↦ (hm₀' j).add
    (((hm₁ j).sub (aestronglyMeasurable_of_tendsto_eLpNorm_sub hm₁ hvD)).eNorm.pow_const _)
  have hΦt : Tendsto (fun j ↦ ∫⁻ x in A, Φ j x ∂μ) atTop (𝓝 0) := by
    simpa only [add_zero, Φ, lintegral_add_left' (hm₀' _), Pi.sub_apply] using
      (tendsto_lintegral_rpow_enorm_of_tendsto_eLpNorm hp0 hvu).add
        (tendsto_lintegral_rpow_enorm_of_tendsto_eLpNorm hp0 hvD)
  -- First subsequence: `v j → u` almost everywhere.
  obtain ⟨n, hn, hnu⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by simpa using hp0)
    hvu).exists_seq_tendsto_ae
  -- Second subsequence: the `W^{1,p}` distances on almost every sphere tend to zero.
  obtain ⟨m, hm, hmt⟩ := exists_seq_tendsto_ae_lintegral_toSphere_smul ha (fun k ↦ hΦm (n k))
    (hΦt.comp hn.tendsto_atTop)
  refine ⟨n ∘ m, hn.tendsto_atTop.comp hm, ?_⟩
  filter_upwards [hmt, μ.ae_restrict_Ioo_ae_toSphere_of_ae ha hnu,
    ae_all_iff.2 fun j ↦ (hΦm j).ae_aemeasurable_toSphere_smul ha,
    ae_restrict_mem measurableSet_Ioo] with r hIt hru hrm hr
  have hrA : ∀ θ ∈ sphere (0 : E) 1, r • θ ∈ A := fun θ hθ ↦
    norm_smul_mem_Ioo_of_mem_sphere ha hr ⟨θ, hθ⟩
  have hvr : ∀ j, ∀ θ ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 (v j) (r • θ) := fun j θ hθ ↦
    (hv j).contDiffAt (hAo.mem_nhds (hrA θ hθ))
  -- The restrictions to the sphere of radius `r` form a Cauchy sequence of continuous maps.
  let g : ℕ → C(sphere (0 : E) 1, F) := fun k ↦ ⟨fun θ ↦ v (n (m k)) (r • (θ : E)),
    (hv _).continuousOn.comp_continuous (by fun_prop) fun θ ↦ hrA θ θ.property⟩
  obtain ⟨C, hC⟩ := exists_enorm_sub_rpow_le (μ := μ) hp r u D
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete <|
    ContinuousMap.cauchySeq_of_edist_rpow_le (g := g) (C := C)
      (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp0)) ENNReal.coe_ne_top hIt fun j k θ ↦ by
      rw [eDist_eq_eNorm_sub]
      exact hC _ _ (hvr _) (hvr _) (hrm _) θ
  have hGu := ContinuousMap.tendsto_iff_tendstoUniformly.1 hG
  refine ⟨G, ?_, hGu⟩
  filter_upwards [hru] with θ hθ
  exact tendsto_nhds_unique (hθ.comp hm) (hGu.tendsto_at θ)

end TauCeti
