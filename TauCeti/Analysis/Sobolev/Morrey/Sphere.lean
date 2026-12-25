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
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Analysis.Normed.Module.Normalize.Measurable
import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere.Shell

/-!
# Morrey's inequality on spheres

Let `E` be a real inner product space of finite dimension `d`. The unit sphere has dimension
`d - 1`, so for `p > d - 1` a function on it is bounded by its `W^{1,p}` norm: for `f` of class
`C¹` near the unit sphere `S`,

`‖f x‖ ^ p ≤ C ∫_S (‖f‖ ^ p + ‖Df‖ ^ p)`, `x ∈ S`

(`TauCeti.exists_enorm_rpow_le_lintegral_toSphere`). The exponent `p = d`, which is critical for
functions on `E`, is allowed here. Hence a sequence that converges in `W^{1,p}` of a shell
`{a < ‖x‖ < b}` has a subsequence that converges uniformly on almost every sphere
(`TauCeti.exists_tendsto_ae_exists_tendstoUniformly_sphere`), although neither the sequence nor its
limit need be bounded near a point of `E` when `p ≤ d`. In particular the limit has a continuous
representative on almost every sphere.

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
    rw [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.property,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    ring
  refine ⟨ht.1.trans_le ?_, ?_⟩
  · simpa [hinner, he] using real_inner_le_norm ((y : E) + t • e) e
  · have hte : ‖t • e‖ = t := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by linarith [ht.1])]
    have hy' : ‖(y : E)‖ < 1 := hy
    linarith [norm_add_le (y : E) (t • e), ht.2]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The orthogonal splitting `(y, t) ↦ y + t • e` of `E` along a unit vector `e`. -/
private theorem exists_equiv_orthogonal_prod_real {e : E} (he : ‖e‖ = 1) :
    ∃ T : ((ℝ ∙ e)ᗮ × ℝ) ≃L[ℝ] E, ∀ z, T z = (z.1 : E) + z.2 • e := by
  have hfin : finrank ℝ (ℝ ∙ e)ᗮ + 1 = finrank ℝ E := by
    rw [← (ℝ ∙ e).finrank_add_finrank_orthogonal,
      finrank_span_singleton (norm_ne_zero_iff.1 (by simp [he])), add_comm]
  let T₀ : ((ℝ ∙ e)ᗮ × ℝ) →ₗ[ℝ] E :=
    (ℝ ∙ e)ᗮ.subtype.coprod (LinearMap.toSpanSingleton ℝ E e)
  have hT₀ : ∀ z, T₀ z = (z.1 : E) + z.2 • e := fun z ↦ by simp [T₀]
  have hTinj : Function.Injective T₀ := by
    refine (injective_iff_map_eq_zero T₀).2 fun z hz ↦ ?_
    rw [hT₀] at hz
    have h2 : z.2 = 0 := by
      have := congrArg (fun x ↦ ⟪x, e⟫_ℝ) hz
      simpa [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.1 z.1.property,
        real_inner_smul_left, real_inner_self_eq_norm_sq, he] using this
    refine Prod.ext (Subtype.ext ?_) h2
    simpa [h2] using hz
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq T₀ hTinj (by
    rw [finrank_prod, finrank_self, hfin])).toContinuousLinearEquiv, hT₀⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] in
/-- The density `‖u‖ ^ p + c ‖w‖ ^ p` of functions `u`, `w` continuous on a measurable set,
extended by zero, is measurable. -/
private theorem measurable_indicator_enorm_rpow_add {W : Type*} [NormedAddCommGroup W] {A : Set E}
    (hA : MeasurableSet A) {u : E → F} {w : E → W} (hu : ContinuousOn u A) (hw : ContinuousOn w A)
    {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Measurable (A.indicator fun x ↦ ‖u x‖ₑ ^ (p : ℝ) + c * ‖w x‖ₑ ^ (p : ℝ)) := by
  classical
  rw [← piecewise_eq_indicator]
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const hA
  exact (ENNReal.continuous_rpow_const.comp_continuousOn hu.eNorm).add
    ((ENNReal.continuous_const_mul hc).comp_continuousOn
      (ENNReal.continuous_rpow_const.comp_continuousOn hw.eNorm))

/-- Morrey's inequality at the centre of the unit ball, with `p`-th powers of the norms. -/
private theorem exists_enorm_rpow_le_setLIntegral_ball {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (ν : Measure H)
    [ν.IsAddHaarMeasure] [CompleteSpace F] (hp1 : 1 ≤ p) (hp : (finrank ℝ H : ℝ≥0) < p) :
    ∃ C : ℝ≥0, ∀ u : H → F, ContDiff ℝ 1 u → ‖u 0‖ₑ ^ (p : ℝ) ≤
      C * ∫⁻ y in ball 0 1, (‖u y‖ₑ ^ (p : ℝ) + ‖fderiv ℝ u y‖ₑ ^ (p : ℝ)) ∂ν := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  obtain ⟨C₀, hC₀⟩ := exists_enorm_le_rpow_mul_eLpNorm_add_rpow_mul_eLpNorm_fderiv_ball
    (F := F) (μ := ν) hp1 hp
  refine ⟨C₀ ^ (p : ℝ) * 2 ^ ((p : ℝ) - 1), fun u hu ↦ ?_⟩
  have key := hC₀ u 0 one_pos hu.contDiffOn
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul] at key
  calc ‖u 0‖ₑ ^ (p : ℝ)
      ≤ (C₀ * (eLpNorm u p (ν.restrict (ball 0 1)) +
          eLpNorm (fderiv ℝ u) p (ν.restrict (ball 0 1)))) ^ (p : ℝ) := by gcongr
    _ ≤ C₀ ^ (p : ℝ) * (2 ^ ((p : ℝ) - 1) * (eLpNorm u p (ν.restrict (ball 0 1)) ^ (p : ℝ) +
          eLpNorm (fderiv ℝ u) p (ν.restrict (ball 0 1)) ^ (p : ℝ))) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ p.coe_nonneg]
        gcongr
        exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (by exact_mod_cast hp1)
    _ = _ := by
        rw [eLpNorm_nnreal_pow_eq_lintegral hp0 hu.continuous.aestronglyMeasurable,
          eLpNorm_nnreal_pow_eq_lintegral hp0
            (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable,
          ← lintegral_add_left (hu.continuous.eNorm.measurable.pow_const _), ← mul_assoc]
        congr 1
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ p.coe_nonneg,
          ENNReal.coe_rpow_of_ne_zero two_ne_zero, ENNReal.coe_ofNat]

omit [FiniteDimensional ℝ E] in
/-- Morrey's inequality on the ball of radius one about `t • e` in the hyperplane `t • e + eᗮ`,
`1 < t < 2`, which lies in the shell `1 < ‖x‖ < 3`. -/
private theorem enorm_rpow_le_lintegral_slice {e : E} (he : ‖e‖ = 1) {ν : Measure (ℝ ∙ e)ᗮ}
    {C : ℝ≥0} (hC : ∀ u : (ℝ ∙ e)ᗮ → F, ContDiff ℝ 1 u → ‖u 0‖ₑ ^ (p : ℝ) ≤
      C * ∫⁻ y in ball 0 1, (‖u y‖ₑ ^ (p : ℝ) + ‖fderiv ℝ u y‖ₑ ^ (p : ℝ)) ∂ν)
    {g : E → F} (hg : ContDiffOn ℝ 1 g {0}ᶜ) {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
    ‖g (t • e)‖ₑ ^ (p : ℝ) ≤ C * ∫⁻ y : (ℝ ∙ e)ᗮ, ((fun x : E ↦ ‖x‖) ⁻¹' Ioo 1 3).indicator
      (fun x ↦ ‖g x‖ₑ ^ (p : ℝ) + ‖fderiv ℝ g x‖ₑ ^ (p : ℝ)) ((y : E) + t • e) ∂ν := by
  let u : (ℝ ∙ e)ᗮ → F := fun y ↦ g ((y : E) + t • e)
  have hne : ∀ y : (ℝ ∙ e)ᗮ, (y : E) + t • e ∈ ({0}ᶜ : Set E) := fun y h0 ↦ by
    have h := congrArg (fun x ↦ ⟪x, e⟫_ℝ) (mem_singleton_iff.1 h0)
    simp only [inner_add_left, Submodule.mem_orthogonal_singleton_iff_inner_left.1 y.property,
      real_inner_smul_left, real_inner_self_eq_norm_sq, he, inner_zero_left] at h
    linarith [ht.1]
  have hu : ContDiff ℝ 1 u := by
    rw [← contDiffOn_univ]
    exact hg.comp (((ℝ ∙ e)ᗮ.subtypeL.contDiff.add contDiff_const).contDiffOn) fun y _ ↦ hne y
  have hDu : ∀ y, ‖fderiv ℝ u y‖ₑ ≤ ‖fderiv ℝ g ((y : E) + t • e)‖ₑ := fun y ↦ by
    have h1 : HasFDerivAt g (fderiv ℝ g ((y : E) + t • e)) ((y : E) + t • e) :=
      ((hg.contDiffAt (isOpen_compl_singleton.mem_nhds (hne y))).differentiableAt
        one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (fun y : (ℝ ∙ e)ᗮ ↦ (y : E) + t • e) (ℝ ∙ e)ᗮ.subtypeL y :=
      (ℝ ∙ e)ᗮ.subtypeL.hasFDerivAt.add_const _
    rw [show fderiv ℝ u y = _ from (h1.comp y h2).fderiv, eNorm_le_iff_norm_le]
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
private theorem exists_enorm_rpow_le_setLIntegral_shell [CompleteSpace F] (hp1 : 1 ≤ p)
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
  obtain ⟨T, hT⟩ := exists_equiv_orthogonal_prod_real he
  let ν : Measure (ℝ ∙ e)ᗮ := Measure.addHaar
  have : ((ν.prod volume).map T).IsAddHaarMeasure := T.isAddHaarMeasure_map _
  set c := Measure.addHaarScalarFactor ((ν.prod volume).map T) μ
  have hc : (ν.prod volume).map T = c • μ := Measure.isAddLeftInvariant_eq_smul _ _
  obtain ⟨C, hC⟩ := exists_enorm_rpow_le_setLIntegral_ball (F := F) ν hp1 hHp
  refine ⟨C * c, fun g hg hge ↦ ?_⟩
  set Φ : E → ℝ≥0∞ := fun x ↦ ‖g x‖ₑ ^ (p : ℝ) + ‖fderiv ℝ g x‖ₑ ^ (p : ℝ)
  set A : Set E := (fun x : E ↦ ‖x‖) ⁻¹' Ioo 1 3
  have hA : MeasurableSet A := measurable_norm measurableSet_Ioo
  have hA0 : A ⊆ {0}ᶜ := fun x hx h0 ↦ by
    simp only [mem_singleton_iff.1 h0, A, mem_preimage, norm_zero, mem_Ioo] at hx
    linarith [hx.1]
  have hΦm : Measurable (A.indicator Φ) := by
    simpa using measurable_indicator_enorm_rpow_add (p := p) hA (hg.continuousOn.mono hA0)
      ((hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton le_rfl).mono hA0)
      ENNReal.one_ne_top
  have hslice : ∀ t ∈ Ioo (1 : ℝ) 2, ‖g e‖ₑ ^ (p : ℝ) ≤
      C * ∫⁻ y, A.indicator Φ (T (y, t)) ∂ν := fun t ht ↦ by
    simpa only [hT, hge t (zero_lt_one.trans ht.1)] using enorm_rpow_le_lintegral_slice he hC hg ht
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

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of the normalization is bounded on the shell `1 < ‖x‖ < 3`. -/
private theorem exists_enorm_fderiv_normalize_le :
    ∃ K : ℝ≥0, ∀ x : E, ‖x‖ ∈ Ioo (1 : ℝ) 3 → ‖fderiv ℝ (normalize : E → E) x‖ₑ ≤ K := by
  have hcpt : IsCompact (closedBall (0 : E) 3 \ ball 0 1) :=
    (isCompact_closedBall 0 3).diff isOpen_ball
  have hcont : ContinuousOn (fderiv ℝ (normalize : E → E)) {0}ᶜ :=
    contDiffOn_normalize.continuousOn_fderiv_of_isOpen (n := 1) isOpen_compl_singleton le_rfl
  obtain ⟨K, hK⟩ := hcpt.exists_bound_of_continuousOn
    (hcont.mono fun x hx h0 ↦ hx.2 (by simp [mem_singleton_iff.1 h0]))
  refine ⟨K.toNNReal, fun x hx ↦ ?_⟩
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hK x ⟨by simpa using hx.2.le, by simpa using hx.1.le⟩)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The chain rule for `f ∘ normalize ∘ L` with `L` a linear isometry, as a bound of norms. -/
private theorem enorm_fderiv_comp_normalize_comp_le (L : E ≃ₗᵢ[ℝ] E) {f : E → F} {y : E}
    (hy : L y ≠ 0) (hf : ContDiffAt ℝ 1 f (normalize (L y))) :
    ‖fderiv ℝ (fun y ↦ f (normalize (L y))) y‖ₑ ≤
      ‖fderiv ℝ (normalize : E → E) (L y)‖ₑ * ‖fderiv ℝ f (normalize (L y))‖ₑ := by
  have h1 := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have h2 := ((contDiffAt_normalize (n := 1) hy).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasFDerivAt L (L.toContinuousLinearEquiv : E →L[ℝ] E) y :=
    L.toContinuousLinearEquiv.hasFDerivAt
  have hLn : ‖(L.toContinuousLinearEquiv : E →L[ℝ] E)‖ₑ ≤ 1 := by
    rw [← eNorm_one (G := ℝ), eNorm_le_iff_norm_le, norm_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
  rw [show fderiv ℝ (fun y ↦ f (normalize (L y))) y = _ from (h1.comp y (h2.comp y h3)).fderiv,
    mul_comm]
  refine (ContinuousLinearMap.opENorm_comp_le _ _).trans ?_
  gcongr
  exact (ContinuousLinearMap.opENorm_comp_le _ _).trans (mul_le_of_le_one_right' hLn)

/-- Morrey's inequality for the extension `f ∘ normalize` of `f`, homogeneous of degree zero, on the
shell `1 < ‖x‖ < 3`. -/
private theorem exists_enorm_rpow_le_setLIntegral_shell_comp_normalize [Nontrivial E]
    [CompleteSpace F] (hp1 : 1 ≤ p) (hp : (finrank ℝ E : ℝ≥0) < p + 1) :
    ∃ C K : ℝ≥0, ∀ f : E → F, (∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 f x) →
      Measurable ((sphere (0 : E) 1).indicator fun z ↦
        ‖f z‖ₑ ^ (p : ℝ) + (K : ℝ≥0∞) ^ (p : ℝ) * ‖fderiv ℝ f z‖ₑ ^ (p : ℝ)) ∧
      ∀ x : sphere (0 : E) 1, ‖f x‖ₑ ^ (p : ℝ) ≤
        C * ∫⁻ y in (fun x : E ↦ ‖x‖) ⁻¹' Ioo 1 3, (sphere (0 : E) 1).indicator (fun z ↦
          ‖f z‖ₑ ^ (p : ℝ) + (K : ℝ≥0∞) ^ (p : ℝ) * ‖fderiv ℝ f z‖ₑ ^ (p : ℝ))
            (normalize y) ∂μ := by
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨C, hC⟩ := exists_enorm_rpow_le_setLIntegral_shell (F := F) (μ := μ) hp1 hp he
  obtain ⟨K, hK⟩ := exists_enorm_fderiv_normalize_le (E := E)
  refine ⟨C, K, fun f hf ↦ ?_⟩
  have hNS : ∀ y : E, y ≠ 0 → normalize y ∈ sphere (0 : E) 1 := fun y hy ↦
    mem_sphere_zero_iff_norm.2 (norm_normalize hy)
  set Ψ : E → ℝ≥0∞ := fun z ↦ ‖f z‖ₑ ^ (p : ℝ) + (K : ℝ≥0∞) ^ (p : ℝ) * ‖fderiv ℝ f z‖ₑ ^ (p : ℝ)
  have hΨm : Measurable ((sphere (0 : E) 1).indicator Ψ) :=
    measurable_indicator_enorm_rpow_add isClosed_sphere.measurableSet
      (fun z hz ↦ (hf z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ ((hf z hz).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt)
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
  have hA : MeasurableSet A := measurable_norm measurableSet_Ioo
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

/-- `exists_enorm_rpow_le_lintegral_toSphere` for `p ≥ 1` and functions into a complete space. -/
private theorem exists_enorm_rpow_le_lintegral_toSphere_of_one_le [Nontrivial E] [CompleteSpace F]
    (hp1 : 1 ≤ p) (hp : (finrank ℝ E : ℝ≥0) < p + 1) :
    ∃ C : ℝ≥0, ∀ f : E → F, (∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 f x) →
      ∀ x : sphere (0 : E) 1, ‖f x‖ₑ ^ (p : ℝ) ≤
        C * ∫⁻ θ : sphere (0 : E) 1,
          (‖f θ‖ₑ ^ (p : ℝ) + ‖fderiv ℝ f θ‖ₑ ^ (p : ℝ)) ∂μ.toSphere := by
  obtain ⟨C, K, hCK⟩ :=
    exists_enorm_rpow_le_setLIntegral_shell_comp_normalize (F := F) (μ := μ) hp1 hp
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

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The unit sphere of a line is discrete. -/
private theorem discreteTopology_sphere_of_finrank_eq_one (hd : finrank ℝ E = 1) :
    DiscreteTopology (sphere (0 : E) 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).2 zero_le_one
  have he1 : ‖e‖ = 1 := mem_sphere_zero_iff_norm.1 he
  have hfin : (sphere (0 : E) 1).Finite := (toFinite {e, -e}).subset fun x hx ↦ by
    obtain ⟨c, rfl⟩ :=
      (finrank_eq_one_iff_of_ne_zero' e (ne_zero_of_norm_ne_zero (by simp [he1]))).1 hd x
    rw [mem_sphere_zero_iff_norm, norm_smul, he1, mul_one, Real.norm_eq_abs,
      abs_eq zero_le_one] at hx
    rcases hx with rfl | rfl <;> simp
  have := hfin.to_subtype
  infer_instance

/-- **Morrey's inequality on the unit sphere.** In dimension `d`, for `p > d - 1` there is a
constant `C` such that every `f` of class `C¹` near the unit sphere `S` satisfies
`‖f x‖ ^ p ≤ C ∫_S (‖f‖ ^ p + ‖Df‖ ^ p)` at every `x ∈ S`. -/
theorem exists_enorm_rpow_le_lintegral_toSphere (hp : (finrank ℝ E : ℝ≥0) < p + 1) :
    ∃ C : ℝ≥0, ∀ f : E → F, (∀ x ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 f x) →
      ∀ x : sphere (0 : E) 1, ‖f x‖ₑ ^ (p : ℝ) ≤
        C * ∫⁻ θ : sphere (0 : E) 1,
          (‖f θ‖ₑ ^ (p : ℝ) + ‖fderiv ℝ f θ‖ₑ ^ (p : ℝ)) ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have := sphere_isEmpty_of_subsingleton (x := (0 : E)) (ε := 1)
    exact ⟨0, fun _ _ ↦ isEmptyElim⟩
  rcases (Nat.one_le_iff_ne_zero.2 (finrank_pos (R := ℝ) (M := E)).ne').eq_or_lt with hd | hd
  · -- In dimension one the points of the sphere have positive measure.
    have := discreteTopology_sphere_of_finrank_eq_one hd.symm
    have : Finite (sphere (0 : E) 1) := finite_of_compact_of_discrete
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
    obtain ⟨C, hC⟩ := exists_enorm_rpow_le_lintegral_toSphere_of_one_le
      (F := UniformSpace.Completion F) (μ := μ) hp1 hp
    let ι : F →ₗᵢ[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplₗᵢ
    refine ⟨C, fun f hf x ↦ ?_⟩
    have hι : ∀ θ : sphere (0 : E) 1, ‖fderiv ℝ (ι ∘ f) θ‖ₑ = ‖fderiv ℝ f θ‖ₑ := fun θ ↦ by
      have h := ι.toContinuousLinearMap.hasFDerivAt.comp (θ : E)
        ((hf θ θ.property).differentiableAt one_ne_zero).hasFDerivAt
      rw [show fderiv ℝ (ι ∘ f) θ = _ from h.fderiv, ← ofReal_norm, ← ofReal_norm,
        ι.norm_toContinuousLinearMap_comp]
    simpa only [hι, Function.comp_apply, ι.eNorm_map] using
      hC (ι ∘ f) (fun y hy ↦ ι.contDiff.contDiffAt.comp y (hf y hy)) x

/-! ### Uniform convergence on almost every sphere -/

private theorem enorm_sub_rpow_le {V : Type*} [NormedAddCommGroup V] (x y z : V) :
    ‖x - y‖ₑ ^ (p : ℝ) ≤ 2 ^ (p : ℝ) * (‖x - z‖ₑ ^ (p : ℝ) + ‖y - z‖ₑ ^ (p : ℝ)) := by
  have h : ‖x - y‖ₑ ≤ 2 * max ‖x - z‖ₑ ‖y - z‖ₑ := by
    rw [← sub_sub_sub_cancel_right x y z, two_mul]
    exact eNorm_sub_le.trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  refine (ENNReal.rpow_le_rpow h p.coe_nonneg).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ p.coe_nonneg]
  gcongr
  rcases max_cases ‖x - z‖ₑ ‖y - z‖ₑ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  · exact le_self_add
  · exact le_add_self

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
  obtain ⟨C, hC⟩ := exists_enorm_rpow_le_lintegral_toSphere (F := F) (μ := μ) hp
  set M : ℝ≥0∞ := 2 ^ (p : ℝ) * (1 + ‖r‖ₑ ^ (p : ℝ)) with hM
  have hM' : M ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg p.coe_nonneg ENNReal.ofNat_ne_top)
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
  calc _ ≤ 2 ^ (p : ℝ) * (v₀ + w₀) +
        ‖r‖ₑ ^ (p : ℝ) * (2 ^ (p : ℝ) * (v₁ + w₁)) :=
        add_le_add (enorm_sub_rpow_le _ _ _) (by gcongr; exact enorm_sub_rpow_le _ _ _)
    _ ≤ 2 ^ (p : ℝ) * ((1 + ‖r‖ₑ ^ (p : ℝ)) * (v₀ + w₀)) +
        2 ^ (p : ℝ) * ((1 + ‖r‖ₑ ^ (p : ℝ)) * (v₁ + w₁)) := by
        refine add_le_add ?_ ?_
        · gcongr
          exact le_mul_of_one_le_left' le_self_add
        · rw [mul_left_comm]
          gcongr
          exact le_add_self
    _ = M * (v₀ + v₁ + (w₀ + w₁)) := by rw [hM]; ring

/-- Convergence in `Lᵖ`, written with the integral of the `p`-th power of the distance. -/
private theorem aemeasurable_and_tendsto_lintegral_enorm_sub_rpow {α V : Type*}
    [MeasurableSpace α] [NormedAddCommGroup V] {ν : Measure α} (hp0 : p ≠ 0) {f : ℕ → α → V}
    {g : α → V} (hf : ∀ j, AEStronglyMeasurable (f j) ν)
    (hfg : Tendsto (fun j ↦ eLpNorm (fun x ↦ f j x - g x) p ν) atTop (𝓝 0)) :
    (∀ j, AEMeasurable (fun x ↦ ‖f j x - g x‖ₑ ^ (p : ℝ)) ν) ∧
      Tendsto (fun j ↦ ∫⁻ x, ‖f j x - g x‖ₑ ^ (p : ℝ) ∂ν) atTop (𝓝 0) := by
  have hg : AEStronglyMeasurable g ν := by
    obtain ⟨j, hj⟩ := (hfg.eventually_lt_const ENNReal.zero_lt_top).exists
    exact ((hf j).sub (aestronglyMeasurable_of_eLpNorm_ne_top hj.ne)).congr
      (ae_of_all _ fun x ↦ sub_sub_cancel _ _)
  refine ⟨fun j ↦ ((hf j).sub hg).eNorm.pow_const _, ?_⟩
  have h0 := (ENNReal.continuous_rpow_const (y := (p : ℝ))).tendsto 0
  rw [ENNReal.zero_rpow_of_pos (by exact_mod_cast pos_iff_ne_zero.2 hp0)] at h0
  exact (h0.comp hfg).congr fun j ↦ eLpNorm_nnreal_pow_eq_lintegral hp0 ((hf j).sub hg)

omit [NormedSpace ℝ F] in
/-- A sequence of continuous maps on a compact space is Cauchy if the `p`-th powers of the pointwise
distances of its terms are bounded by a sequence that tends to zero. -/
private theorem cauchySeq_of_edist_rpow_le {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (hp0 : p ≠ 0) {g : ℕ → C(S, F)} {C : ℝ≥0} {I : ℕ → ℝ≥0∞} (hI : Tendsto I atTop (𝓝 0))
    (hg : ∀ j k, ∀ θ, edist (g j θ) (g k θ) ^ (p : ℝ) ≤ C * (I j + I k)) : CauchySeq g := by
  have hp0' : (0 : ℝ) < p := by exact_mod_cast pos_iff_ne_zero.2 hp0
  have h0 : Tendsto (fun q : ℕ × ℕ ↦ (C * (I q.1 + I q.2)) ^ (p : ℝ)⁻¹) (atTop ×ˢ atTop)
      (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞))
      ((hI.comp tendsto_fst).add (hI.comp tendsto_snd)) (Or.inr ENNReal.coe_ne_top)
    rw [add_zero, mul_zero] at h
    simpa [hp0', Function.comp_def] using
      ((ENNReal.continuous_rpow_const (y := (p : ℝ)⁻¹)).tendsto 0).comp h
  refine EMetric.cauchySeq_iff.2 fun ε hε ↦ ?_
  have h1 := h0.eventually_lt_const hε
  rw [prod_atTop_atTop_eq] at h1
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.1 h1
  refine ⟨N, fun j hj k hk ↦ lt_of_le_of_lt ?_ (hN j hj k hk)⟩
  rw [ContinuousMap.edist_eq_iSup]
  exact iSup_le fun θ ↦ (ENNReal.le_rpow_inv_iff hp0').2 (hg _ _ θ)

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
  have hAo : IsOpen A := isOpen_Ioo.preimage continuous_norm
  obtain ⟨hm₀, ht₀⟩ := aemeasurable_and_tendsto_lintegral_enorm_sub_rpow hp0
    (fun j ↦ (hv j).continuousOn.aestronglyMeasurable hAo.measurableSet) hvu
  obtain ⟨hm₁, ht₁⟩ := aemeasurable_and_tendsto_lintegral_enorm_sub_rpow hp0
    (fun j ↦ ((hv j).continuousOn_fderiv_of_isOpen hAo le_rfl).aestronglyMeasurable
      hAo.measurableSet) hvD
  set Φ : ℕ → E → ℝ≥0∞ := fun j x ↦
    ‖v j x - u x‖ₑ ^ (p : ℝ) + ‖fderiv ℝ (v j) x - D x‖ₑ ^ (p : ℝ)
  have hΦm : ∀ j, AEMeasurable (Φ j) (μ.restrict A) := fun j ↦ (hm₀ j).add (hm₁ j)
  have hΦt : Tendsto (fun j ↦ ∫⁻ x in A, Φ j x ∂μ) atTop (𝓝 0) := by
    simpa only [add_zero, Φ, lintegral_add_left' (hm₀ _)] using ht₀.add ht₁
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
  have hrA : ∀ θ ∈ sphere (0 : E) 1, r • θ ∈ A := fun θ hθ ↦ by
    simpa [A, norm_smul, abs_of_pos (ha.trans_lt hr.1), mem_sphere_zero_iff_norm.1 hθ] using hr
  have hvr : ∀ j, ∀ θ ∈ sphere (0 : E) 1, ContDiffAt ℝ 1 (v j) (r • θ) := fun j θ hθ ↦
    (hv j).contDiffAt (hAo.mem_nhds (hrA θ hθ))
  -- The restrictions to the sphere of radius `r` form a Cauchy sequence of continuous maps.
  let g : ℕ → C(sphere (0 : E) 1, F) := fun k ↦ ⟨fun θ ↦ v (n (m k)) (r • (θ : E)),
    (hv _).continuousOn.comp_continuous (by fun_prop) fun θ ↦ hrA θ θ.property⟩
  obtain ⟨C, hC⟩ := exists_enorm_sub_rpow_le (μ := μ) hp r u D
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_edist_rpow_le (g := g) (C := C) hp0 hIt fun j k θ ↦ by
      rw [eDist_eq_eNorm_sub]
      exact hC _ _ (hvr _) (hvr _) (hrm _) θ
  have hGu := ContinuousMap.tendsto_iff_tendstoUniformly.1 hG
  refine ⟨G, ?_, hGu⟩
  filter_upwards [hru] with θ hθ
  exact tendsto_nhds_unique (hθ.comp hm) (hGu.tendsto_at θ)

end TauCeti
