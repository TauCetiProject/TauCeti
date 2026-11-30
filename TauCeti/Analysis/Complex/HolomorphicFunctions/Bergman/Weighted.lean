/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bergman.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weighted Bergman spaces

For an open set `U ⊆ ℂ` and a measure `μ` on `ℂ`, the weighted Bergman space
`TauCeti.weightedBergmanSpace F U μ` is the subspace of `L²(μ; F)` of classes with a
representative holomorphic on `U`. The motivating measures are weighted area measures
`w(z) dA(z)` on `U` (`TauCeti.weightedAreaMeasure`), such as `y ^ α dx dy` on the upper half-plane
(`TauCeti.upperHalfPlaneWeightedMeasure`), the setting of the holomorphic discrete series of
`PSL₂(ℝ)`.

Two hypotheses on `μ` make the weighted Bergman space a Banach space of holomorphic functions:
`μ` is concentrated on `U`, and on each compact subset of `U` Lebesgue measure is at most a
finite multiple of `μ`. Under the second, the mean-value property bounds the values of a
holomorphic representative on a compact subset of `U` by its `L²(μ)` norm
(`TauCeti.WeightedBergmanSpace.exists_norm_le_mul_norm`). So a sequence Cauchy in `L²(μ)` has
holomorphic representatives converging locally uniformly on `U`, and the weighted Bergman space is
closed (`TauCeti.WeightedBergmanSpace.isClosed`); evaluation at a point of `U` is continuous
(`TauCeti.WeightedBergmanSpace.evalCLM`). A weight continuous and positive on `U` satisfies both
hypotheses (`TauCeti.restrict_le_smul_weightedAreaMeasure`), in particular `y ^ α` on the upper
half-plane for every real `α`.

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and the holomorphic discrete series of `PSL₂(ℝ)`).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped ENNReal

namespace TauCeti

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (U : Opens ℂ) (μ : Measure ℂ)

/-- The weighted Bergman space: the subspace of `L²(μ; F)` of classes admitting a representative
holomorphic on `U`. -/
def weightedBergmanSpace : Submodule ℂ (Lp F 2 μ) where
  carrier := {u | ∃ f : ℂ → F, DifferentiableOn ℂ f U ∧ u =ᵐ[μ] f}
  zero_mem' := ⟨0, differentiableOn_const 0, by simpa using Lp.coeFn_zero F 2 μ⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    exact ⟨f + g, hf.add hg, (Lp.coeFn_add u v).trans (hu.add hv)⟩
  smul_mem' := by
    rintro c u ⟨f, hf, hu⟩
    exact ⟨c • f, hf.const_smul c, (Lp.coeFn_smul c u).trans (hu.const_smul c)⟩

/-- Membership in the weighted Bergman space means that the class has a representative
holomorphic on `U`. -/
@[simp]
theorem mem_weightedBergmanSpace_iff {u : Lp F 2 μ} :
    u ∈ weightedBergmanSpace F U μ ↔ ∃ f : ℂ → F, DifferentiableOn ℂ f U ∧ u =ᵐ[μ] f :=
  Iff.rfl

namespace WeightedBergmanSpace

variable {F U μ}

/-- **Point evaluation in a weighted Bergman space.** If Lebesgue measure on a ball whose closure
lies in `U` is at most `c • μ`, the value at the centre of a holomorphic representative of a class
`u ∈ L²(μ)` is bounded by `‖u‖` times a constant depending only on the radius and `c`. -/
theorem norm_le_mul_norm [CompleteSpace F] {u : Lp F 2 μ} {f : ℂ → F}
    (hf : DifferentiableOn ℂ f U) (hu : u =ᵐ[μ] f) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (hball : closedBall x r ⊆ U) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (hle : volume.restrict (ball x r) ≤ c • μ) :
    ‖f x‖ ≤ (volume.real (ball (0 : ℂ) r))⁻¹ * ((volume (ball (0 : ℂ) r)) ^ (1 / 2 : ℝ)).toReal *
      (c ^ (1 / 2 : ℝ)).toReal * ‖u‖ := by
  have hac : volume.restrict (ball x r) ≪ μ :=
    (Measure.absolutelyContinuous_of_le hle).trans Measure.smul_absolutelyContinuous
  have hm := (Lp.aestronglyMeasurable u).mono_ac hac
  have hae : (u : ℂ → F) =ᵐ[volume.restrict (ball x r)] f := hac.ae_le hu
  have hfm := hm.congr hae
  have htwo : eLpNorm f 2 (volume.restrict (ball x r)) ≤
      c ^ (1 / 2 : ℝ) * eLpNorm u 2 μ := by
    rw [← eLpNorm_congr_ae hae]
    refine (eLpNorm_mono_measure _ hle).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top two_ne_zero ENNReal.ofNat_ne_top, smul_eq_mul]
    norm_num
  have hbound := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    one_le_two hfm
  have hpow : ((volume.restrict (ball x r)) univ) ^
      (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) =
      volume (ball (0 : ℂ) r) ^ (1 / 2 : ℝ) := by
    simp [Measure.addHaar_ball_center]
    norm_num
  rw [hpow] at hbound
  have hfin : c ^ (1 / 2 : ℝ) * eLpNorm u 2 μ * volume (ball (0 : ℂ) r) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc)
      (Lp.eLpNorm_ne_top u)) (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)
  have hone := ENNReal.toReal_mono hfin (hbound.trans
    (mul_le_mul htwo le_rfl (by positivity) (by positivity)))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← Lp.norm_def] at hone
  have hint : ∫ y in ball x r, ‖f y‖ =
      (eLpNorm f 1 (volume.restrict (ball x r))).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfm]
    exact integral_norm_eq_lintegral_eNorm hfm
  refine (HolomorphicFunctions.norm_le_ball_integral hf hr hball).trans ?_
  rw [hint]
  calc (volume.real (ball (0 : ℂ) r))⁻¹ * (eLpNorm f 1 (volume.restrict (ball x r))).toReal
      ≤ (volume.real (ball (0 : ℂ) r))⁻¹ * ((c ^ (1 / 2 : ℝ)).toReal * ‖u‖ *
          ((volume (ball (0 : ℂ) r)) ^ (1 / 2 : ℝ)).toReal) :=
        mul_le_mul_of_nonneg_left hone (by positivity)
    _ = _ := by ring

/-- **Uniform point evaluation on compact sets.** If Lebesgue measure on each compact subset of
`U` is at most a finite multiple of `μ`, the values on a compact subset `K` of `U` of holomorphic
representatives of classes `u ∈ L²(μ)` are bounded by a constant, depending only on `K`, times
`‖u‖`. -/
theorem exists_norm_le_mul_norm [CompleteSpace F]
    (hμ : ∀ K, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Lp F 2 μ) (f : ℂ → F), DifferentiableOn ℂ f U → u =ᵐ[μ] f →
      ∀ x ∈ K, ‖f x‖ ≤ C * ‖u‖ := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open U.isOpen hKU
  obtain ⟨c, hc, hle⟩ := hμ _ (hK.cthickening (r := r)) hrU
  refine ⟨(volume.real (ball (0 : ℂ) r))⁻¹ * ((volume (ball (0 : ℂ) r)) ^ (1 / 2 : ℝ)).toReal *
    (c ^ (1 / 2 : ℝ)).toReal, mul_nonneg (mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg, fun u f hf hu x hx ↦ ?_⟩
  have hsub : closedBall x r ⊆ cthickening r K := closedBall_subset_cthickening hx r
  exact norm_le_mul_norm hf hu hr (hsub.trans hrU) hc
    ((Measure.restrict_mono_set volume (ball_subset_closedBall.trans hsub)).trans hle)

/-- **Weighted Bergman spaces are closed.** If `μ` is concentrated on `U` and Lebesgue measure on
each compact subset of `U` is at most a finite multiple of `μ`, the classes with a holomorphic
representative form a closed subspace of `L²(μ)`. -/
theorem isClosed [CompleteSpace F] (hU : ∀ᵐ x ∂μ, x ∈ U)
    (hμ : ∀ K, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ) :
    IsClosed (weightedBergmanSpace F U μ : Set (Lp F 2 μ)) := by
  refine IsSeqClosed.isClosed fun v u hv hlim ↦ ?_
  choose f hf hu using hv
  have hcauchy : ∀ K, IsCompact K → K ⊆ U → UniformCauchySeqOn f atTop K := by
    intro K hK hKU
    obtain ⟨C, hC0, hC⟩ := exists_norm_le_mul_norm (F := F) hμ hK hKU
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε / (C + 1))
      (div_pos hε (by positivity))
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    have hbound := hC (v m - v n) (f m - f n) ((hf m).sub (hf n))
      ((Lp.coeFn_sub _ _).trans ((hu m).sub (hu n))) x hx
    rw [Pi.sub_apply, ← dist_eq_norm, ← dist_eq_norm] at hbound
    calc
      dist (f m x) (f n x) ≤ C * dist (v m) (v n) := hbound
      _ ≤ (C + 1) * dist (v m) (v n) := by nlinarith [dist_nonneg (x := v m) (y := v n)]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN m hm n hn) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  let g := fun x ↦ limUnder atTop (fun n ↦ f n x)
  have hpoint : ∀ x ∈ U, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := fun x hx ↦
    ((hcauchy {x} isCompact_singleton (singleton_subset_iff.2 hx)).cauchySeq
      (mem_singleton x)).tendsto_limUnder
  have hlocal : TendstoLocallyUniformlyOn f g atTop U := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact U.isOpen).2 fun K hKU hK ↦ ?_
    exact (hcauchy K hK hKU).tendstoUniformlyOn_of_tendsto fun x hx ↦ hpoint x (hKU hx)
  refine ⟨g, hlocal.differentiableOn (Eventually.of_forall hf) U.isOpen, ?_⟩
  obtain ⟨ns, hns, hns_lim⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hae : ∀ᵐ x ∂μ, ∀ n, (v n : ℂ → F) x = f n x := ae_all_iff.2 hu
  filter_upwards [hns_lim, hae, hU] with x hx hxu hxU
  exact tendsto_nhds_unique hx ((hpoint x hxU).comp hns.tendsto_atTop |>.congr
    (fun n ↦ (hxu (ns n)).symm))

/-- Weighted Bergman spaces satisfying the hypotheses of `TauCeti.WeightedBergmanSpace.isClosed`
are Banach spaces. -/
theorem completeSpace [CompleteSpace F] (hU : ∀ᵐ x ∂μ, x ∈ U)
    (hμ : ∀ K, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ) :
    CompleteSpace (weightedBergmanSpace F U μ) :=
  (isClosed hU hμ).completeSpace_coe

section Representatives

/-- A representative holomorphic on `U`. Under the hypothesis of
`TauCeti.WeightedBergmanSpace.eqOn_representative` its values on `U` are unique. -/
def representative (u : weightedBergmanSpace F U μ) : ℂ → F := u.property.choose

/-- The chosen representative is holomorphic on `U`. -/
theorem differentiableOn_representative (u : weightedBergmanSpace F U μ) :
    DifferentiableOn ℂ (representative u) U := u.property.choose_spec.1

/-- The chosen representative represents the class. -/
theorem coeFn_ae_eq_representative (u : weightedBergmanSpace F U μ) :
    (u : Lp F 2 μ) =ᵐ[μ] representative u := u.property.choose_spec.2

/-- If Lebesgue measure on each compact subset of `U` is at most a finite multiple of `μ`, any
holomorphic representative agrees with the chosen one on `U`. -/
theorem eqOn_representative
    (hμ : ∀ K, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ)
    {u : weightedBergmanSpace F U μ} {f : ℂ → F} (hf : DifferentiableOn ℂ f U)
    (hu : (u : Lp F 2 μ) =ᵐ[μ] f) :
    EqOn (representative u) f U := by
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 U.isOpen x hx
  obtain ⟨c, -, hle⟩ := hμ _ (isCompact_closedBall x (r / 2))
    ((closedBall_subset_ball (half_lt_self hr)).trans hrU)
  have hac : volume.restrict (ball x (r / 2)) ≪ μ :=
    (Measure.absolutelyContinuous_of_le
      ((Measure.restrict_mono_set volume ball_subset_closedBall).trans hle)).trans
      Measure.smul_absolutelyContinuous
  have hball : ball x (r / 2) ⊆ U := (ball_subset_ball (half_le_self hr.le)).trans hrU
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (U := ball x (r / 2))
    (hac.ae_le ((coeFn_ae_eq_representative u).symm.trans hu)) isOpen_ball
    ((differentiableOn_representative u).continuousOn.mono hball) (hf.continuousOn.mono hball)
    (mem_ball_self (half_pos hr))

end Representatives

/-- **Evaluation is continuous.** If Lebesgue measure on each compact subset of `U` is at most a
finite multiple of `μ`, evaluation at `z ∈ U` of the holomorphic representative is a continuous
linear map on the weighted Bergman space. -/
def evalCLM [CompleteSpace F]
    (hμ : ∀ K, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ) {z : ℂ} (hz : z ∈ U) :
    weightedBergmanSpace F U μ →L[ℂ] F :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun u ↦ representative u z
      map_add' := fun u v ↦ (eqOn_representative hμ ((differentiableOn_representative u).add
        (differentiableOn_representative v)) ((Lp.coeFn_add _ _).trans
          ((coeFn_ae_eq_representative u).add (coeFn_ae_eq_representative v))) hz)
      map_smul' := fun a u ↦ (eqOn_representative hμ
        ((differentiableOn_representative u).const_smul a)
        ((Lp.coeFn_smul a _).trans ((coeFn_ae_eq_representative u).const_smul a)) hz) }
    (by
      obtain ⟨C, -, hC⟩ := exists_norm_le_mul_norm (F := F) hμ isCompact_singleton
        (singleton_subset_iff.2 hz)
      exact ⟨C, fun u ↦ hC u _ (differentiableOn_representative u)
        (coeFn_ae_eq_representative u) z (mem_singleton z)⟩)

/-- `TauCeti.WeightedBergmanSpace.evalCLM` evaluates the chosen holomorphic representative. -/
@[simp]
theorem evalCLM_apply [CompleteSpace F]
    (hμ : ∀ K, IsCompact K → K ⊆ U → ∃ c ≠ ∞, volume.restrict K ≤ c • μ) {z : ℂ} (hz : z ∈ U)
    (u : weightedBergmanSpace F U μ) :
    evalCLM hμ hz u = representative u z := (rfl)

end WeightedBergmanSpace

/-! ### Weighted area measures -/

/-- The weighted area measure `w(z) dA(z)` on an open set `U ⊆ ℂ`, for a real weight `w`; negative
values of `w` count as `0`. -/
def weightedAreaMeasure (U : Opens ℂ) (w : ℂ → ℝ) : Measure ℂ :=
  (volume.restrict (U : Set ℂ)).withDensity fun z ↦ ENNReal.ofReal (w z)

variable {U} {w : ℂ → ℝ}

/-- A weighted area measure on `U` is concentrated on `U`. -/
theorem ae_mem_weightedAreaMeasure : ∀ᵐ x ∂weightedAreaMeasure U w, x ∈ U :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem U.isOpen.measurableSet)

/-- **Lebesgue measure is dominated by a positive weight.** If `w` is continuous and positive on
`U`, Lebesgue measure on each compact subset `K` of `U` is at most a finite multiple of the
weighted area measure: `volume.restrict K ≤ c • w dA` with `c = (min_K w)⁻¹`. -/
theorem restrict_le_smul_weightedAreaMeasure (hw : ContinuousOn w U) (hpos : ∀ z ∈ U, 0 < w z)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ c ≠ ∞, volume.restrict K ≤ c • weightedAreaMeasure U w := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((hw.mono hKU).inv₀ fun z hz ↦ (hpos z (hKU hz)).ne')
  set m : ℝ := max M 0 + 1
  have hm : 0 < m := by positivity
  have hwK : ∀ z ∈ K, m⁻¹ ≤ w z := fun z hz ↦ by
    have h1 := (hM z hz).trans (le_max_left M 0)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos z (hKU hz)))] at h1
    exact (inv_le_comm₀ (hpos z (hKU hz)) hm).1 (h1.trans (lt_add_one _).le)
  refine ⟨ENNReal.ofReal m, ENNReal.ofReal_ne_top, Measure.le_iff.2 fun A hA ↦ ?_⟩
  rw [Measure.restrict_apply hA, smul_apply, smul_eq_mul, weightedAreaMeasure,
    withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hKm : MeasurableSet (A ∩ K) := hA.inter hK.measurableSet
  calc volume (A ∩ K) = ENNReal.ofReal m * ∫⁻ _ in A ∩ K, ENNReal.ofReal m⁻¹ := by
        rw [setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul hm.le, mul_inv_cancel₀ hm.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal m * ∫⁻ z in A ∩ U, ENNReal.ofReal (w z) := by
      refine mul_le_mul_right ?_ _
      exact (setLIntegral_mono' hKm fun z hz ↦ ENNReal.ofReal_le_ofReal (hwK z hz.2)).trans
        (lintegral_mono_set (inter_subset_inter_right _ hKU))

/-! ### The upper half-plane -/

/-- The upper half-plane `{z | 0 < z.im}` as an open subset of `ℂ`. -/
def upperHalfPlaneOpens : Opens ℂ :=
  ⟨UpperHalfPlane.upperHalfPlaneSet, UpperHalfPlane.isOpen_upperHalfPlaneSet⟩

/-- Membership in `TauCeti.upperHalfPlaneOpens` is positivity of the imaginary part. -/
@[simp]
theorem mem_upperHalfPlaneOpens {z : ℂ} : z ∈ upperHalfPlaneOpens ↔ 0 < z.im :=
  Iff.rfl

/-- The weighted area measure `y ^ α dx dy` on the upper half-plane, for a real exponent `α`. -/
def upperHalfPlaneWeightedMeasure (α : ℝ) : Measure ℂ :=
  weightedAreaMeasure upperHalfPlaneOpens fun z ↦ z.im ^ α

/-- On compact subsets of the upper half-plane, Lebesgue measure is at most a finite multiple of
`y ^ α dx dy`. -/
theorem restrict_le_smul_upperHalfPlaneWeightedMeasure (α : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ upperHalfPlaneOpens) :
    ∃ c ≠ ∞, volume.restrict K ≤ c • upperHalfPlaneWeightedMeasure α :=
  restrict_le_smul_weightedAreaMeasure
    (fun _ hz ↦ (Complex.continuous_im.continuousAt.rpow_const
      (Or.inl (ne_of_gt hz))).continuousWithinAt)
    (fun _ hz ↦ Real.rpow_pos_of_pos hz α) hK hKU

/-- The weighted Bergman spaces of the upper half-plane for `y ^ α dx dy` are Banach spaces. -/
instance instCompleteSpaceWeightedBergmanSpaceUpperHalfPlane [CompleteSpace F] (α : ℝ) :
    CompleteSpace (weightedBergmanSpace F upperHalfPlaneOpens (upperHalfPlaneWeightedMeasure α)) :=
  WeightedBergmanSpace.completeSpace ae_mem_weightedAreaMeasure
    fun _ hK hKU ↦ restrict_le_smul_upperHalfPlaneWeightedMeasure α hK hKU

end TauCeti
