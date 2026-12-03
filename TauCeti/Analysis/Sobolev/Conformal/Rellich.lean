/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.Compact.Interpolation
import TauCeti.MeasureTheory.Function.Lp.FrechetKolmogorov

/-!
# Rellich's theorem and Peetre's argument on `W^{1,p}` of a conformal metric

Let `U ⊆ ℝ × ℝ` be open with a conformal weight `ρ` (`TauCeti.ConformalSobolev.IsWeight`), and
let `1 ≤ p < ∞`. The Sobolev space `W^{1,p}_0(U, V)` of the metric `ρ (ds² + dt²)`
(`TauCeti.ConformalSobolev.W1p V U ρ p`) is the closure of the orthonormal jets
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` of the test sections in `Lᵖ` of the area measure `ρ ds dt`.
For the pair of pants `ℂ ∖ {0, 1}` with its cylindrical weight, and `p > 2`, it is the space on
which the nonlinear Floer operator is analysed. This file proves the compactness statements that
turn an elliptic estimate on this space into finite-dimensional kernel and closed range, as
`TauCeti.Analysis.Sobolev.Conformal` does on `W^{1,2}_0`.

* **The value on a subset.** The first component of an `Lᵖ` jet is the value itself, and
  `TauCeti.ConformalSobolev.restrictValue V U ρ p K` restricts it to a set `K`, for the area
  measure.
* **Rellich's theorem.** On a compact set `K ⊆ U` the value is a compact operator from
  `W^{1,p}_0(U, V)` to `Lᵖ(K, V)`
  (`TauCeti.ConformalSobolev.W1p.isCompactOperator_restrictValue_comp_subtypeL`). A smooth cutoff
  `χ` equal to `1` near `K`, whose support is a compact subset `L` of `U`, turns the test sections
  of bounded `W^{1,p}` norm into sections of the plane supported in `L` and bounded in `W^{1,p}` of
  the plane: on `L` the weight `ρ` lies between two positive constants, so the Lebesgue and area
  measures, and the flat and orthonormal derivatives, are comparable there
  (`TauCeti.ConformalSobolev.eLpNorm_volume_restrict_le_mul_eLpNorm_orthonormalJet`,
  `TauCeti.ConformalSobolev.eLpNorm_fderiv_volume_restrict_le_mul_eLpNorm_orthonormalJet`). The
  Fréchet–Kolmogorov criterion `TauCeti.totallyBounded_of_contDiff_of_eLpNorm_fderiv_le` applies
  to them, and on `K`, where `χ = 1` and `ρ` is bounded, restriction to `K` with the area measure
  is a continuous map out of `Lᵖ` of the plane (`MeasureTheory.Lp.LpToLpOfMeasureLeSMul`).
* **Compact zeroth-order operators.** A coefficient field acting on values only and vanishing
  off a compact subset of `U` gives a compact operator from `W^{1,p}_0(U, V)` to `Lᵖ(U, W)`
  (`TauCeti.ConformalSobolev.W1p.isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero`).
* **Peetre's argument.** A continuous linear map `D` on `W^{1,p}_0(U, V)` satisfying
  `‖ξ‖_{W^{1,p}} ≤ C (‖D ξ‖ + ‖ξ‖_{Lᵖ(K)})` on test sections, for a compact `K ⊆ U`, has
  finite-dimensional kernel (`TauCeti.ConformalSobolev.W1p.finiteDimensional_ker_of_estimate`) and
  closed range (`TauCeti.ConformalSobolev.W1p.isClosed_range_of_estimate`).

These are the `W^{1,p}` forms of
`TauCeti.ConformalSobolev.isCompactOperator_restrictWeightedValue_comp_subtypeL`,
`TauCeti.ConformalSobolev.isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero`,
`TauCeti.ConformalSobolev.finiteDimensional_ker_of_estimate` and
`TauCeti.ConformalSobolev.isClosed_range_of_estimate`, and the conformal counterpart of Rellich's
theorem on the cylinder, `TauCeti.CylinderSobolev.isCompactOperator_restrictValue_comp_subtypeL`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on surfaces with cylindrical ends, Rellich's theorem and the
  semi-Fredholm estimate.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Theorem 9.16 (Rellich–Kondrachov) and Theorem 4.26 (Fréchet–Kolmogorov).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### The value on a subset -/

variable (V U ρ p) in
/-- The value `(ξ, ξ_s, ξ_t) ↦ ξ` of an `Lᵖ` jet over `U` for the area measure `ρ ds dt`,
restricted to a set `K`. -/
def restrictValue (K : Set (ℝ × ℝ)) :
    Lp (V × V × V) p (areaMeasure U ρ) →L[ℝ] Lp V p ((areaMeasure U ρ).restrict K) :=
  (LpToLpRestrictCLM (ℝ × ℝ) V ℝ (areaMeasure U ρ) p K).comp
    ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p (areaMeasure U ρ))

/-- The restricted value of an `Lᵖ` jet is represented by the first component of the jet. -/
theorem coeFn_restrictValue (K : Set (ℝ × ℝ)) (f : Lp (V × V × V) p (areaMeasure U ρ)) :
    restrictValue V U ρ p K f =ᵐ[(areaMeasure U ρ).restrict K] fun z ↦ (f z).1 :=
  (LpToLpRestrictCLM_coeFn ℝ _ _).trans
    (ae_restrict_of_ae ((ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL f))

/-! ### Rellich's theorem on compact subsets of `U` -/

/-- On a compact subset of `U` the weight lies between two constants, the lower one positive. -/
private theorem exists_pos_forall_le_and_le (hρ : IsWeight U ρ) {L : Set (ℝ × ℝ)}
    (hL : IsCompact L) (hLU : L ⊆ U) : ∃ a b : ℝ, 0 < a ∧ ∀ y ∈ L, a ≤ ρ y ∧ ρ y ≤ b := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, 0, one_pos, by simp⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hL.exists_isMinOn hne (hρ.continuousOn.mono hLU)
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn (hρ.continuousOn.mono hLU)
  refine ⟨ρ y₀, B, hρ.pos y₀ (hLU hy₀), fun y hy ↦ ⟨isMinOn_iff.1 hmin y hy, ?_⟩⟩
  have h := hB y hy
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- The cut-off test sections. If `χ` is a `C²` cutoff with `|χ| ≤ 1` and `‖dχ‖ ≤ C` whose
support is a compact subset of `U`, the sections `χ ξ` of the plane, for test sections `ξ`, and
their derivatives are bounded in `Lᵖ` of the plane by a fixed multiple of the `W^{1,p}` norm of
`ξ` in the metric `ρ (ds² + dt²)`. -/
private theorem cutoff_estimates (hρ : IsWeight U ρ) {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hχ1 : ∀ z, |χ z| ≤ 1) {C : ℝ} (hC : ∀ z, ‖fderiv ℝ χ z‖ ≤ C) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) (hp : p ≠ ∞) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ ξ ∈ testSection V U,
      eLpNorm (fun z ↦ χ z • ξ z) p volume ≤
          A * eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) ∧
        eLpNorm (fderiv ℝ fun z ↦ χ z • ξ z) p volume ≤
          A * eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) := by
  set L := tsupport χ
  have hL : MeasurableSet L := (isClosed_tsupport χ).measurableSet
  obtain ⟨a, b, ha, hab⟩ := exists_pos_forall_le_and_le hρ hχc hχU
  set c : ℝ≥0∞ := ENNReal.ofReal a⁻¹ ^ (1 / p).toReal
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
  refine ⟨c + ENNReal.ofReal (C + 1) * (c + ENNReal.ofReal (2 * √b) * c), by finiteness,
    fun ξ hξ ↦ ?_⟩
  set J := eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ)
  obtain ⟨hξ2, -, -⟩ := mem_testSection_iff.1 hξ
  have hξ1 : ContDiffOn ℝ 1 ξ U := (hξ2.of_le (by norm_num)).contDiffOn
  -- On `L` the Lebesgue norms of `ξ` and of its derivative are controlled by its `W^{1,p}` norm.
  have h₀ : eLpNorm ξ p (volume.restrict L) ≤ c * J :=
    eLpNorm_volume_restrict_le_mul_eLpNorm_orthonormalJet hρ hξ1 hL hχU ha
      (fun y hy ↦ (hab y hy).1) hp
  have h₁ : eLpNorm (fderiv ℝ ξ) p (volume.restrict L) ≤ ENNReal.ofReal (2 * √b) * (c * J) :=
    eLpNorm_fderiv_volume_restrict_le_mul_eLpNorm_orthonormalJet hρ hξ1 hL hχU ha hab hp
  have hf : ContDiff ℝ 2 fun z ↦ χ z • ξ z := hχ.smul hξ2
  constructor
  · -- The cut-off section vanishes off `L`, where it is at most `ξ`.
    rw [← eLpNorm_restrict_eq_of_support_subset hf.continuous.aestronglyMeasurable
      ((Function.support_smul_subset_left χ ξ).trans (subset_tsupport χ))]
    refine (eLpNorm_mono hf.continuous.aestronglyMeasurable fun z ↦ ?_).trans
      (h₀.trans (by gcongr; exact le_self_add))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 z)
  · -- The derivative of the cut-off section is controlled by `‖ξ‖ + ‖dξ‖` on `L`.
    set g : ℝ × ℝ → ℝ := fun z ↦ ‖ξ z‖ + ‖fderiv ℝ ξ z‖
    have hg : ∀ z, ‖ξ z‖ ≤ ‖g z‖ := fun z ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_right (norm_nonneg _)
    have hdg : ∀ z, ‖fderiv ℝ ξ z‖ ≤ 1 * ‖g z‖ := fun z ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact le_add_of_nonneg_left (norm_nonneg _)
    have hd := eLpNorm_fderiv_smul_le_of_tsupport_subset (μ := volume) (hχ.of_le (by norm_num))
      hχ1 hC hL subset_rfl (hξ2.of_le (by norm_num)) hg hdg p
    have hgL : eLpNorm g p (volume.restrict L) ≤ c * J + ENNReal.ofReal (2 * √b) * (c * J) := by
      refine (eLpNorm_add_le (f := fun z ↦ ‖ξ z‖) (g := fun z ↦ ‖fderiv ℝ ξ z‖)
        Fact.out).trans (add_le_add ?_ ?_)
      · rwa [eLpNorm_norm _ hξ2.continuous.aestronglyMeasurable]
      · rwa [eLpNorm_norm _ (hξ2.continuous_fderiv (by norm_num)).aestronglyMeasurable]
    calc eLpNorm (fderiv ℝ fun z ↦ χ z • ξ z) p volume
        ≤ ENNReal.ofReal (C + 1) * eLpNorm g p (volume.restrict L) := hd
      _ ≤ ENNReal.ofReal (C + 1) * (c * J + ENNReal.ofReal (2 * √b) * (c * J)) :=
          by gcongr
      _ = ENNReal.ofReal (C + 1) * (c + ENNReal.ofReal (2 * √b) * c) * J := by ring
      _ ≤ _ := by gcongr; exact le_add_self

/-- An element of `W1p V U ρ p` of norm less than `2` is a limit of jets of test sections of
`W^{1,p}` norm at most `2`, as `{f | ‖f‖ < 2}` is open (`IsOpen.inter_closure`). -/
private theorem mem_closure_image_jetLp (hρ : IsWeight U ρ) (x : W1p V U ρ p) (hx : ‖x‖ < 2) :
    (x : Lp (V × V × V) p (areaMeasure U ρ)) ∈
      closure (jetLp p hρ ''
        {ξ | eLpNorm (orthonormalJet ρ (ξ : ℝ × ℝ → V)) p (areaMeasure U ρ) ≤ 2}) := by
  have hxH : (x : Lp (V × V × V) p (areaMeasure U ρ)) ∈ closure (range (jetLp (V := V) p hρ)) := by
    rw [← coe_W1p p hρ]
    exact x.property
  refine closure_mono ?_ ((isOpen_lt continuous_norm continuous_const).inter_closure
    ⟨(Submodule.norm_coe x).trans_lt hx, hxH⟩)
  rintro _ ⟨hnorm, ξ, rfl⟩
  refine ⟨ξ, ?_, rfl⟩
  have hnorm' : ‖jetLp p hρ ξ‖ < 2 := hnorm
  rw [norm_jetLp] at hnorm'
  simpa using (ENNReal.le_ofReal_iff_toReal_le
    (memLp_orthonormalJet hρ ξ.property p).eLpNorm_ne_top (by norm_num)).2 hnorm'.le

/-- On a set `K` where `ρ ≤ b`, the area measure is at most `b` times Lebesgue measure. -/
private theorem restrict_areaMeasure_le_smul_volume {K : Set (ℝ × ℝ)} (hK : MeasurableSet K)
    {b : ℝ} (hb : ∀ y ∈ K, ρ y ≤ b) :
    (areaMeasure U ρ).restrict K ≤ ENNReal.ofReal b • (volume : Measure (ℝ × ℝ)) := by
  rw [areaMeasure_def, restrict_withDensity hK]
  calc ((volume.restrict U).restrict K).withDensity (fun z ↦ ENNReal.ofReal (ρ z))
      ≤ ((volume.restrict U).restrict K).withDensity (fun _ ↦ ENNReal.ofReal b) :=
        withDensity_mono ((ae_restrict_iff' hK).2
          (Eventually.of_forall fun y hy ↦ ENNReal.ofReal_le_ofReal (hb y hy)))
    _ = ENNReal.ofReal b • (volume.restrict U).restrict K := withDensity_const _
    _ ≤ ENNReal.ofReal b • (volume : Measure (ℝ × ℝ)) :=
        by gcongr; exact Measure.restrict_le_self.trans Measure.restrict_le_self

namespace W1p

/-- **Rellich's theorem for `W^{1,p}` of a conformal metric.** For `1 ≤ p < ∞` and a compact set
`K ⊆ U`, the value on `K` is a compact operator from `W^{1,p}_0(U, V)` to `Lᵖ(K, V)`. -/
theorem isCompactOperator_restrictValue_comp_subtypeL [FiniteDimensional ℝ V] (hρ : IsWeight U ρ)
    (hp : p ≠ ∞) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompactOperator ((restrictValue V U ρ p K).comp (W1p V U ρ p).subtypeL) := by
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχU⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hρ.isOpen hKU
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by simp)
  have hχabs : ∀ z, |χ z| ≤ 1 := fun z ↦ by
    obtain ⟨h0, h1⟩ := hχr (mem_range_self z)
    rwa [abs_of_nonneg h0]
  obtain ⟨C, hC⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hχc.fderiv (𝕜 := ℝ))
  obtain ⟨A, hA, hest⟩ := cutoff_estimates (V := V) hρ hχ2 hχabs hC hχc hχU hp
  set S := {f : Lp V p (volume : Measure (ℝ × ℝ)) | ∃ ξ ∈ testSection V U,
      eLpNorm (orthonormalJet ρ ξ) p (areaMeasure U ρ) ≤ 2 ∧ f =ᵐ[volume] fun z ↦ χ z • ξ z}
  -- The cut-off test sections of `W^{1,p}` norm at most `2` are totally bounded in `Lᵖ` of the
  -- plane.
  have htb : TotallyBounded S := by
    have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
    refine totallyBounded_of_contDiff_of_eLpNorm_fderiv_le hp hχc.isCompact.isBounded
      (M := A * 2) (by finiteness) fun f ⟨ξ, hξ, hξ2, hf⟩ ↦
        ⟨fun z ↦ χ z • ξ z, (hχ2.smul (mem_testSection_iff.1 hξ).1).of_le (by norm_num),
          fun z hz ↦ ?_, (hest ξ hξ).1.trans (by gcongr), (hest ξ hξ).2.trans (by gcongr), hf⟩
    simp [image_eq_zero_of_notMem_tsupport hz]
  -- On `K` the weight is bounded, so restriction to `K` with the area measure is continuous on
  -- `Lᵖ` of the plane.
  obtain ⟨a, b, -, hab⟩ := exists_pos_forall_le_and_le hρ hK hKU
  have hle := restrict_areaMeasure_le_smul_volume (U := U) hK.measurableSet
    fun y hy ↦ (hab y hy).2
  let Res : Lp V p (volume : Measure (ℝ × ℝ)) →L[ℝ] Lp V p ((areaMeasure U ρ).restrict K) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle
  have hac : (areaMeasure U ρ).restrict K ≪ volume := Measure.absolutelyContinuous_of_le_smul hle
  -- On a test section the restricted value is the restriction of the cut-off section.
  have hsub : restrictValue V U ρ p K '' (jetLp p hρ ''
      {ξ | eLpNorm (orthonormalJet ρ (ξ : ℝ × ℝ → V)) p (areaMeasure U ρ) ≤ 2}) ⊆ Res '' S := by
    rintro _ ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
    have hmem : MemLp (fun z ↦ χ z • (ξ : ℝ × ℝ → V) z) p volume :=
      (hest ξ ξ.property).1.trans_lt
        (ENNReal.mul_lt_top hA.lt_top (memLp_orthonormalJet hρ ξ.property p).eLpNorm_lt_top)
    refine ⟨hmem.toLp _, ⟨ξ, ξ.property, hξ, hmem.coeFn_toLp⟩, Lp.ext ?_⟩
    filter_upwards [coeFn_restrictValue K (jetLp p hρ ξ), ae_restrict_of_ae (coeFn_jetLp p hρ ξ),
      Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top hle (hmem.toLp _),
      hac.ae_le hmem.coeFn_toLp, ae_restrict_mem hK.measurableSet] with z h₁ h₂ h₃ h₄ hz
    rw [h₃, h₄, h₁, h₂, (hχ1 z hz).self_of_nhds, one_smul, orthonormalJet_apply]
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).2
    ⟨ball 0 1, ball_mem_nhds 0 one_pos, _,
      (htb.image Res.uniformContinuous).closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact closure_mono hsub (image_closure_subset_closure_image
    (restrictValue V U ρ p K).continuous
      ⟨_, mem_closure_image_jetLp hρ x ((mem_ball_zero_iff.1 hx).trans one_lt_two), rfl⟩)

/-! ### First-order operators with bounded coefficients -/

section Operator

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Zeroth-order operators with compactly supported coefficients are compact on `W^{1,p}_0`.**
Let `1 ≤ p < ∞`. If the coefficient field `G` is essentially bounded on `U` for the area measure,
acts on values only, `G z (0, a, b) = 0`, and vanishes off a compact set `K ⊆ U`, then the operator
`ξ ↦ (z ↦ G z (ξ z))`, that is
`(jetOperator p (areaMeasure U ρ) G).comp (W1p V U ρ p).subtypeL`, is compact from
`W^{1,p}_0(U, V)` to `Lᵖ(U, ρ ds dt; W)`. It is controlled by the value on `K`, which is compact
by Rellich's theorem. -/
theorem isCompactOperator_jetOperator_comp_subtypeL_of_eq_zero [FiniteDimensional ℝ V]
    [CompleteSpace W] (hρ : IsWeight U ρ) (hp : p ≠ ∞) {G : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hG : MemLp G ∞ (areaMeasure U ρ))
    (hval : ∀ᵐ z ∂areaMeasure U ρ, ∀ a b : V, G z (0, a, b) = 0) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U) (hout : ∀ᵐ z ∂areaMeasure U ρ, z ∉ K → G z = 0) :
    IsCompactOperator ((jetOperator p (areaMeasure U ρ) G).comp (W1p V U ρ p).subtypeL) := by
  refine IsCompactOperator.of_norm_le_mul_norm
    (T₀ := ((restrictValue V U ρ p K).comp (W1p V U ρ p).subtypeL).toLinearMap)
    (isCompactOperator_restrictValue_comp_subtypeL hρ hp hK hKU)
    (T := ((jetOperator p (areaMeasure U ρ) G).comp (W1p V U ρ p).subtypeL).toLinearMap)
    (C := lpNorm G ∞ (areaMeasure U ρ)) fun x ↦ ?_
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [Lp.norm_def (restrictValue V U ρ p K _), eLpNorm_congr_ae (coeFn_restrictValue K _)]
  exact norm_jetOperator_apply_le_mul_eLpNorm_restrict hG hval hK.measurableSet hout
    lpNorm_nonneg (ae_le_lpNorm_exponent_top hG) _

end Operator

/-! ### Peetre's argument -/

section Peetre

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An estimate on the jets of test sections extends to `W1p`, with a compact error term. -/
private theorem compact_estimate [FiniteDimensional ℝ V] (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (D : W1p V U ρ p →L[ℝ] F) {C : ℝ}
    (hest : ∀ ξ : testSection V U, ‖toW1p p hρ ξ‖ ≤
      C * (‖D (toW1p p hρ ξ)‖ + ‖restrictValue V U ρ p K (jetLp p hρ ξ)‖)) :
    IsCompactOperator (C • (restrictValue V U ρ p K).comp (W1p V U ρ p).subtypeL) ∧
      ∀ x, ‖x‖ ≤ C * ‖D x‖ + ‖(C • (restrictValue V U ρ p K).comp (W1p V U ρ p).subtypeL) x‖ := by
  refine ⟨(isCompactOperator_restrictValue_comp_subtypeL hρ hp hK hKU).smul C, fun x ↦ ?_⟩
  set R := (restrictValue V U ρ p K).comp (W1p V U ρ p).subtypeL
  -- The estimate holds on a closed set containing the dense set of jets of test sections.
  have hx : ‖x‖ ≤ C * (‖D x‖ + ‖R x‖) :=
    W1p_induction p hρ (P := fun x ↦ ‖x‖ ≤ C * (‖D x‖ + ‖R x‖))
      (isClosed_le continuous_norm (continuous_const.mul
        ((continuous_norm.comp D.continuous).add (continuous_norm.comp R.continuous))))
      (fun ξ ↦ by simpa [R] using hest ξ) x
  have hCR : ‖(C • R) x‖ = |C| * ‖R x‖ := by simp [norm_smul]
  rw [hCR]
  calc ‖x‖ ≤ C * ‖D x‖ + C * ‖R x‖ := by linarith
    _ ≤ C * ‖D x‖ + |C| * ‖R x‖ := by gcongr; exact le_abs_self C

/-- **Peetre's argument on `W^{1,p}`: finite-dimensional kernel.** Let `1 ≤ p < ∞`, let `K ⊆ U` be
compact and let `D` be a continuous linear map on `W^{1,p}_0(U, V)` satisfying
`‖ξ‖_{W^{1,p}} ≤ C (‖D ξ‖ + ‖ξ‖_{Lᵖ(K)})` on the jets of test sections `ξ`. Then `D` has
finite-dimensional kernel. -/
theorem finiteDimensional_ker_of_estimate [FiniteDimensional ℝ V] (hρ : IsWeight U ρ)
    (hp : p ≠ ∞) {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (D : W1p V U ρ p →L[ℝ] F)
    {C : ℝ} (hest : ∀ ξ : testSection V U, ‖toW1p p hρ ξ‖ ≤
      C * (‖D (toW1p p hρ ξ)‖ + ‖restrictValue V U ρ p K (jetLp p hρ ξ)‖)) :
    FiniteDimensional ℝ D.ker := by
  obtain ⟨hc, hb⟩ := compact_estimate hρ hp hK hKU D hest
  exact ContinuousLinearMap.finiteDimensional_ker_of_compact_estimate D hc hb

/-- **Peetre's argument on `W^{1,p}`: closed range.** Under the estimate of
`TauCeti.ConformalSobolev.W1p.finiteDimensional_ker_of_estimate`, `D` has closed range. -/
theorem isClosed_range_of_estimate [FiniteDimensional ℝ V] (hρ : IsWeight U ρ) (hp : p ≠ ∞)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ U) (D : W1p V U ρ p →L[ℝ] F) {C : ℝ}
    (hest : ∀ ξ : testSection V U, ‖toW1p p hρ ξ‖ ≤
      C * (‖D (toW1p p hρ ξ)‖ + ‖restrictValue V U ρ p K (jetLp p hρ ξ)‖)) :
    IsClosed (D.range : Set F) := by
  obtain ⟨hc, hb⟩ := compact_estimate hρ hp hK hKU D hest
  exact ContinuousLinearMap.isClosed_range_of_compact_estimate D hc hb

end Peetre

end W1p

end TauCeti.ConformalSobolev
