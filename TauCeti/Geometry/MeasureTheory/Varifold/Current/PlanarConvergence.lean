/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.AffinePlane
public import TauCeti.Geometry.Euclidean.Volume.UnitBall
public import TauCeti.Geometry.MeasureTheory.Varifold.Current.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Postcomp
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.InnerProductSpace.Projection.ExteriorOverlap
import TauCeti.MeasureTheory.Measure.Vague
import TauCeti.Topology.Algebra.Support

/-!
# Tilt excess from convergence to a plane

The constant form dual to an oriented orthonormal frame controls the squared operator-norm
distance to its plane. After insertion of a smooth cutoff, the resulting bound is the
difference between a mass integral and a current evaluation. This gives vanishing normalized
tilt on interior balls when both the currents and their masses converge to a multiplicity-one
plane. The normalized ball mass converges to one by vague convergence.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti exteriorPower
open scoped CompactlySupported Distributions ENNReal InnerProductSpace Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ}

private theorem mul_one_sub_sq_le (a c : ℝ) (hc : |c| ≤ 1) :
    |a| * (1 - c ^ 2) ≤ 2 * (|a| - a * c) := by
  calc
    _ = |a| * (1 - |c|) * (1 + |c|) := by rw [← sq_abs c]; ring
    _ ≤ |a| * (1 - |c|) * 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hc))
    _ ≤ _ := by
      have h := le_abs_self (a * c)
      rw [abs_mul] at h
      linarith

variable [MeasurableSpace E] [BorelSpace E] {Ω : Opens E}

local notation "G" => Euclidean.grassmannian ℝ E k
local notation "C" => 𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ

omit [MeasurableSpace E] [BorelSpace E] in
/-- The constant form of a plane oriented by the frame `u`, multiplied by a scalar test
function. -/
def planeCalibrationTest (u : Fin k → E) (χ : 𝓓(Ω, ℝ)) :
    𝓓(Ω, E [⋀^Fin k]→L[ℝ] ℝ) :=
  TestFunction.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (alternatingFormEquiv E k (ιMulti ℝ k u))) χ

omit [MeasurableSpace E] [BorelSpace E] in
/-- The calibration evaluates a frame by its oriented exterior-product overlap. -/
@[simp]
theorem planeCalibrationTest_apply (u v : Fin k → E) (χ : 𝓓(Ω, ℝ)) (x : E) :
    planeCalibrationTest u χ x v = χ x * ⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ := by
  simp [planeCalibrationTest, TestFunction.postcompCLM_apply, alternatingFormEquiv_apply]

private theorem integral_massMeasure_frameCurrent_mul {θ : E → ℝ} {τ : E → Fin k → E}
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) (χ : 𝓓(Ω, ℝ)) (F : E → ℝ) :
    (∫ x : Ω, χ x * F x ∂massMeasure (frameCurrent θ τ : C)) =
      ∫ x, |θ x| * (χ x * F x) ∂μHE[k] := by
  rw [massMeasure_frameCurrent hθ hτ hτo]
  calc
    _ = ∫ x in (Ω : Set E), χ x * F x ∂(μHE[k].withDensity fun x ↦ ‖θ x‖ₑ) :=
      integral_subtype_comap Ω.isOpen.measurableSet _
    _ = ∫ x in (Ω : Set E), |θ x| * (χ x * F x) ∂μHE[k] := by
      rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀
        hθ.aestronglyMeasurable.eNorm (ae_of_all _ fun _ ↦ eNorm_lt_top) _
        Ω.isOpen.measurableSet]
      simp only [toReal_eNorm, Real.norm_eq_abs, smul_eq_mul]
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx (χ.tsupport_subset h)),
        zero_mul, mul_zero]

private theorem integral_mul_sq_projection_sub_frameVarifold {μ : Measure Ω}
    {τ : E → Fin k → E} (hτ : Measurable τ) (hτi : ∀ᵐ x : Ω ∂μ, LinearIndependent ℝ (τ x))
    (u : Fin k → E) (χ : 𝓓(Ω, ℝ)) :
    (∫ q : Ω × G, χ q.1 *
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2
          ∂frameVarifold μ τ) =
      ∫ x : Ω, χ x * ‖(Submodule.span ℝ (range (τ x))).starProjection -
        (Submodule.span ℝ (range u)).starProjection‖ ^ 2 ∂μ := by
  let U := Submodule.span ℝ (range u)
  let f : Ω × (E →L[ℝ] E) → ℝ := fun q ↦ χ q.1 * ‖q.2 - U.starProjection‖ ^ 2
  have hf : Continuous f :=
    ((χ.continuous.comp continuous_subtypeVal).comp continuous_fst).mul
      ((continuous_snd.sub continuous_const).norm.pow 2)
  change (∫ q, f ((Prod.map id Subtype.val : Ω × G → Ω × (E →L[ℝ] E)) q)
    ∂frameVarifold μ τ) = _
  rw [← Euclidean.measurableEmbedding_prodMap_id_subtypeVal.integral_map f,
    map_prodMap_subtypeVal_frameVarifold μ hτ hτi,
    integral_map_of_stronglyMeasurable (measurable_frameLift hτ) hf.stronglyMeasurable]
  simp only [f, frameLift_apply, U]

/-- A nonnegative smooth cutoff of the squared projection tilt of an integer-rectifiable current
is bounded by twice the degree times its localized calibration deficit. Both terms in the deficit
use the same cutoff. -/
theorem IsIntegerRectifiable.integral_mul_sq_projection_sub_le {T : C}
    (hT : IsIntegerRectifiable T) {u : Fin k → E} (hu : Orthonormal ℝ u)
    (χ : 𝓓(Ω, ℝ)) (hχ : ∀ x, 0 ≤ χ x) :
    (∫ q : Ω × G, χ q.1 *
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2 ∂hT.toVarifold) ≤
      (2 * k : ℝ) * ((∫ x : Ω, χ x ∂massMeasure T) - T (planeCalibrationTest u χ)) := by
  obtain ⟨θ, τ, hθm, hτ, hS, hθ, hτo, hc, hTf⟩ := isIntegerRectifiable_iff.mp hT
  let F : E → ℝ := fun x ↦ ‖(Submodule.span ℝ (range (τ x))).starProjection -
    (Submodule.span ℝ (range u)).starProjection‖ ^ 2
  have hn : ∀ᵐ x : Ω ∂massMeasure T, θ x ≠ 0 := by
    rw [hTf]
    exact ae_ne_zero_massMeasure_frameCurrent_intCast hθm hθ hτ hτo
  have heq := integral_mul_sq_projection_sub_frameVarifold hτ
    (hn.mono fun x hx ↦ (hτo x hx).linearIndependent) u χ
  rw [hT.toVarifold_eq_frameVarifold hθm hτ hS hθ hτo hc hTf, heq]
  change (∫ x : Ω, χ x * F x ∂massMeasure T) ≤ _
  have hτo' : ∀ x, (θ x : ℝ) ≠ 0 → Orthonormal ℝ (τ x) :=
    fun x hx ↦ hτo x (by exact_mod_cast hx)
  rw [hTf, integral_massMeasure_frameCurrent_mul hθ hτ hτo' χ F,
    show (∫ x : Ω, χ x ∂massMeasure (frameCurrent (fun x ↦ (θ x : ℝ)) τ : C)) =
        ∫ x, |(θ x : ℝ)| * χ x ∂μHE[k] by
      simpa only [mul_one] using integral_massMeasure_frameCurrent_mul hθ hτ hτo' χ (fun _ ↦ 1)]
  have hiχ : Integrable (fun x ↦ |(θ x : ℝ)| * χ x) μHE[k] :=
    hθ.norm.integrable_smul_right_of_hasCompactSupport χ.continuous.continuousOn
      χ.hasCompactSupport χ.tsupport_subset
  have hiψ := integrable_frameCurrent_integrand hθ hτ hτo' (planeCalibrationTest u χ)
  rw [frameCurrent_apply hθ hτ hτo', ← integral_sub hiχ hiψ, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x ↦ ?_)
    ((hiχ.sub hiψ).const_mul _) (ae_of_all _ fun x ↦ ?_)
  · change 0 ≤ |(θ x : ℝ)| * (χ x * F x)
    exact mul_nonneg (abs_nonneg _) (mul_nonneg (hχ _) (sq_nonneg _))
  · simp only [planeCalibrationTest_apply]
    by_cases hz : θ x = 0
    · simp [hz]
    let c := ⟪ιMulti ℝ k u, ιMulti ℝ k (τ x)⟫_ℝ
    have hbound : |c| ≤ 1 := by
      simpa only [hu.norm_ιMulti, (hτo x hz).norm_ιMulti, mul_one] using
        abs_real_inner_le_norm (ιMulti ℝ k u) (ιMulti ℝ k (τ x))
    have hf : F x ≤ k * (1 - c ^ 2) :=
      hu.norm_starProjection_span_range_sub_sq_le (hτo x hz)
    change |(θ x : ℝ)| * (χ x * F x) ≤ 2 * k * (|(θ x : ℝ)| * χ x - θ x * (χ x * c))
    calc
      _ ≤ |(θ x : ℝ)| * (χ x * (k * (1 - c ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (hχ x)) (abs_nonneg _)
      _ = χ x * k * (|(θ x : ℝ)| * (1 - c ^ 2)) := by ring
      _ ≤ χ x * k * (2 * (|(θ x : ℝ)| - θ x * c)) :=
        mul_le_mul_of_nonneg_left (mul_one_sub_sq_le _ _ hbound)
          (mul_nonneg (hχ x) (Nat.cast_nonneg _))
      _ = _ := by ring

private theorem affinePlaneCurrent_planeCalibrationTest {u : Fin k → E} (hu : Orthonormal ℝ u)
    (a : E) (χ : 𝓓(Ω, ℝ)) :
    affinePlaneCurrent Ω a u (planeCalibrationTest u χ) =
      ∫ x : Ω, χ x ∂massMeasure (affinePlaneCurrent (n := (⊤ : ℕ∞)) Ω a u) := by
  let P := range fun v : Submodule.span ℝ (range u) ↦ a + (v : E)
  rw [massMeasure_affinePlaneCurrent hu a]
  calc
    _ = ∫ x in P, χ x ∂μHE[k] := by
      rw [affinePlaneCurrent_apply hu a]
      simp [P, hu.norm_ιMulti]
    _ = ∫ x in (Ω : Set E), χ x ∂(μHE[k].restrict P) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))
        fun _ hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (χ.tsupport_subset h))).symm
    _ = _ := (integral_subtype_comap Ω.isOpen.measurableSet χ).symm

private theorem integral_sq_projection_sub_le_weighted {T : C} (hT : IsIntegerRectifiable T)
    (u : Fin k → E) {s : Set E} (hs : MeasurableSet s) (χ : 𝓓(Ω, ℝ))
    (hχ : ∀ x ∉ s, 0 ≤ χ x) (hχs : ∀ x ∈ s, 1 ≤ χ x) :
    (∫ q : Ω × G in {q | (q.1 : E) ∈ s},
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2 ∂hT.toVarifold) ≤
      ∫ q : Ω × G, χ q.1 *
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2 ∂hT.toVarifold := by
  let f : Ω × G → ℝ := fun q ↦
    ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2
  have hf : Continuous f :=
    (((continuous_subtypeVal.comp continuous_snd).sub continuous_const).norm.pow 2)
  have hc : Continuous (fun q : Ω × G ↦ χ q.1 * f q) :=
    ((χ.continuous.comp continuous_subtypeVal).comp continuous_fst).mul hf
  have hχc : HasCompactSupport (fun x : Ω ↦ χ x) :=
    χ.hasCompactSupport.comp_subtypeVal χ.tsupport_subset
  have hcs : HasCompactSupport (fun q : Ω × G ↦ χ q.1 * f q) := by
    refine HasCompactSupport.intro' (K := tsupport (fun x : Ω ↦ χ x) ×ˢ (univ : Set G))
      (hχc.isCompact.prod isCompact_univ) ((isClosed_tsupport _).prod isClosed_univ) ?_
    intro q hq
    have hqχ : q.1 ∉ tsupport (fun x : Ω ↦ χ x) := fun h ↦ hq ⟨h, mem_univ _⟩
    rw [show χ q.1 = 0 from image_eq_zero_of_notMem_tsupport
      (f := fun x : Ω ↦ χ x) hqχ, zero_mul]
  let : IsFiniteMeasureOnCompacts hT.toVarifold :=
    IsIntegerRectifiable.isFiniteMeasureOnCompacts_toVarifold hT
  let A : Set (Ω × G) := {q | (q.1 : E) ∈ s}
  have hA : MeasurableSet A := hs.preimage (measurable_subtypeVal.comp measurable_fst)
  change (∫ q in A, f q ∂hT.toVarifold) ≤ ∫ q, χ q.1 * f q ∂hT.toVarifold
  rw [← integral_indicator hA]
  refine integral_mono_of_nonneg (ae_of_all _ fun q ↦
    indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) (hc.integrable_of_hasCompactSupport hcs) ?_
  refine ae_of_all _ fun q ↦ ?_
  by_cases hq : (q.1 : E) ∈ s
  · rw [indicator_of_mem (show q ∈ {q : Ω × G | (q.1 : E) ∈ s} from hq)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχs _ hq) (sq_nonneg _)
  · rw [indicator_of_notMem (show q ∉ {q : Ω × G | (q.1 : E) ∈ s} from hq)]
    exact mul_nonneg (hχ q.1 hq) (sq_nonneg _)

private theorem tendsto_tilt_of_affinePlaneCurrent {ι : Type*} {l : Filter ι}
    {T : ι → C} (hT : ∀ i, IsIntegerRectifiable (T i)) {a : E} {u : Fin k → E}
    (hu : Orthonormal ℝ u) {r : ℝ} (hrΩ : closedBall a r ⊆ Ω)
    (hcurrent : ∀ ω, Tendsto (fun i ↦ T i ω) l (𝓝 (affinePlaneCurrent Ω a u ω)))
    (hmass : ∀ f : Ω → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂massMeasure (T i)) l
        (𝓝 (∫ x, f x ∂massMeasure (affinePlaneCurrent (n := (⊤ : ℕ∞)) Ω a u)))) :
    Tendsto (fun i ↦ (r ^ k)⁻¹ *
      ∫ q : Ω × G in {q | (q.1 : E) ∈ ball a r},
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2
          ∂(hT i).toVarifold) l (𝓝 0) := by
  obtain ⟨χ, hχ, hχ1, _⟩ :=
    TestFunction.exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞)) (Ω := Ω)
      (isCompact_closedBall a r) Ω.isOpen hrΩ Subset.rfl
  have hχ0 : ∀ x, 0 ≤ χ x := fun x ↦ (hχ x).1
  have hχB : ∀ x ∈ ball a r, 1 ≤ χ x := fun x hx ↦
    (hχ1.self_of_nhdsSet x (ball_subset_closedBall hx)).ge
  have hmassχ := hmass (fun x : Ω ↦ χ x) (χ.continuous.comp continuous_subtypeVal)
    (χ.hasCompactSupport.comp_subtypeVal χ.tsupport_subset)
  have hdef := (hmassχ.sub (hcurrent (planeCalibrationTest u χ))).const_mul (2 * k : ℝ)
  rw [affinePlaneCurrent_planeCalibrationTest hu a χ, sub_self, mul_zero] at hdef
  have htilt : Tendsto (fun i ↦ ∫ q : Ω × G in {q | (q.1 : E) ∈ ball a r},
      ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2
        ∂(hT i).toVarifold) l (𝓝 0) :=
    squeeze_zero (fun i ↦ integral_nonneg fun q ↦ sq_nonneg _)
      (fun i ↦
        (integral_sq_projection_sub_le_weighted (hT i) u measurableSet_ball χ
          (fun x _ ↦ hχ0 x) hχB).trans
          ((hT i).integral_mul_sq_projection_sub_le hu χ hχ0)) hdef
  simpa only [mul_zero] using htilt.const_mul ((r ^ k)⁻¹)

private theorem tendsto_massRatio_of_affinePlaneCurrent {ι : Type*} {l : Filter ι}
    {T : ι → C} {a : E} {u : Fin k → E}
    (hu : Orthonormal ℝ u) {r : ℝ} (hr : 0 < r) (hrΩ : closedBall a r ⊆ Ω)
    (hmass : ∀ f : Ω → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂massMeasure (T i)) l
        (𝓝 (∫ x, f x ∂massMeasure (affinePlaneCurrent (n := (⊤ : ℕ∞)) Ω a u)))) :
    Tendsto (fun i ↦ (massMeasure (T i)).real ((fun x : Ω ↦ (x : E)) ⁻¹' ball a r) /
      ((unitBallVolume k).toReal * r ^ k) - 1) l (𝓝 0) := by
  let B : Set Ω := (fun x : Ω ↦ (x : E)) ⁻¹' ball a r
  let e : Submodule.span ℝ (range u) → E := fun v ↦ a + (v : E)
  let μ := massMeasure (affinePlaneCurrent (n := (⊤ : ℕ∞)) Ω a u)
  have he : Isometry e := (isometry_add_left a).comp isometry_subtypeVal
  have he₀ : e 0 = a := by simp [e]
  have hdim : Module.finrank ℝ (Submodule.span ℝ (range u)) = k := by
    simpa using finrank_span_eq_card hu.linearIndependent
  have hmassB : μ B = unitBallVolume k * ENNReal.ofReal r ^ k := by
    rw [massMeasure_affinePlaneCurrent_preimage hu a measurableSet_ball,
      inter_eq_left.mpr (ball_subset_closedBall.trans hrΩ)]
    change volume (e ⁻¹' ball a r) = _
    rw [← he₀, he.preimage_ball, volume_ball_eq_unitBallVolume_mul _ hr, hdim]
  have hsphere : μ ((fun x : Ω ↦ (x : E)) ⁻¹' sphere a r) = 0 := by
    rw [massMeasure_affinePlaneCurrent_preimage hu a isClosed_sphere.measurableSet,
      inter_eq_left.mpr (sphere_subset_closedBall.trans hrΩ)]
    change volume (e ⁻¹' sphere a r) = 0
    rw [← he₀, he.preimage_sphere, Measure.addHaar_sphere_of_ne_zero volume _ hr.ne']
  have hfrontier : μ (frontier B) = 0 :=
    le_antisymm ((measure_mono ((continuous_subtypeVal.frontier_preimage_subset (ball a r)).trans
      (preimage_mono frontier_ball_subset_sphere))).trans_eq hsphere) bot_le
  have hBc : IsCompact (closure B) := by
    have hK : IsCompact ((fun x : Ω ↦ (x : E)) ⁻¹' closedBall a r) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall _ _)
        (by simpa using hrΩ)
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (preimage_mono ball_subset_closedBall)
        (isClosed_closedBall.preimage continuous_subtypeVal))
  have hB : MeasurableSet B := measurableSet_ball.preimage measurable_subtypeVal
  have hc := Measure.tendsto_measure_of_null_frontier_of_tendsto_integral_compactlySupported
    (μs := fun i ↦ massMeasure (T i)) (μ := μ)
    (fun f ↦ hmass f f.continuous f.hasCompactSupport) hB hBc hfrontier
  have hfin : μ B ≠ ∞ := hmassB ▸ (unitBallVolume_mul_ofReal_pow_ne_top k r)
  have hrV : (unitBallVolume k).toReal * r ^ k ≠ 0 :=
    mul_ne_zero (ENNReal.toReal_ne_zero.mpr ⟨unitBallVolume_ne_zero k, unitBallVolume_ne_top k⟩)
      (pow_ne_zero _ hr.ne')
  have := ((ENNReal.tendsto_toReal hfin).comp hc).div_const
    ((unitBallVolume k).toReal * r ^ k) |>.sub_const 1
  change Tendsto (fun i ↦ ((massMeasure (T i)) B).toReal /
    ((unitBallVolume k).toReal * r ^ k) - 1) l (𝓝 0)
  simpa only [Function.comp_def, hmassB, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, div_self hrV, sub_self] using this

/-- At every relatively compact ball centered on a multiplicity-one affine plane, weak current
convergence and vague convergence of the mass measures imply vanishing normalized projection
tilt and convergence of the Euclidean mass ratio to one. -/
theorem tendsto_tilt_and_massRatio_of_affinePlaneCurrent {ι : Type*} {l : Filter ι}
    {T : ι → C} (hT : ∀ i, IsIntegerRectifiable (T i)) {a : E} {u : Fin k → E}
    (hu : Orthonormal ℝ u) {r : ℝ} (hr : 0 < r) (hrΩ : closedBall a r ⊆ Ω)
    (hcurrent : ∀ ω, Tendsto (fun i ↦ T i ω) l (𝓝 (affinePlaneCurrent Ω a u ω)))
    (hmass : ∀ f : Ω → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂massMeasure (T i)) l
        (𝓝 (∫ x, f x ∂massMeasure (affinePlaneCurrent (n := (⊤ : ℕ∞)) Ω a u)))) :
    Tendsto (fun i ↦ (r ^ k)⁻¹ *
      ∫ q : Ω × G in {q | (q.1 : E) ∈ ball a r},
        ‖(q.2 : E →L[ℝ] E) - (Submodule.span ℝ (range u)).starProjection‖ ^ 2
          ∂(hT i).toVarifold) l (𝓝 0) ∧
    Tendsto (fun i ↦ (massMeasure (T i)).real ((fun x : Ω ↦ (x : E)) ⁻¹' ball a r) /
      ((unitBallVolume k).toReal * r ^ k) - 1) l (𝓝 0) := by
  exact ⟨tendsto_tilt_of_affinePlaneCurrent hT hu hrΩ hcurrent hmass,
    tendsto_massRatio_of_affinePlaneCurrent hu hr hrΩ hmass⟩

end Distribution
