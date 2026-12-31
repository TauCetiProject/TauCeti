/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.FiberMeasure
public import TauCeti.Geometry.MeasureTheory.Varifold.Tangent.Space
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Kernel.DiracSelection

/-!
# Fibre measures at points with a tangent space

Let `V` be a `k`-varifold on an open subset `W` of a finite-dimensional real inner product space
`E`. If `V` has tangent space `T` with multiplicity `θ` at `x`, then the planes that `V` carries
near `x` are close to `T` on average: the averages of `dist(S, T)` over `B_r(x) × G(E, k)` tend to
`0` (`Euclidean.HasTangentSpace.tendsto_setAverage_dist`). Since the fibre measures `ν^x` are limits
of such averages, at `‖V‖`-almost every point with a tangent space `T` the fibre measure is the
Dirac mass `δ_T` (`Euclidean.ae_fiberMeasure_eq_dirac_of_hasTangentSpace`).

Consequently a varifold that has a tangent space at almost every point is carried by its own tangent
planes: `V`-almost every pair `(x, S)` has `S` the tangent space of `V` at `x`
(`Euclidean.ae_hasTangentSpace_snd`), so `V` is determined by its weight and its tangent spaces.
This is the part of the first rectifiability theorem that concerns the planes; the other part, the
rectifiability of the weight, is a statement about measures on `E`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 38.3–38.4.
-/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace Filter Topology Metric TauCeti
open scoped ENNReal NNReal CompactlySupported

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E} {x : E}
  {V : Measure (W × grassmannian ℝ E k)} [IsFiniteMeasureOnCompacts V] {T : grassmannian ℝ E k}
  {θ : ℝ≥0}

/-- The weighted tilt from `T`, a compactly supported continuous function on `E × G(E, k)` that is
at least `dist(S, T)` at the pairs `(y, S)` with `‖y‖ ≤ 1` and whose integral over
`v(T, 1)` is `0`. -/
private noncomputable def tiltTest (T : grassmannian ℝ E k) :
    C_c((⊤ : Opens E) × grassmannian ℝ E k, ℝ) where
  toFun q := max 0 (2 - ‖(q.1 : E)‖) * dist q.2 T
  continuous_toFun := by fun_prop
  hasCompactSupport' := by
    refine HasCompactSupport.intro
      (isCompact_setOf_coe_fst_mem (isCompact_closedBall (0 : E) 2) (subset_univ _)) fun q hq ↦ ?_
    have hq' : 2 < ‖(q.1 : E)‖ := by simpa using hq
    rw [max_eq_left (by linarith), zero_mul]

/-- At a small scale `r`, the integral of `dist(S, T)` over the pairs above `B_r(x)` is at most
`r ^ k` times the integral of the weighted tilt against the dilation `V_{x,r}`. -/
private theorem setIntegral_dist_le_integral_tiltTest_blowUp {δ r : ℝ} (hδ : closedBall x δ ⊆ W)
    (hr : 0 < r) (hrδ : 2 * r ≤ δ) :
    ∫ p in Prod.fst ⁻¹' (Subtype.val ⁻¹' ball x r), dist p.2 T ∂V ≤
      r ^ k * ∫ q, tiltTest T q ∂blowUp V x r := by
  rw [integral_blowUp hr, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero k hr.ne')]
  set G : W × grassmannian ℝ E k → ℝ := fun p ↦
    tiltTest T (⟨r⁻¹ • ((p.1 : E) - x), Opens.mem_top _⟩, p.2)
  have hG_apply (p : W × grassmannian ℝ E k) :
      G p = max 0 (2 - r⁻¹ * ‖(p.1 : E) - x‖) * dist p.2 T := by
    simp [G, tiltTest, norm_smul, abs_of_pos hr]
  have hG0 (p) : 0 ≤ G p := by
    rw [hG_apply]
    positivity
  have hGi : Integrable G V := by
    refine Continuous.integrable_of_hasCompactSupport
      ((tiltTest T).continuous.comp (by fun_prop)) (HasCompactSupport.intro
        (isCompact_setOf_coe_fst_mem (isCompact_closedBall x δ) hδ) fun p hp ↦ ?_)
    have hp' : δ < ‖(p.1 : E) - x‖ := by simpa [dist_eq_norm] using hp
    have : 2 < r⁻¹ * ‖(p.1 : E) - x‖ := by
      rw [lt_inv_mul_iff₀ hr]
      linarith
    rw [hG_apply, max_eq_left (by linarith), zero_mul]
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ dist_nonneg) hGi.integrableOn
    ?_).trans (setIntegral_le_integral hGi (Eventually.of_forall hG0))
  refine (ae_restrict_iff' (measurable_fst (measurable_subtypeVal measurableSet_ball))).2
    (Eventually.of_forall fun p (hp : (p.1 : E) ∈ ball x r) ↦ ?_)
  rw [mem_ball, dist_eq_norm] at hp
  have : r⁻¹ * ‖(p.1 : E) - x‖ < 1 := by rwa [inv_mul_lt_iff₀ hr, mul_one]
  rw [hG_apply]
  exact le_mul_of_one_le_left dist_nonneg (le_max_of_le_right (by linarith))

/-- If `V` has tangent space `T` at `x ∈ W`, then the averages of `dist(S, T)` over the pairs
`(y, S)` with `y ∈ B_r(x)` tend to `0` as `r → 0⁺`: near `x`, the planes of `V` are close to `T` on
average. -/
theorem HasTangentSpace.tendsto_setAverage_dist (h : HasTangentSpace V x T θ) (hx : x ∈ W) :
    Tendsto (fun r ↦ ⨍ p in Prod.fst ⁻¹' (Subtype.val ⁻¹' ball x r), dist p.2 T ∂V) (𝓝[>] 0)
      (𝓝 0) := by
  -- The integrals of the weighted tilt against the dilations tend to its integral `0` over
  -- `θ v(T, 1)`.
  have hlim := h.tendsto_integral (tiltTest T)
  have hzero : ∫ q, tiltTest T q ∂(θ • rectifiableVarifold k ⊤ ((T : E →L[ℝ] E).range : Set E) 1) =
      0 := by
    rw [integral_smul_nnreal_measure, integral_eq_zero_of_ae, smul_zero]
    filter_upwards [ae_snd_eq_rectifiableVarifold_range (W := ⊤) T] with q hq
    simp [tiltTest, hq]
  rw [hzero] at hlim
  -- The density ratios of the weight tend to `θ ≠ 0`.
  have hdens : Tendsto (fun r ↦ ((weight V).densityRatio k x r).toReal) (𝓝[>] 0) (𝓝 θ) :=
    (ENNReal.tendsto_toReal ENNReal.coe_ne_top).comp
      (Measure.hasDensity_iff.1 (h.hasDensity_weight hx))
  have hquot : Tendsto (fun r ↦ (((weight V).densityRatio k x r).toReal *
      (unitBallVolume k).toReal)⁻¹ * ∫ q, tiltTest T q ∂blowUp V x r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hdens.mul_const (unitBallVolume k).toReal).inv₀ (mul_ne_zero
      (by simpa using h.ne_zero) (ENNReal.toReal_ne_zero.2
        ⟨unitBallVolume_ne_zero k, unitBallVolume_ne_top k⟩))).mul hlim
  obtain ⟨δ, hδ, hδW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (W.isOpen.mem_nhds hx)
  refine squeeze_zero' (Eventually.of_forall fun r ↦ ?_) ?_ hquot
  · rw [setAverage_eq]
    exact smul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg fun _ ↦ dist_nonneg)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r ⟨hr, hrδ⟩
  have hmass : V.real (Prod.fst ⁻¹' (Subtype.val ⁻¹' ball x r)) =
      ((weight V).densityRatio k x r).toReal * (unitBallVolume k).toReal * r ^ k := by
    rw [measureReal_def, ← weight_apply measurableSet_ball,
      ← Measure.densityRatio_mul_unitBallVolume_mul_pow, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, mul_assoc]
  rw [setAverage_eq, hmass, smul_eq_mul, mul_inv, mul_assoc]
  gcongr
  exact inv_mul_le_of_le_mul₀ (by positivity)
    (integral_nonneg fun q ↦ mul_nonneg (le_max_left _ _) dist_nonneg)
    (setIntegral_dist_le_integral_tiltTest_blowUp hδW hr (by linarith))

/-- **Fibre measures at points with a tangent space.** At `‖V‖`-almost every `x` at which `V` has a
tangent space `T` with some multiplicity, the fibre measure of `V` is the Dirac mass at `T`. -/
theorem ae_fiberMeasure_eq_dirac_of_hasTangentSpace :
    ∀ᵐ x : W ∂V.fst, ∀ T θ, HasTangentSpace V x T θ → fiberMeasure V x = Measure.dirac T := by
  filter_upwards [ae_isProbabilityMeasure_fiberMeasure (V := V),
    ae_tendsto_setAverage_fiberMeasure (V := V) (F := ℝ)] with x _ hx T θ h
  -- The balls of `W` are the traces of those of `E`.
  have hT := h.tendsto_setAverage_dist x.property
  simp only [Subtype.preimage_ball] at hT
  -- Both limits of the averages of `dist(S, T)` agree.
  have hint : ∫ S, dist S T ∂fiberMeasure V x = 0 :=
    tendsto_nhds_unique (hx ⟨fun p ↦ dist p.2 T, by fun_prop⟩) hT
  have hcont : Continuous fun S : grassmannian ℝ E k ↦ dist S T := by fun_prop
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ dist_nonneg)
    (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))] at hint
  exact Measure.eq_dirac_of_measure_singleton_eq_one
    ((mem_ae_iff_prob_eq_one (measurableSet_singleton T)).1
      (hint.mono fun S hS ↦ dist_eq_zero.1 hS))

/-- **A varifold with tangent spaces is carried by them.** If `V` has a tangent space with some
multiplicity at `‖V‖`-almost every point, then for `V`-almost every pair `(x, S)` the plane `S` is
the tangent space of `V` at `x`. -/
theorem ae_hasTangentSpace_snd (h : ∀ᵐ x ∂weight V, ∃ T θ, HasTangentSpace V x T θ) :
    ∀ᵐ p ∂V, ∃ θ, HasTangentSpace V p.1 p.2 θ := by
  rcases isEmpty_or_nonempty (grassmannian ℝ E k) with hE | hE
  · simp [Measure.eq_zero_of_isEmpty V]
  rw [ae_weight_iff] at h
  -- The tangent spaces form a plane field `P`, measurable because the fibre measures are.
  obtain ⟨P, hP, hPV⟩ := (fiberMeasure V).exists_ae_eq_deterministic_of_ae_exists_eq_dirac
    (μ := V.fst) <| by
      filter_upwards [h, ae_fiberMeasure_eq_dirac_of_hasTangentSpace (V := V)]
        with x ⟨T, θ, hT⟩ hx using ⟨T, hx T θ hT⟩
  have hPV' : ∀ᵐ x ∂V.fst, fiberMeasure V x = Measure.dirac (P x) := by
    filter_upwards [hPV] with x hx
    rw [hx, Kernel.deterministic_apply]
  have hPT : ∀ᵐ x : W ∂V.fst, ∃ θ, HasTangentSpace V x (P x) θ := by
    filter_upwards [h, ae_fiberMeasure_eq_dirac_of_hasTangentSpace (V := V), hPV']
      with x ⟨T, θ, hT⟩ hx hx'
    exact ⟨θ, dirac_eq_dirac_iff.1 (hx'.symm.trans (hx T θ hT)) ▸ hT⟩
  -- `Measure.fst` is by definition the pushforward along `Prod.fst`.
  rw [Measure.fst] at hPT
  filter_upwards [ae_fiberMeasure_eq_dirac_iff.1 hPV',
    ae_of_ae_map measurable_fst.aemeasurable hPT] with p hp hpT
  rwa [hp]

end Euclidean
